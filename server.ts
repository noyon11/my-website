import 'dotenv/config';
import express from 'express';
import compression from 'compression';
import path from 'path';
import fs from 'fs';
import crypto from 'crypto';
import nodemailer from 'nodemailer';
import { fileURLToPath } from 'url';
import { createServer as createViteServer } from 'vite';
import { initializeApp, getApps, getApp } from 'firebase/app';
import { initializeFirestore, getFirestore, doc, getDoc, getDocs, setDoc, deleteDoc, collection } from 'firebase/firestore';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

const app = express();
const PORT = Number(process.env.PORT) || 3000;
const isProd = process.env.NODE_ENV === 'production';

app.use(compression({ threshold: 1024 }));
app.use(express.json({ limit: '10mb' }));
app.use(express.urlencoded({ extended: true, limit: '2mb' }));

const DATA_DIR = path.join(__dirname, 'data');
const DATA_FILE = path.join(DATA_DIR, 'store.json');
const OTP_STORE_FILE = path.join(DATA_DIR, 'otps.json');
const COMPANION_APK_FILE = path.join(DATA_DIR, 'hishab-khata-bridge.apk');
const COMPANION_APK_META_FILE = path.join(DATA_DIR, 'companion-apk-meta.json');
const ARCHIVE_RETENTION_MS = 30 * 24 * 60 * 60 * 1000; // 30 days retention for Quick Restore archives

// ----------------- Firebase Cloud Firestore Integration (100% Permanent Cloud Database) -----------------
let firestoreDb: any = null;
let lastCloudSyncTime: string | null = null;
let cloudSyncStatus: 'connected' | 'offline' | 'error' | 'synced' = 'offline';
let firestoreConfig: any = null;
let hasBootHydrated = false;
let cloudReadSucceeded = false;
let pendingCloudSync = false;
let cloudQuotaExceeded = false;
let lastCloudErrorMsg = '';
const dirtyTransactionIds = new Set<string>();

function markDirtyTransactionIds(ids: Array<string | undefined | null>) {
  for (const id of ids) {
    if (id && String(id).trim()) {
      dirtyTransactionIds.add(String(id).trim());
    }
  }
}

try {
  const configPath = path.join(__dirname, 'firebase-applet-config.json');
  if (fs.existsSync(configPath)) {
    firestoreConfig = JSON.parse(fs.readFileSync(configPath, 'utf-8'));
    const fbApp = getApps().length > 0 ? getApp() : initializeApp(firestoreConfig);
    try {
      firestoreDb = firestoreConfig.firestoreDatabaseId
        ? initializeFirestore(fbApp, { ignoreUndefinedProperties: true }, firestoreConfig.firestoreDatabaseId)
        : initializeFirestore(fbApp, { ignoreUndefinedProperties: true });
    } catch {
      firestoreDb = firestoreConfig.firestoreDatabaseId
        ? getFirestore(fbApp, firestoreConfig.firestoreDatabaseId)
        : getFirestore(fbApp);
    }
    cloudSyncStatus = 'connected';
    console.log(`[Cloud Firestore] Connected to database: ${firestoreConfig.firestoreDatabaseId || 'default'}`);
  }
} catch (e) {
  console.error('[Cloud Firestore] Failed to initialize Firestore in server:', e);
  cloudSyncStatus = 'error';
}

function isStoreDefaultEmpty(store: any): boolean {
  if (!store || !Array.isArray(store.users) || store.users.length > 1) return false;
  const wsKeys = Object.keys(store.workspaces || {});
  if (wsKeys.length > 1) return false;
  const defWs = store.workspaces?.[DEFAULT_OWNER_ID];
  if (!defWs) return true;
  return (
    (defWs.transactions?.length || 0) === 0 &&
    (defWs.initialInvestment || 0) === 0 &&
    (defWs.quickRestoreTxns?.length || 0) === 0 &&
    defWs.lastUpdated === '1970-01-01T00:00:00.000Z'
  );
}

// Coalesced serialized queue + differential doc hashing + pull-before-push merge + quota circuit breaker
let activeCloudPushPromise: Promise<void> | null = null;
let activeCloudPullPromise: Promise<boolean> | null = null;
let queuedCloudSnapshot: any = null;
let lastCloudPullAtMs = 0;
let lastRemoteSystemUpdated = '';
let cloudWriteCooldownUntilMs = 0;
let lastQuotaWarnAtMs = 0;
const lastSyncedDocHashes = new Map<string, string>();
const FIRESTORE_READ_TIMEOUT_MS = 8000;
const FIRESTORE_WRITE_TIMEOUT_MS = 4000;

function withFirestoreTimeout<T>(promise: Promise<T>, label: string, timeoutMs: number): Promise<T> {
  return new Promise<T>((resolve, reject) => {
    const timer = setTimeout(() => {
      const err: any = new Error(`Firestore timeout (${label}) after ${timeoutMs}ms`);
      err.code = 'deadline-exceeded';
      reject(err);
    }, timeoutMs);
    promise.then(
      (val) => {
        clearTimeout(timer);
        resolve(val);
      },
      (err) => {
        clearTimeout(timer);
        reject(err);
      }
    );
  });
}

function hashDocPayload(payload: any): string {
  return crypto.createHash('sha1').update(JSON.stringify(payload)).digest('hex');
}

function mergeById<T extends { id?: string }>(...lists: Array<T[] | undefined>): T[] {
  const map = new Map<string, T>();
  for (const list of lists) {
    if (!Array.isArray(list)) continue;
    for (const item of list) {
      if (item && item.id) {
        map.set(item.id, item);
      }
    }
  }
  return Array.from(map.values());
}

function mergeTransactionsPreferNewest(...lists: Array<any[] | undefined>): any[] {
  const map = new Map<string, any>();
  for (const list of lists) {
    if (!Array.isArray(list)) continue;
    for (const item of list) {
      if (!item || !item.id) continue;
      const prev = map.get(item.id);
      if (!prev) {
        map.set(item.id, item);
        continue;
      }
      const prevMs = new Date(prev.updatedAt || prev.createdAt || 0).getTime();
      const nextMs = new Date(item.updatedAt || item.createdAt || 0).getTime();
      if (nextMs >= prevMs) {
        map.set(item.id, item);
      }
    }
  }
  return Array.from(map.values());
}

function mergeTombstoneMaps(...maps: Array<Record<string, string> | undefined>): Record<string, string> {
  const result: Record<string, string> = {};
  for (const m of maps) {
    if (!m || typeof m !== 'object') continue;
    for (const [id, iso] of Object.entries(m)) {
      if (!id || !iso) continue;
      const curMs = result[id] ? new Date(result[id]).getTime() : 0;
      const nextMs = new Date(iso).getTime();
      if (!result[id] || (!isNaN(nextMs) && nextMs >= curMs)) {
        result[id] = iso;
      }
    }
  }
  return result;
}

function applyTombstoneFiltering(ws: any) {
  if (!ws || typeof ws !== 'object') return;
  if (!ws.deletedTransactionTombstones || typeof ws.deletedTransactionTombstones !== 'object') {
    ws.deletedTransactionTombstones = {};
  }
  if (!ws.restoredTransactionTombstones || typeof ws.restoredTransactionTombstones !== 'object') {
    ws.restoredTransactionTombstones = {};
  }
  const delIds = Array.isArray(ws.deletedTransactionIds) ? ws.deletedTransactionIds : [];
  for (const delId of delIds) {
    if (delId && !ws.deletedTransactionTombstones[delId] && !ws.restoredTransactionTombstones[delId]) {
      ws.deletedTransactionTombstones[delId] = ws.lastUpdated || '1970-01-01T00:00:00.000Z';
    }
  }
  const activeDeletedSet = new Set<string>();
  for (const [id, delIso] of Object.entries(ws.deletedTransactionTombstones)) {
    const delMs = new Date(String(delIso || 0)).getTime();
    const restIso = ws.restoredTransactionTombstones[id];
    const restMs = restIso ? new Date(String(restIso)).getTime() : 0;
    if (!restIso || delMs > restMs) {
      activeDeletedSet.add(id);
    }
  }
  for (const id of delIds) {
    if (id && !ws.restoredTransactionTombstones[id]) {
      activeDeletedSet.add(id);
    }
  }
  ws.deletedTransactionIds = Array.from(activeDeletedSet).slice(-10000);
  if (activeDeletedSet.size > 0 && Array.isArray(ws.transactions)) {
    ws.transactions = ws.transactions.filter((t: any) => t && !activeDeletedSet.has(t.id));
  }
}

async function syncFromFirestoreNow(isBoot: boolean = false): Promise<boolean> {
  if (!firestoreDb) {
    if (isBoot) {
      hasBootHydrated = true;
      cloudReadSucceeded = true;
    }
    return false;
  }
  if (activeCloudPullPromise) {
    return activeCloudPullPromise;
  }

  const runPull = async (): Promise<boolean> => {
    try {
      if (isBoot) {
        console.log('[Cloud Firestore] Hydrating store from Cloud Firestore...');
      }
      const [systemSnap, logsSnap, appSettingsSnap, usersColSnap, wsColSnap, archivesColSnap, txnsColSnap] = await withFirestoreTimeout(
        Promise.all([
          getDoc(doc(firestoreDb, 'system', 'cashbook_store')),
          getDoc(doc(firestoreDb, 'system', 'activity_logs')).catch(() => null),
          getDoc(doc(firestoreDb, 'system', 'app_settings')).catch(() => null),
          getDocs(collection(firestoreDb, 'users')).catch(() => null),
          getDocs(collection(firestoreDb, 'workspaces')).catch(() => null),
          getDocs(collection(firestoreDb, 'restore_archives')).catch(() => null),
          getDocs(collection(firestoreDb, 'transactions')).catch(() => null)
        ]),
        'pull_all',
        FIRESTORE_READ_TIMEOUT_MS
      );

      cloudReadSucceeded = true;
      lastCloudPullAtMs = Date.now();
      const localStore = readStore();
      const cloudData = systemSnap.exists() ? systemSnap.data() : null;
      if (cloudData?.lastUpdated) {
        lastRemoteSystemUpdated = String(cloudData.lastUpdated);
      }
      const cloudLogsData = logsSnap && logsSnap.exists() ? logsSnap.data() : null;
      const cloudSettingsData = appSettingsSnap && appSettingsSnap.exists() ? appSettingsSnap.data() : null;
      const hasAnyCloudData = Boolean(
        cloudData ||
        cloudLogsData ||
        cloudSettingsData ||
        (usersColSnap && !usersColSnap.empty) ||
        (wsColSnap && !wsColSnap.empty) ||
        (archivesColSnap && !archivesColSnap.empty) ||
        (txnsColSnap && !txnsColSnap.empty)
      );

      if (!hasAnyCloudData) {
        hasBootHydrated = true;
        lastCloudSyncTime = new Date().toISOString();
        cloudSyncStatus = 'synced';
        if (isBoot && !isStoreDefaultEmpty(localStore)) {
          console.log('[Cloud Firestore] Scheduling initial Cloud Firestore seed...');
          setTimeout(() => { void pushToFirestore(getStoreFast()); }, 150);
        }
        return false;
      }

      let hasUpdates = false;
      let localHadNewerThanCloud = false;
      const beforeSig = isBoot ? '' : JSON.stringify(localStore);

      // Union deletedUserIds so deleted users never resurrect across local/cloud
      const mergedDeletedUserIds = Array.from(new Set([
        ...(Array.isArray(localStore.deletedUserIds) ? localStore.deletedUserIds : []),
        ...(Array.isArray(cloudData?.deletedUserIds) ? cloudData.deletedUserIds : [])
      ]));
      localStore.deletedUserIds = mergedDeletedUserIds;
      const deletedUserSet = new Set(mergedDeletedUserIds);

      const prevLen = localStore.users.length;
      localStore.users = localStore.users.filter((u: any) => !deletedUserSet.has(u.id));
      if (localStore.users.length !== prevLen) hasUpdates = true;

      // Collect all cloud users from both system/cashbook_store and users/{id} collection (preferring newer updatedAt)
      const cloudUsersMap = new Map<string, any>();
      if (Array.isArray(cloudData?.users)) {
        cloudData.users.forEach((u: any) => {
          if (u && u.id) cloudUsersMap.set(u.id, u);
        });
      }
      if (usersColSnap && !usersColSnap.empty) {
        usersColSnap.forEach((docSnap: any) => {
          const d = docSnap.data();
          if (!d || !d.id) return;
          const prevU = cloudUsersMap.get(d.id);
          const prevTime = prevU ? new Date(prevU.updatedAt || prevU.createdAt || 0).getTime() : 0;
          const docTime = new Date(d.updatedAt || d.createdAt || 0).getTime();
          if (!prevU || docTime >= prevTime) {
            cloudUsersMap.set(d.id, d);
          }
        });
      }

      cloudUsersMap.forEach((cloudUser: any) => {
        if (!cloudUser || !cloudUser.id || deletedUserSet.has(cloudUser.id)) return;
        const existingIdx = localStore.users.findIndex(
          (u: any) => u.id === cloudUser.id || (u.username || '').toLowerCase() === (cloudUser.username || '').toLowerCase()
        );
        if (existingIdx === -1) {
          localStore.users.push(cloudUser);
          hasUpdates = true;
        } else {
          const cloudUTime = new Date(cloudUser.updatedAt || cloudUser.createdAt || 0).getTime();
          const localUTime = new Date(localStore.users[existingIdx].updatedAt || localStore.users[existingIdx].createdAt || 0).getTime();
          if (cloudUTime > localUTime) {
            localStore.users[existingIdx] = { ...cloudUser };
            hasUpdates = true;
          }
        }
      });

      // Collect cloud workspaces & ALWAYS merge transactions + tombstones between system/cashbook_store and workspaces/{id}
      const cloudWorkspacesMap: Record<string, any> = {};
      if (cloudData?.workspaces && typeof cloudData.workspaces === 'object') {
        Object.entries(cloudData.workspaces).forEach(([k, v]) => {
          cloudWorkspacesMap[k] = v;
        });
      }
      if (wsColSnap && !wsColSnap.empty) {
        wsColSnap.forEach((docSnap: any) => {
          const d = docSnap.data();
          if (!d) return;
          const prev = cloudWorkspacesMap[docSnap.id];
          if (!prev) {
            cloudWorkspacesMap[docSnap.id] = d;
            return;
          }
          const prevTime = new Date(prev.lastUpdated || 0).getTime();
          const docTime = new Date(d.lastUpdated || 0).getTime();
          const newer = docTime >= prevTime;
          const chosenDoc = newer ? d : prev;
          const olderDoc = newer ? prev : d;
          const mergedDocTxns = mergeTransactionsPreferNewest(olderDoc.transactions, chosenDoc.transactions);
          cloudWorkspacesMap[docSnap.id] = {
            ...olderDoc,
            ...chosenDoc,
            transactions: mergedDocTxns,
            investmentHistory: mergeById(olderDoc.investmentHistory, chosenDoc.investmentHistory),
            customLogoUrl: d.customLogoUrl || prev?.customLogoUrl || '',
            deletedTransactionIds: Array.from(new Set([
              ...(Array.isArray(prev?.deletedTransactionIds) ? prev.deletedTransactionIds : []),
              ...(Array.isArray(d.deletedTransactionIds) ? d.deletedTransactionIds : [])
            ])),
            deletedTransactionTombstones: mergeTombstoneMaps(prev?.deletedTransactionTombstones, d.deletedTransactionTombstones),
            restoredTransactionTombstones: mergeTombstoneMaps(prev?.restoredTransactionTombstones, d.restoredTransactionTombstones),
            quickRestoreTxns: mergeById(prev?.quickRestoreTxns, d.quickRestoreTxns),
            quickRestoreResetSnapshots: mergeById(prev?.quickRestoreResetSnapshots, d.quickRestoreResetSnapshots)
          };
        });
      }

      const cloudArchivesMap: Record<string, any> = {};
      if (archivesColSnap && !archivesColSnap.empty) {
        archivesColSnap.forEach((docSnap: any) => {
          cloudArchivesMap[docSnap.id] = docSnap.data();
        });
      }

      // Parse per-transaction atomic docs (`transactions/{txnId}`) for fine-grained deletion/addition permanence
      const perOwnerCloudTxns: Record<string, any[]> = {};
      const perOwnerCloudDelTombstones: Record<string, Record<string, string>> = {};
      const perOwnerCloudRestTombstones: Record<string, Record<string, string>> = {};
      if (txnsColSnap && !txnsColSnap.empty) {
        txnsColSnap.forEach((docSnap: any) => {
          const d = docSnap.data();
          if (!d) return;
          const txnId = String(d.id || docSnap.id || '');
          const ownerId = String(d.ownerId || DEFAULT_OWNER_ID);
          if (!txnId) return;
          lastSyncedDocHashes.set(`transactions/${txnId}`, hashDocPayload(d));
          if (d._deleted === true) {
            const delIso = String(d.deletedAt || d.updatedAt || '');
            const restIso = String(d.restoredAt || '');
            if (delIso && (!restIso || new Date(delIso).getTime() >= new Date(restIso).getTime())) {
              if (!perOwnerCloudDelTombstones[ownerId]) perOwnerCloudDelTombstones[ownerId] = {};
              perOwnerCloudDelTombstones[ownerId][txnId] = delIso;
            }
          } else {
            const { _deleted: _d, deletedAt: _delAt, restoredAt: _restAt, ...cleanTxn } = d;
            if (!perOwnerCloudTxns[ownerId]) perOwnerCloudTxns[ownerId] = [];
            perOwnerCloudTxns[ownerId].push(cleanTxn);
            if (_restAt) {
              if (!perOwnerCloudRestTombstones[ownerId]) perOwnerCloudRestTombstones[ownerId] = {};
              perOwnerCloudRestTombstones[ownerId][txnId] = String(_restAt);
            }
          }
        });
      }

      const allOwnerIds = new Set([
        ...Object.keys(localStore.workspaces || {}),
        ...Object.keys(cloudWorkspacesMap),
        ...Object.keys(cloudArchivesMap),
        ...Object.keys(perOwnerCloudTxns),
        ...Object.keys(perOwnerCloudDelTombstones)
      ]);

      allOwnerIds.forEach((ownerId) => {
        if (deletedUserSet.has(ownerId)) {
          if (localStore.workspaces[ownerId]) {
            delete localStore.workspaces[ownerId];
            hasUpdates = true;
          }
          return;
        }

        const localWs = localStore.workspaces[ownerId];
        const cloudWs = cloudWorkspacesMap[ownerId];
        const archiveWs = cloudArchivesMap[ownerId];
        const perDocTxns = perOwnerCloudTxns[ownerId] || [];
        const perDocDelTombstones = perOwnerCloudDelTombstones[ownerId];
        const perDocRestTombstones = perOwnerCloudRestTombstones[ownerId];

        if (!localWs && cloudWs) {
          const nextWs = {
            ...cloudWs,
            transactions: sortTransactionsChronologicalDesc(mergeTransactionsPreferNewest(cloudWs.transactions, perDocTxns)),
            customLogoUrl: cloudWs.customLogoUrl || (ownerId === DEFAULT_OWNER_ID ? (cloudSettingsData?.customLogoUrl || '') : ''),
            deletedTransactionTombstones: mergeTombstoneMaps(cloudWs.deletedTransactionTombstones, archiveWs?.deletedTransactionTombstones, perDocDelTombstones),
            restoredTransactionTombstones: mergeTombstoneMaps(cloudWs.restoredTransactionTombstones, archiveWs?.restoredTransactionTombstones, perDocRestTombstones),
            deletedTransactionIds: Array.from(new Set([
              ...(Array.isArray(cloudWs.deletedTransactionIds) ? cloudWs.deletedTransactionIds : []),
              ...(Array.isArray(archiveWs?.deletedTransactionIds) ? archiveWs.deletedTransactionIds : []),
              ...(perDocDelTombstones ? Object.keys(perDocDelTombstones) : [])
            ])),
            quickRestoreTxns: mergeById(cloudWs.quickRestoreTxns, archiveWs?.quickRestoreTxns),
            quickRestoreResetSnapshots: mergeById(cloudWs.quickRestoreResetSnapshots, archiveWs?.quickRestoreResetSnapshots)
          };
          applyTombstoneFiltering(nextWs);
          localStore.workspaces[ownerId] = nextWs;
          hasUpdates = true;
          return;
        }

        if (localWs && cloudWs) {
          const cloudTime = new Date(cloudWs.lastUpdated || 0).getTime();
          const localTime = new Date(localWs.lastUpdated || 0).getTime();
          const chosen = cloudTime >= localTime ? { ...cloudWs } : { ...localWs };
          const other = cloudTime >= localTime ? localWs : cloudWs;
          const chosenTime = Math.max(cloudTime, localTime);
          const chosenRestoredTime = new Date(chosen.restoredAt || 0).getTime();
          const chosenResetTime = new Date(chosen.resetAt || 0).getTime();
          const otherResetTime = new Date(other.resetAt || 0).getTime();

          // Only honor explicit workspace reset if it is strictly newer than the other snapshot AND newer than any restore
          let activeResetTime = 0;
          if (otherResetTime > chosenTime && chosenRestoredTime < otherResetTime) {
            chosen.resetAt = new Date(otherResetTime).toISOString();
            chosen.initialInvestment = 0;
            chosen.investmentHistory = [];
            chosen.accounts = createDefaultAccounts(ownerId);
            chosen.transactions = [];
            activeResetTime = otherResetTime;
          } else if (chosenResetTime > 0 && (chosen.transactions || []).length === 0 && chosenRestoredTime < chosenResetTime) {
            activeResetTime = chosenResetTime;
          } else {
            // Preserve ALL non-deleted transactions from BOTH local, cloud, and per-doc collection
            chosen.transactions = mergeTransactionsPreferNewest(other.transactions, chosen.transactions, perDocTxns);
            if (chosen.transactions.length > 0 && chosen.resetAt) {
              chosen.resetAt = '';
            }
          }

          if (activeResetTime === 0) {
            const accMap = new Map<string, any>();
            for (const acc of [...(other.accounts || []), ...(chosen.accounts || [])]) {
              if (!acc || !acc.id) continue;
              const existingAcc = accMap.get(acc.id);
              if (!existingAcc || new Date(acc.updatedAt || 0).getTime() >= new Date(existingAcc.updatedAt || 0).getTime()) {
                accMap.set(acc.id, acc);
              }
            }
            if (accMap.size > 0) {
              chosen.accounts = Array.from(accMap.values());
            }
            chosen.investmentHistory = mergeById(other.investmentHistory, chosen.investmentHistory);
          }

          if (!chosen.customLogoUrl) {
            chosen.customLogoUrl = other.customLogoUrl || (ownerId === DEFAULT_OWNER_ID ? (cloudSettingsData?.customLogoUrl || '') : '');
          }

          const mergedCalc = mergeAdminCalculatorData(localWs.adminCalculatorData, cloudWs.adminCalculatorData);
          if (mergedCalc) {
            chosen.adminCalculatorData = mergedCalc;
          }

          // Strictly merge deletion and restoration tombstones across local, cloud, archive, and per-doc collection
          chosen.deletedTransactionTombstones = mergeTombstoneMaps(
            localWs.deletedTransactionTombstones,
            cloudWs.deletedTransactionTombstones,
            archiveWs?.deletedTransactionTombstones,
            perDocDelTombstones
          );
          chosen.restoredTransactionTombstones = mergeTombstoneMaps(
            localWs.restoredTransactionTombstones,
            cloudWs.restoredTransactionTombstones,
            archiveWs?.restoredTransactionTombstones,
            perDocRestTombstones
          );
          const otherDeletedIds = (Math.min(cloudTime, localTime) > chosenRestoredTime) ? other.deletedTransactionIds : [];
          chosen.deletedTransactionIds = Array.from(new Set([
            ...(Array.isArray(chosen.deletedTransactionIds) ? chosen.deletedTransactionIds : []),
            ...(Array.isArray(otherDeletedIds) ? otherDeletedIds : []),
            ...(Array.isArray(archiveWs?.deletedTransactionIds) && (new Date(archiveWs.lastUpdated || 0).getTime() > chosenRestoredTime) ? archiveWs.deletedTransactionIds : []),
            ...(perDocDelTombstones ? Object.keys(perDocDelTombstones) : [])
          ])).slice(-10000);
          applyTombstoneFiltering(chosen);
          chosen.transactions = sortTransactionsChronologicalDesc(chosen.transactions || []);

          const retentionCutoff = Date.now() - ARCHIVE_RETENTION_MS;
          chosen.quickRestoreTxns = mergeById(
            localWs.quickRestoreTxns,
            cloudWs.quickRestoreTxns,
            archiveWs?.quickRestoreTxns
          ).filter((item: any) => item && new Date(item.deletedAt || 0).getTime() >= retentionCutoff).slice(-2000);

          chosen.quickRestoreResetSnapshots = mergeById(
            localWs.quickRestoreResetSnapshots,
            cloudWs.quickRestoreResetSnapshots,
            archiveWs?.quickRestoreResetSnapshots
          ).filter((s: any) => s && new Date(s.savedAt || 0).getTime() >= retentionCutoff).slice(-25);

          localStore.workspaces[ownerId] = chosen;
          hasUpdates = true;
        } else if (localWs && (archiveWs || perDocTxns.length > 0 || perDocDelTombstones || perDocRestTombstones)) {
          const retentionCutoff = Date.now() - ARCHIVE_RETENTION_MS;
          if (perDocTxns.length > 0) {
            localWs.transactions = sortTransactionsChronologicalDesc(mergeTransactionsPreferNewest(localWs.transactions, perDocTxns));
          }
          localWs.deletedTransactionTombstones = mergeTombstoneMaps(localWs.deletedTransactionTombstones, archiveWs?.deletedTransactionTombstones, perDocDelTombstones);
          localWs.restoredTransactionTombstones = mergeTombstoneMaps(localWs.restoredTransactionTombstones, archiveWs?.restoredTransactionTombstones, perDocRestTombstones);
          applyTombstoneFiltering(localWs);
          if (archiveWs) {
            localWs.quickRestoreTxns = mergeById(localWs.quickRestoreTxns, archiveWs.quickRestoreTxns)
              .filter((item: any) => item && new Date(item.deletedAt || 0).getTime() >= retentionCutoff).slice(-2000);
            localWs.quickRestoreResetSnapshots = mergeById(localWs.quickRestoreResetSnapshots, archiveWs.quickRestoreResetSnapshots)
              .filter((s: any) => s && new Date(s.savedAt || 0).getTime() >= retentionCutoff).slice(-25);
          }
          hasUpdates = true;
        }
      });

      // Merge Activity Logs & Super Admin Log Deletion Tombstones
      const mergedDeletedLogIds = Array.from(new Set([
        ...(Array.isArray(localStore.deletedLogIds) ? localStore.deletedLogIds : []),
        ...(Array.isArray(cloudLogsData?.deletedLogIds) ? cloudLogsData.deletedLogIds : [])
      ])).slice(-2000);
      const localClearedMs = localStore.logsClearedBefore ? new Date(localStore.logsClearedBefore).getTime() : 0;
      const cloudClearedMs = cloudLogsData?.logsClearedBefore ? new Date(cloudLogsData.logsClearedBefore).getTime() : 0;
      const newestClearedIso = cloudClearedMs > localClearedMs
        ? (cloudLogsData?.logsClearedBefore || '')
        : (localStore.logsClearedBefore || '');
      const newestClearedMs = Math.max(localClearedMs, cloudClearedMs);
      const delLogSet = new Set(mergedDeletedLogIds);
      const mergedLogs = mergeById(
        Array.isArray(localStore.activityLogs) ? localStore.activityLogs : [],
        Array.isArray(cloudLogsData?.logs) ? cloudLogsData.logs : []
      )
        .filter((l: any) => {
          if (!l || !l.id || delLogSet.has(l.id)) return false;
          if (newestClearedMs > 0 && new Date(l.timestamp || 0).getTime() <= newestClearedMs) return false;
          return true;
        })
        .sort((a: any, b: any) => String(b.timestamp || '').localeCompare(String(a.timestamp || '')))
        .slice(0, 600);

      localStore.deletedLogIds = mergedDeletedLogIds;
      localStore.logsClearedBefore = newestClearedIso;
      localStore.activityLogs = mergedLogs;
      if (cloudLogsData) hasUpdates = true;

      if (wsColSnap && !wsColSnap.empty) {
        wsColSnap.forEach((docSnap: any) => {
          const d = docSnap.data();
          if (d) {
            lastSyncedDocHashes.set(`workspaces/${docSnap.id}`, hashDocPayload(d));
          }
        });
      }
      if (archivesColSnap && !archivesColSnap.empty) {
        archivesColSnap.forEach((docSnap: any) => {
          const d = docSnap.data();
          if (d) {
            lastSyncedDocHashes.set(`restore_archives/${docSnap.id}`, hashDocPayload(d));
          }
        });
      }
      if (usersColSnap && !usersColSnap.empty) {
        usersColSnap.forEach((docSnap: any) => {
          const d = docSnap.data();
          if (d && d.id) {
            lastSyncedDocHashes.set(`users/${d.id}`, hashDocPayload(d));
          }
        });
      }

      // Track if local store had newer mutations than cloud before boot so we push diffs asynchronously without blocking boot
      for (const [ownerId, localWs] of Object.entries(localStore.workspaces || {}) as Array<[string, any]>) {
        const cloudWs = cloudWorkspacesMap[ownerId];
        if (!cloudWs || new Date(localWs?.lastUpdated || 0).getTime() > new Date(cloudWs?.lastUpdated || 0).getTime()) {
          localHadNewerThanCloud = true;
          break;
        }
      }

      hasBootHydrated = true;
      const changedOnDisk = isBoot ? hasUpdates : (JSON.stringify(localStore) !== beforeSig);
      if (changedOnDisk) {
        writeStore(localStore, false);
        if (isBoot) {
          console.log('[Cloud Firestore] Local storage updated from Cloud Firestore!');
        } else {
          syncSmsInboxListeners();
        }
      }
      if (isBoot && localHadNewerThanCloud) {
        setTimeout(() => { void pushToFirestore(getStoreFast()); }, 200);
      }
      lastCloudSyncTime = new Date().toISOString();
      cloudSyncStatus = 'synced';
      return changedOnDisk;
    } catch (err: any) {
      if (isBoot) {
        console.error('[Cloud Firestore] Failed initial hydration:', err?.code || '', err?.message || err);
        hasBootHydrated = true;
      }
      cloudSyncStatus = 'error';
      pendingCloudSync = true;
      return false;
    } finally {
      activeCloudPullPromise = null;
    }
  };

  activeCloudPullPromise = runPull();
  return activeCloudPullPromise;
}

async function syncFromFirestoreOnBoot() {
  return syncFromFirestoreNow(true);
}

let lastQuotaProbeAtMs = 0;
async function probeFirestoreQuotaExceeded(force: boolean = false): Promise<boolean> {
  if (!firestoreConfig?.projectId || !firestoreConfig?.apiKey) return cloudQuotaExceeded;
  if (!force && Date.now() - lastQuotaProbeAtMs < 20000) return cloudQuotaExceeded;
  lastQuotaProbeAtMs = Date.now();
  const dbId = firestoreConfig.firestoreDatabaseId || '(default)';
  const url = `https://firestore.googleapis.com/v1/projects/${encodeURIComponent(firestoreConfig.projectId)}/databases/${encodeURIComponent(dbId)}/documents/system/quota_probe?key=${encodeURIComponent(firestoreConfig.apiKey)}`;
  const controller = new AbortController();
  const timer = setTimeout(() => controller.abort(), 3000);
  try {
    const res = await fetch(url, {
      method: 'PATCH',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ fields: { ts: { stringValue: new Date().toISOString() } } }),
      signal: controller.signal
    });
    if (res.status === 429) {
      cloudQuotaExceeded = true;
      lastCloudErrorMsg = 'RESOURCE_EXHAUSTED: Free daily write units quota exceeded';
      cloudWriteCooldownUntilMs = Date.now() + 3 * 60 * 1000;
      cloudSyncStatus = 'error';
      pendingCloudSync = true;
      return true;
    }
    if (res.ok) {
      cloudQuotaExceeded = false;
      lastCloudErrorMsg = '';
      return false;
    }
    const text = await res.text().catch(() => '');
    if (text.includes('RESOURCE_EXHAUSTED') || text.includes('Quota limit exceeded')) {
      cloudQuotaExceeded = true;
      lastCloudErrorMsg = 'RESOURCE_EXHAUSTED: Free daily write units quota exceeded';
      cloudWriteCooldownUntilMs = Date.now() + 3 * 60 * 1000;
      cloudSyncStatus = 'error';
      pendingCloudSync = true;
      return true;
    }
  } catch {
    // ignore probe network error
  } finally {
    clearTimeout(timer);
  }
  return cloudQuotaExceeded;
}

async function executeFirestoreMirror(snapshot: any, skipPrePull: boolean = false): Promise<void> {
  if (!firestoreDb) return;
  try {
    // Pull & merge remote changes from Firestore first if stale (>2.5s) or boot read never succeeded,
    // so two server instances (e.g. Shared App + Dev App) NEVER overwrite each other's additions or deletions.
    if (!skipPrePull && (!cloudReadSucceeded || Date.now() - lastCloudPullAtMs > 2500)) {
      await syncFromFirestoreNow(false);
      if (!cloudReadSucceeded) {
        pendingCloudSync = true;
        return;
      }
      snapshot = getStoreFast();
    }

    if (Date.now() < cloudWriteCooldownUntilMs) {
      pendingCloudSync = true;
      return;
    }

    const nowIso = new Date().toISOString();
    const lightWorkspaces: Record<string, any> = {};
    const compactSystemWorkspaces: Record<string, any> = {};
    const restoreArchives: Record<string, any> = {};
    let primaryCustomLogoUrl = '';

    if (snapshot.workspaces && typeof snapshot.workspaces === 'object') {
      for (const [wsId, wsRaw] of Object.entries(snapshot.workspaces)) {
        const ws: any = wsRaw || {};
        if (wsId === DEFAULT_OWNER_ID && typeof ws.customLogoUrl === 'string' && ws.customLogoUrl) {
          primaryCustomLogoUrl = ws.customLogoUrl;
        } else if (!primaryCustomLogoUrl && typeof ws.customLogoUrl === 'string' && ws.customLogoUrl) {
          primaryCustomLogoUrl = ws.customLogoUrl;
        }
        const {
          quickRestoreTxns = [],
          quickRestoreResetSnapshots = [],
          ...wsWithoutHeavyArchives
        } = ws;
        lightWorkspaces[wsId] = wsWithoutHeavyArchives;
        compactSystemWorkspaces[wsId] = { lastUpdated: ws.lastUpdated || '' };
        restoreArchives[wsId] = {
          ownerId: wsId,
          quickRestoreTxns: Array.isArray(quickRestoreTxns) ? quickRestoreTxns : [],
          quickRestoreResetSnapshots: Array.isArray(quickRestoreResetSnapshots) ? quickRestoreResetSnapshots : [],
          deletedTransactionIds: Array.isArray(ws.deletedTransactionIds) ? ws.deletedTransactionIds : [],
          deletedTransactionTombstones: ws.deletedTransactionTombstones || {},
          restoredTransactionTombstones: ws.restoredTransactionTombstones || {},
          lastUpdated: ws.lastUpdated || nowIso
        };
      }
    }

    const mirrorOps: Promise<any>[] = [];
    let mirrorHadError = false;
    let mirrorHadTimeout = false;
    const handleWriteFailure = (docKey: string, err: any) => {
      mirrorHadError = true;
      const errMsg = String(err?.message || err || '');
      const errCode = String(err?.code || '');
      const isQuotaExceeded =
        errCode.includes('resource-exhausted') ||
        errMsg.includes('RESOURCE_EXHAUSTED') ||
        errMsg.includes('Quota limit exceeded');
      const isTimeout =
        errCode.includes('deadline-exceeded') ||
        errMsg.includes('timeout');
      const isQuotaOrTimeout = isQuotaExceeded || isTimeout;
      if (isQuotaExceeded) {
        cloudQuotaExceeded = true;
        lastCloudErrorMsg = errMsg;
      } else if (isTimeout) {
        mirrorHadTimeout = true;
      }
      if (isQuotaOrTimeout) {
        cloudWriteCooldownUntilMs = Date.now() + 3 * 60 * 1000;
        if (Date.now() - lastQuotaWarnAtMs > 60000) {
          lastQuotaWarnAtMs = Date.now();
          console.warn(`[Cloud Firestore] Write quota/timeout hit on ${docKey}; pausing cloud writes for 3m (local disk store remains 100% durable).`);
        }
      } else {
        lastCloudErrorMsg = errMsg;
        console.error(`[Cloud Firestore] Mirror error (${docKey}):`, errCode, errMsg);
      }
    };

    const writeIfChanged = (docKey: string, ref: any, dataForHash: any, payloadToWrite: any, onSuccess?: () => void) => {
      const nextHash = hashDocPayload(dataForHash);
      if (lastSyncedDocHashes.get(docKey) === nextHash) return;
      mirrorOps.push(
        withFirestoreTimeout(setDoc(ref, payloadToWrite), docKey, FIRESTORE_WRITE_TIMEOUT_MS)
          .then(() => {
            lastSyncedDocHashes.set(docKey, nextHash);
            if (onSuccess) onSuccess();
          })
          .catch((err: any) => handleWriteFailure(docKey, err))
      );
    };

    const logsHashPayload = {
      logs: Array.isArray(snapshot.activityLogs) ? snapshot.activityLogs.slice(0, 60) : [],
      deletedLogIds: Array.isArray(snapshot.deletedLogIds) ? snapshot.deletedLogIds.slice(-2000) : [],
      logsClearedBefore: snapshot.logsClearedBefore || ''
    };
    writeIfChanged(
      'system/activity_logs',
      doc(firestoreDb, 'system', 'activity_logs'),
      logsHashPayload,
      { ...logsHashPayload, lastUpdated: nowIso }
    );

    const settingsHashPayload = { customLogoUrl: primaryCustomLogoUrl };
    writeIfChanged(
      'system/app_settings',
      doc(firestoreDb, 'system', 'app_settings'),
      settingsHashPayload,
      { ...settingsHashPayload, lastUpdated: nowIso }
    );

    if (Array.isArray(snapshot.users)) {
      for (const u of snapshot.users) {
        if (u.id) {
          writeIfChanged(`users/${u.id}`, doc(firestoreDb, 'users', u.id), u, u);
        }
      }
    }
    if (Array.isArray(snapshot.deletedUserIds)) {
      for (const delUid of snapshot.deletedUserIds) {
        if (delUid && !lastSyncedDocHashes.has(`deletedUser/${delUid}`)) {
          const delOps = withFirestoreTimeout(
            Promise.all([
              deleteDoc(doc(firestoreDb, 'users', delUid)),
              deleteDoc(doc(firestoreDb, 'workspaces', delUid)),
              deleteDoc(doc(firestoreDb, 'restore_archives', delUid))
            ]),
            `deletedUser/${delUid}`,
            FIRESTORE_WRITE_TIMEOUT_MS
          )
            .then(() => {
              lastSyncedDocHashes.set(`deletedUser/${delUid}`, '1');
              lastSyncedDocHashes.delete(`users/${delUid}`);
              lastSyncedDocHashes.delete(`workspaces/${delUid}`);
              lastSyncedDocHashes.delete(`restore_archives/${delUid}`);
            })
            .catch((err: any) => handleWriteFailure(`deletedUser/${delUid}`, err));
          mirrorOps.push(delOps);
        }
      }
    }

    for (const [wsId, wsData] of Object.entries(lightWorkspaces)) {
      writeIfChanged(`workspaces/${wsId}`, doc(firestoreDb, 'workspaces', wsId), wsData, wsData);

      // Atomic per-transaction mirror (`transactions/{id}`) ONLY for dirty/recent mutations to protect deletions & additions with minimal write units
      const recentCutoffMs = Date.now() - 48 * 60 * 60 * 1000;
      const activeTxnMap = new Map<string, any>();
      if (Array.isArray(wsData.transactions)) {
        for (const t of wsData.transactions) {
          if (!t || !t.id) continue;
          activeTxnMap.set(t.id, t);
          const txnMs = new Date(t.updatedAt || t.createdAt || 0).getTime();
          if (dirtyTransactionIds.has(t.id) || txnMs >= recentCutoffMs) {
            const restIso = wsData.restoredTransactionTombstones?.[t.id] || '';
            const payload = {
              ...t,
              ownerId: t.ownerId || wsId,
              _deleted: false,
              ...(restIso ? { restoredAt: restIso } : {})
            };
            writeIfChanged(
              `transactions/${t.id}`,
              doc(firestoreDb, 'transactions', t.id),
              payload,
              payload,
              () => dirtyTransactionIds.delete(t.id)
            );
          }
        }
      }
      const delTombstones = wsData.deletedTransactionTombstones || {};
      const restTombstones = wsData.restoredTransactionTombstones || {};
      for (const [delId, delIsoRaw] of Object.entries(delTombstones)) {
        if (activeTxnMap.has(delId)) continue;
        const delIso = String(delIsoRaw || '');
        const delMs = new Date(delIso || 0).getTime();
        const restIso = String(restTombstones[delId] || '');
        const restMs = restIso ? new Date(restIso).getTime() : 0;
        if (restIso && delMs <= restMs) continue;
        if (dirtyTransactionIds.has(delId) || delMs >= recentCutoffMs) {
          const payload = {
            id: delId,
            ownerId: wsId,
            _deleted: true,
            deletedAt: delIso || nowIso,
            restoredAt: restIso,
            updatedAt: delIso || nowIso
          };
          writeIfChanged(
            `transactions/${delId}`,
            doc(firestoreDb, 'transactions', delId),
            payload,
            payload,
            () => dirtyTransactionIds.delete(delId)
          );
        }
      }
    }
    for (const [wsId, archData] of Object.entries(restoreArchives)) {
      writeIfChanged(`restore_archives/${wsId}`, doc(firestoreDb, 'restore_archives', wsId), archData, archData);
    }

    // Store lightweight sharded manifest in system/cashbook_store to avoid 2x write-unit duplication
    const shardedData = {
      userCount: snapshot.users?.length || 0,
      workspaceCount: Object.keys(compactSystemWorkspaces).length,
      users: snapshot.users || [],
      deletedUserIds: snapshot.deletedUserIds || [],
      workspacesUpdatedSig: Object.entries(compactSystemWorkspaces)
        .map(([k, v]: [string, any]) => `${k}:${v?.lastUpdated || ''}`)
        .sort()
        .join(','),
      workspacesSharded: true
    };
    writeIfChanged(
      'system/cashbook_store',
      doc(firestoreDb, 'system', 'cashbook_store'),
      shardedData,
      { ...shardedData, lastUpdated: nowIso }
    );

    if (mirrorOps.length > 0) {
      await Promise.all(mirrorOps);
    }

    if (mirrorHadError) {
      pendingCloudSync = true;
      cloudSyncStatus = 'error';
      if (mirrorHadTimeout && !cloudQuotaExceeded) {
        await probeFirestoreQuotaExceeded(true);
      }
    } else {
      cloudQuotaExceeded = false;
      lastCloudErrorMsg = '';
      lastRemoteSystemUpdated = nowIso;
      lastCloudPullAtMs = Date.now();
      lastCloudSyncTime = nowIso;
      cloudSyncStatus = 'synced';
      pendingCloudSync = false;
    }
  } catch (err: any) {
    console.error('[Cloud Firestore] Error saving to Cloud Firestore:', err?.code || '', err?.message || err);
    pendingCloudSync = true;
    cloudSyncStatus = 'error';
  }
}

function pushToFirestore(normalizedStore: any): Promise<void> {
  if (!firestoreDb) return Promise.resolve();
  // Never overwrite Cloud Firestore if boot cloud read hasn't succeeded yet
  if ((!hasBootHydrated || !cloudReadSucceeded) && isStoreDefaultEmpty(normalizedStore)) {
    return Promise.resolve();
  }
  queuedCloudSnapshot = JSON.parse(JSON.stringify(normalizedStore));
  if (!activeCloudPushPromise) {
    const drain = async () => {
      while (queuedCloudSnapshot) {
        const snap = queuedCloudSnapshot;
        queuedCloudSnapshot = null;
        await executeFirestoreMirror(snap);
      }
    };
    activeCloudPushPromise = drain().finally(() => {
      activeCloudPushPromise = null;
      if (queuedCloudSnapshot && Date.now() >= cloudWriteCooldownUntilMs) {
        void pushToFirestore(queuedCloudSnapshot);
      }
    });
  }
  return activeCloudPushPromise;
}

async function persistCriticalToFirestore(savedStore: any): Promise<void> {
  if (!firestoreDb) return;
  if (Date.now() < cloudWriteCooldownUntilMs) {
    pendingCloudSync = true;
    return;
  }
  try {
    await Promise.race([
      pushToFirestore(savedStore),
      new Promise<void>((resolve) => setTimeout(resolve, 1800))
    ]);
  } catch {
    // non-fatal, pendingCloudSync retries automatically
  }
}

// Server-side OTP storage for password resets (15 minutes validity, persisted in data/otps.json, NEVER returned in responses)
type OtpRecord = { otp: string; expiresAt: number; userId: string; attempts: number };
const passwordResetOtps = new Map<string, OtpRecord>();

function loadOtpsFromDisk() {
  try {
    if (fs.existsSync(OTP_STORE_FILE)) {
      const parsed = JSON.parse(fs.readFileSync(OTP_STORE_FILE, 'utf-8'));
      const now = Date.now();
      if (parsed && typeof parsed === 'object') {
        Object.entries(parsed).forEach(([email, rec]: [string, any]) => {
          if (rec && rec.otp && rec.expiresAt > now) {
            passwordResetOtps.set(email, {
              otp: String(rec.otp),
              expiresAt: Number(rec.expiresAt),
              userId: String(rec.userId || ''),
              attempts: Number(rec.attempts || 0)
            });
          }
        });
      }
    }
  } catch {
    // ignore OTP disk load errors
  }
}

function saveOtpsToDisk() {
  try {
    if (!fs.existsSync(DATA_DIR)) {
      fs.mkdirSync(DATA_DIR, { recursive: true });
    }
    const now = Date.now();
    const cleanObj: Record<string, OtpRecord> = {};
    passwordResetOtps.forEach((rec, key) => {
      if (rec.expiresAt > now) {
        cleanObj[key] = rec;
      }
    });
    fs.writeFileSync(OTP_STORE_FILE, JSON.stringify(cleanObj, null, 2), 'utf-8');
  } catch {
    // ignore OTP disk write errors
  }
}

loadOtpsFromDisk();

async function sendOtpEmail(toEmail: string, otp: string, userName: string): Promise<void> {
  const smtpUser = (process.env.SMTP_USER || process.env.GMAIL_USER || '').trim();
  const smtpPass = (process.env.SMTP_PASS || process.env.GMAIL_APP_PASSWORD || '').trim();
  const smtpHost = (process.env.SMTP_HOST || 'smtp.gmail.com').trim();
  const smtpPort = Number(process.env.SMTP_PORT || 587);
  const smtpSecure = process.env.SMTP_SECURE === 'true' || smtpPort === 465;
  const smtpFrom = (process.env.SMTP_FROM || (smtpUser ? `হিসাব খাতা <${smtpUser}>` : '')).trim();
  const resendApiKey = (process.env.RESEND_API_KEY || '').trim();

  const subject = `হিসাব খাতা - পাসওয়ার্ড রিসেট ওটিপি (OTP: ${otp})`;
  const textBody = `প্রিয় ${userName},\n\nআপনার হিসাব খাতা অ্যাকাউন্টের পাসওয়ার্ড রিসেট করার জন্য ৬ ডিজিটের ওটিপি (OTP) কোড হলো:\n\n${otp}\n\nএই কোডটি আগামী ১৫ মিনিটের জন্য কার্যকর থাকবে। আপনি যদি পাসওয়ার্ড রিসেটের অনুরোধ না করে থাকেন, তবে এই ইমেইলটি উপেক্ষা করুন।`;
  const htmlBody = `
    <div style="font-family: Arial, sans-serif; max-width: 520px; margin: 0 auto; padding: 24px; border: 1px solid #e2e8f0; border-radius: 16px; background: #ffffff;">
      <div style="background: linear-gradient(135deg, #059669, #0f766e); color: #ffffff; padding: 18px 20px; border-radius: 12px; margin-bottom: 20px;">
        <h2 style="margin: 0; font-size: 20px;">হিসাব খাতা</h2>
        <p style="margin: 4px 0 0; font-size: 13px; opacity: 0.9;">পাসওয়ার্ড রিসেট ভেরিফিকেশন কোড</p>
      </div>
      <p style="color: #1e293b; font-size: 14px; line-height: 1.6;">প্রিয় <strong>${userName}</strong>,</p>
      <p style="color: #334155; font-size: 14px; line-height: 1.6;">আপনার অ্যাকাউন্টের পাসওয়ার্ড রিসেট করার জন্য নিচের ৬-ডিজিটের ওটিপি (OTP) কোডটি ব্যবহার করুন:</p>
      <div style="margin: 22px 0; padding: 16px; background: #f0fdf4; border: 2px dashed #10b981; border-radius: 12px; text-align: center;">
        <span style="font-size: 32px; font-weight: 800; letter-spacing: 8px; color: #065f46; font-family: monospace;">${otp}</span>
      </div>
      <p style="color: #64748b; font-size: 12px; line-height: 1.5;">এই কোডটি আগামী <strong>১৫ মিনিটের</strong> মধ্যে মেয়াদোত্তীর্ণ হবে। নিরাপত্তার স্বার্থে কোডটি কারো সাথে শেয়ার করবেন না।</p>
    </div>
  `;

  if (smtpUser && smtpPass) {
    const transporter = nodemailer.createTransport({
      host: smtpHost,
      port: smtpPort,
      secure: smtpSecure,
      auth: {
        user: smtpUser,
        pass: smtpPass
      }
    });

    await transporter.sendMail({
      from: smtpFrom || smtpUser,
      to: toEmail,
      subject,
      text: textBody,
      html: htmlBody
    });
    return;
  }

  if (resendApiKey) {
    const response = await fetch('https://api.resend.com/emails', {
      method: 'POST',
      headers: {
        Authorization: `Bearer ${resendApiKey}`,
        'Content-Type': 'application/json'
      },
      body: JSON.stringify({
        from: smtpFrom || 'Hishab Khata <onboarding@resend.dev>',
        to: [toEmail],
        subject,
        text: textBody,
        html: htmlBody
      })
    });

    if (!response.ok) {
      const errText = await response.text();
      throw new Error(`Resend API error: ${errText}`);
    }
    return;
  }

  const err: any = new Error('ইমেইল সার্ভার (SMTP_USER / SMTP_PASS বা RESEND_API_KEY) কনফিগার করা নেই।');
  err.code = 'EMAIL_NOT_CONFIGURED';
  throw err;
}

let inMemoryStore: any = null;

function createDefaultAccounts(ownerId: string) {
  return [
    {
      id: `cash_${ownerId}`,
      ownerId,
      name: 'ক্যাশবাক্স',
      type: 'cash',
      accountNumber: 'দোকান ক্যাশ ড্রয়ার',
      currentBalance: 0,
      initialBalance: 0,
      color: '#059669',
      isDefault: true,
      notes: 'দৈনিক নগদ লেনদেন ও ক্যাশবাক্স',
      updatedAt: new Date().toISOString()
    },
    {
      id: `bkash_${ownerId}`,
      ownerId,
      name: 'বিকাশ (bKash)',
      type: 'bkash',
      accountNumber: '',
      currentBalance: 0,
      initialBalance: 0,
      color: '#E2136E',
      notes: 'বিকাশ মোবাইল ব্যাংকিং',
      updatedAt: new Date().toISOString()
    },
    {
      id: `nagad_${ownerId}`,
      ownerId,
      name: 'নগদ (Nagad)',
      type: 'nagad',
      accountNumber: '',
      currentBalance: 0,
      initialBalance: 0,
      color: '#F7931E',
      notes: 'নগদ হিসাব',
      updatedAt: new Date().toISOString()
    },
    {
      id: `rocket_${ownerId}`,
      ownerId,
      name: 'রকেট (Rocket)',
      type: 'rocket',
      accountNumber: '',
      currentBalance: 0,
      initialBalance: 0,
      color: '#8C3494',
      notes: 'রকেট মোবাইল ব্যাংকিং',
      updatedAt: new Date().toISOString()
    },
    {
      id: `bank_${ownerId}`,
      ownerId,
      name: 'ব্যাংক হিসাব',
      type: 'bank',
      accountNumber: '',
      currentBalance: 0,
      initialBalance: 0,
      color: '#1D4ED8',
      notes: 'বাণিজ্যিক ব্যাংক হিসাব',
      updatedAt: new Date().toISOString()
    }
  ];
}

function createDefaultWorkspace(ownerId: string, customLogoUrl: string = '', isInitialSeed: boolean = false) {
  const nowIso = new Date().toISOString();
  return {
    initialInvestment: 0,
    investmentHistory: [],
    accounts: createDefaultAccounts(ownerId),
    transactions: [],
    customLogoUrl,
    deletedTransactionIds: [],
    deletedTransactionTombstones: {},
    restoredTransactionTombstones: {},
    resetAt: isInitialSeed ? '' : nowIso,
    restoredAt: '',
    lastUpdated: isInitialSeed ? '1970-01-01T00:00:00.000Z' : nowIso
  };
}

const DEFAULT_OWNER_ID = 'owner_admin';
const INITIAL_STORE = {
  users: [
    {
      id: DEFAULT_OWNER_ID,
      userCode: 'UID-1000',
      username: 'bashar',
      email: 'mdabulbasarnoyon555@gmail.com',
      name: 'মো: আবুল বাসার নয়ন (প্রধান অ্যাডমিন)',
      role: 'owner',
      roleLevel: 3,
      ownerId: DEFAULT_OWNER_ID,
      password: 'NoyonJannat@12',
      status: 'active',
      permissions: {
        canCashIn: true,
        canCashOut: true,
        canTransfer: true,
        canEditDelete: true,
        canManageInvestment: true,
        canManageAccounts: true,
        canViewReports: true,
        canViewProfitLoss: true
      },
      createdAt: '1970-01-01T00:00:00.000Z'
    }
  ],
  deletedUserIds: [] as string[],
  activityLogs: [] as any[],
  deletedLogIds: [] as string[],
  logsClearedBefore: '',
  workspaces: {
    [DEFAULT_OWNER_ID]: createDefaultWorkspace(DEFAULT_OWNER_ID, '', true)
  }
};

function ensureDataFile() {
  if (!fs.existsSync(DATA_DIR)) {
    fs.mkdirSync(DATA_DIR, { recursive: true });
  }
  if (!fs.existsSync(DATA_FILE)) {
    fs.writeFileSync(DATA_FILE, JSON.stringify(INITIAL_STORE, null, 2), 'utf-8');
  }
}

function normalizeStore(parsed: any) {
  // Ensure workspaces exist
  if (!parsed.workspaces) {
    const legacyOwnerId = DEFAULT_OWNER_ID;
    parsed.workspaces = {
      [legacyOwnerId]: {
        initialInvestment: parsed.initialInvestment || 0,
        investmentHistory: parsed.investmentHistory || [],
        accounts: parsed.accounts || createDefaultAccounts(legacyOwnerId),
        transactions: parsed.transactions || [],
        lastUpdated: parsed.lastUpdated || new Date().toISOString()
      }
    };
  }

  if (!Array.isArray(parsed.deletedUserIds)) {
    parsed.deletedUserIds = [];
  }

  // Ensure users array exists
  if (!Array.isArray(parsed.users) || parsed.users.length === 0) {
    parsed.users = [...INITIAL_STORE.users];
  }

  // Ensure each user has canonical userCode, role, roleLevel, email, phone, and status
  parsed.users.forEach((u: any, idx: number) => {
    if (!u.userCode) {
      u.userCode = `UID-${1000 + idx}`;
    }
    const unameLower = (u.username || '').trim().toLowerCase();
    if (u.id === DEFAULT_OWNER_ID || unameLower === 'bashar') {
      u.roleLevel = 3;
      u.role = 'owner';
      u.ownerId = u.id;
      u.status = 'active';
      if (!u.email) {
        u.email = 'mdabulbasarnoyon555@gmail.com';
      }
      if (!u.name || u.name.includes('মো: বাশার')) {
        u.name = 'মো: আবুল বাসার নয়ন (প্রধান অ্যাডমিন)';
      }
    } else {
      u.role = u.role === 'owner' ? 'owner' : 'moderator';
      u.roleLevel = u.role === 'owner' ? 2 : 1;
      if (u.role === 'owner' && !u.ownerId) {
        u.ownerId = u.id;
      }
      if (!u.email) {
        u.email = `${unameLower || u.id}@gmail.com`;
      }
    }
    if (u.phone !== undefined && u.phone !== null) {
      u.phone = String(u.phone).trim();
    } else {
      u.phone = '';
    }
    if (!u.status) {
      u.status = 'active';
    }
  });

  // Enforce deletedTransactionIds + tombstones and initialize restore buffers on every workspace
  Object.values(parsed.workspaces).forEach((ws: any) => {
    if (!ws || typeof ws !== 'object') return;
    if (!Array.isArray(ws.deletedTransactionIds)) ws.deletedTransactionIds = [];
    if (!ws.deletedTransactionTombstones || typeof ws.deletedTransactionTombstones !== 'object') ws.deletedTransactionTombstones = {};
    if (!ws.restoredTransactionTombstones || typeof ws.restoredTransactionTombstones !== 'object') ws.restoredTransactionTombstones = {};
    if (!Array.isArray(ws.quickRestoreTxns)) ws.quickRestoreTxns = [];
    if (!Array.isArray(ws.quickRestoreResetSnapshots)) ws.quickRestoreResetSnapshots = [];
    if (ws.accounts && Array.isArray(ws.accounts)) {
      ws.accounts.forEach((acc: any) => {
        if (acc.name === 'ক্যাশ ক্যাশবাক্স (হাতে নগদ)' || (acc.type === 'cash' && acc.name.includes('হাতে নগদ'))) {
          acc.name = 'ক্যাশবাক্স';
        }
      });
    }
    applyTombstoneFiltering(ws);
  });

  if (!Array.isArray(parsed.activityLogs)) {
    parsed.activityLogs = [];
  }
  if (!Array.isArray(parsed.deletedLogIds)) {
    parsed.deletedLogIds = [];
  } else {
    parsed.deletedLogIds = parsed.deletedLogIds.slice(-2000);
  }
  if (typeof parsed.logsClearedBefore !== 'string') {
    parsed.logsClearedBefore = '';
  }
  const delLogSet = new Set(parsed.deletedLogIds);
  const clearedMs = parsed.logsClearedBefore ? new Date(parsed.logsClearedBefore).getTime() : 0;
  parsed.activityLogs = parsed.activityLogs
    .filter((l: any) => {
      if (!l || !l.id || delLogSet.has(l.id)) return false;
      if (clearedMs > 0 && new Date(l.timestamp || 0).getTime() <= clearedMs) return false;
      return true;
    })
    .sort((a: any, b: any) => String(b.timestamp || '').localeCompare(String(a.timestamp || '')))
    .slice(0, 600);

  return parsed;
}

function getStoreFast(): {
  users: any[];
  deletedUserIds?: string[];
  activityLogs?: any[];
  deletedLogIds?: string[];
  logsClearedBefore?: string;
  workspaces: Record<string, any>;
} {
  if (inMemoryStore) {
    return inMemoryStore;
  }
  ensureDataFile();
  try {
    const raw = fs.readFileSync(DATA_FILE, 'utf-8');
    const parsed = normalizeStore(JSON.parse(raw));
    inMemoryStore = parsed;
    return parsed;
  } catch (err) {
    console.error('Error reading store file:', err);
    return INITIAL_STORE;
  }
}

function readStore(): {
  users: any[];
  deletedUserIds?: string[];
  activityLogs?: any[];
  deletedLogIds?: string[];
  logsClearedBefore?: string;
  workspaces: Record<string, any>;
} {
  const base = getStoreFast();
  return typeof structuredClone === 'function' ? structuredClone(base) : JSON.parse(JSON.stringify(base));
}

function writeStore(store: any, syncToCloud: boolean = true) {
  ensureDataFile();
  const normalized = normalizeStore(store);
  inMemoryStore = normalized;
  
  const content = JSON.stringify(normalized);
  const tempFile = `${DATA_FILE}.tmp.${Date.now()}`;
  
  try {
    fs.writeFileSync(tempFile, content, 'utf-8');
    fs.renameSync(tempFile, DATA_FILE);
  } catch (err) {
    fs.writeFileSync(DATA_FILE, content, 'utf-8');
  }

  // Push to Cloud Firestore asynchronously
  if (syncToCloud) {
    try {
      pushToFirestore(normalized).catch(err => {
        console.error('[Cloud Firestore] Background sync failed:', err);
      });
    } catch {
      // ignore non-blocking
    }
  }

  return normalized;
}

function computeUsersSignature(store: any): string {
  const users = Array.isArray(store?.users) ? store.users : [];
  let maxTime = '';
  let pendingSum = 0;
  for (const u of users) {
    if (!u) continue;
    const t = String(u.updatedAt || u.createdAt || '');
    if (t > maxTime) maxTime = t;
    if (u.status === 'pending') pendingSum += 1;
    if (u.pendingPhoneChange) pendingSum += 100;
    if (u.pendingEmailChange) pendingSum += 10000;
  }
  return `${users.length}:${pendingSum}:${maxTime}:${(store?.deletedUserIds || []).length}`;
}

// Helper to resolve workspace for a user
function resolveUserAndWorkspace(store: any, userId?: string) {
  if (!userId) return null;
  const user = store.users.find((u: any) => u.id === userId);
  if (!user) return null;

  const ownerId = user.role === 'owner' ? user.id : user.ownerId;
  if (!store.workspaces[ownerId]) {
    store.workspaces[ownerId] = createDefaultWorkspace(ownerId);
    writeStore(store);
  }

  return {
    user,
    ownerId,
    workspace: store.workspaces[ownerId]
  };
}

function normalizeDateYMD(dateStr?: string): string {
  if (!dateStr) return '';
  const clean = String(dateStr).trim().split('T')[0].split(' ')[0].replace(/\//g, '-');
  const parts = clean.split('-');
  if (parts.length === 3) {
    const [y, m, d] = parts;
    if (y.length === 4) {
      return `${y}-${m.padStart(2, '0')}-${d.padStart(2, '0')}`;
    }
  }
  return clean;
}

function getDhakaTodayYMD(): string {
  try {
    return new Intl.DateTimeFormat('en-CA', { timeZone: 'Asia/Dhaka' }).format(new Date());
  } catch {
    return new Date().toISOString().split('T')[0];
  }
}

function sanitizeCalcItemsList(rawList: any, prefix: string, maxItems: number) {
  if (!Array.isArray(rawList)) return [];
  return rawList.slice(0, maxItems).map((item: any, idx: number) => ({
    id: String(item?.id || `${prefix}_${Date.now()}_${idx}`).slice(0, 80),
    name: String(item?.name || '').slice(0, 120),
    amountInput: String(item?.amountInput ?? '').slice(0, 120),
    note: String(item?.note || '').slice(0, 200)
  }));
}

function normalizeMonthYM(monthStr: any): string {
  if (!monthStr) return '';
  const clean = String(monthStr).trim().split('T')[0].split(' ')[0].replace(/\//g, '-');
  const m = clean.match(/^(\d{4})-(\d{1,2})/);
  if (!m) return '';
  const year = m[1];
  const monthNum = parseInt(m[2], 10);
  if (monthNum < 1 || monthNum > 12) return '';
  return `${year}-${String(monthNum).padStart(2, '0')}`;
}

function sanitizeNotepadRowsList(rawList: any, fallbackMonth: string, maxItems: number = 600) {
  if (!Array.isArray(rawList)) return [];
  const defaultDate = `${fallbackMonth}-01`;
  return rawList.slice(0, maxItems).map((item: any, idx: number) => {
    const rawDate = normalizeDateYMD(item?.date);
    const validDate = rawDate && /^\d{4}-\d{2}-\d{2}$/.test(rawDate) ? rawDate : defaultDate;
    return {
      id: String(item?.id || `np_row_${Date.now()}_${idx}`).slice(0, 80),
      date: validDate,
      description: String(item?.description || '').slice(0, 200),
      amountInput: String(item?.amountInput ?? '').slice(0, 120),
      remark: String(item?.remark || '').slice(0, 250),
      updatedAt: typeof item?.updatedAt === 'string' ? item.updatedAt.slice(0, 40) : ''
    };
  });
}

function hasNotepadSheetContent(rows: any): boolean {
  if (!Array.isArray(rows)) return false;
  return rows.some(
    (r: any) =>
      r &&
      (String(r.description || '').trim() !== '' ||
        String(r.amountInput || '').trim() !== '' ||
        String(r.remark || '').trim() !== '')
  );
}

function extractNotepadMonthsAndTombstones(calc: any): {
  monthlyNotepads: Record<string, any>;
  deletedNotepadMonths: Record<string, string>;
} {
  const monthlyNotepads: Record<string, any> = {};
  const deletedNotepadMonths: Record<string, string> = {};
  if (!calc || typeof calc !== 'object') return { monthlyNotepads, deletedNotepadMonths };

  if (calc.deletedNotepadMonths && typeof calc.deletedNotepadMonths === 'object') {
    for (const [k, v] of Object.entries(calc.deletedNotepadMonths)) {
      const ym = normalizeMonthYM(k);
      if (ym && typeof v === 'string' && v) {
        deletedNotepadMonths[ym] = v;
      }
    }
  }

  if (calc.monthlyNotepads && typeof calc.monthlyNotepads === 'object') {
    for (const [k, v] of Object.entries(calc.monthlyNotepads)) {
      const ym = normalizeMonthYM((v as any)?.month || k);
      if (!ym || !v || typeof v !== 'object') continue;
      const sheetTime = new Date((v as any).updatedAt || 0).getTime();
      const delTime = deletedNotepadMonths[ym] ? new Date(deletedNotepadMonths[ym]).getTime() : 0;
      if (delTime > sheetTime) continue;
      const rows = sanitizeNotepadRowsList((v as any).rows, ym, 600);
      if (!hasNotepadSheetContent(rows)) continue;
      monthlyNotepads[ym] = {
        month: ym,
        rows,
        updatedAt: (v as any).updatedAt || calc.updatedAt || '',
        updatedByName: (v as any).updatedByName || calc.updatedByName || ''
      };
    }
  }

  return { monthlyNotepads, deletedNotepadMonths };
}

function capNotepadMonths(months: Record<string, any>, maxMonths: number = 36): Record<string, any> {
  const keys = Object.keys(months).sort().reverse().slice(0, maxMonths);
  const capped: Record<string, any> = {};
  for (const k of keys) {
    capped[k] = months[k];
  }
  return capped;
}

function hasCalcSheetContent(sheet: any): boolean {
  if (!sheet || typeof sheet !== 'object') return false;
  if (typeof sheet.notes === 'string' && sheet.notes.trim() !== '') return true;
  const checkRows = (rows: any) =>
    Array.isArray(rows) &&
    rows.some(
      (r: any) =>
        r &&
        (String(r.name || '').trim() !== '' ||
          String(r.amountInput || '').trim() !== '' ||
          String(r.note || '').trim() !== '')
    );
  return checkRows(sheet.accounts) || checkRows(sheet.expenses);
}

function extractCalcDaysAndTombstones(calc: any): {
  days: Record<string, any>;
  deletedDays: Record<string, string>;
} {
  const days: Record<string, any> = {};
  const deletedDays: Record<string, string> = {};
  if (!calc || typeof calc !== 'object') return { days, deletedDays };

  if (calc.deletedDays && typeof calc.deletedDays === 'object') {
    for (const [k, v] of Object.entries(calc.deletedDays)) {
      const ymd = normalizeDateYMD(k);
      if (ymd && typeof v === 'string' && v) {
        deletedDays[ymd] = v;
      }
    }
  }

  if (calc.days && typeof calc.days === 'object') {
    for (const [k, v] of Object.entries(calc.days)) {
      const ymd = normalizeDateYMD((v as any)?.date || k);
      if (!ymd || !v || typeof v !== 'object') continue;
      const dayTime = new Date((v as any).updatedAt || 0).getTime();
      const delTime = deletedDays[ymd] ? new Date(deletedDays[ymd]).getTime() : 0;
      if (delTime > dayTime) continue;
      days[ymd] = {
        date: ymd,
        title: typeof (v as any).title === 'string' ? (v as any).title.trim().slice(0, 120) : 'ব্যাংক ও খরচ হিসাব শিট',
        notes: typeof (v as any).notes === 'string' ? (v as any).notes.slice(0, 1000) : '',
        accounts: sanitizeCalcItemsList((v as any).accounts, 'acc_row', 100),
        expenses: sanitizeCalcItemsList((v as any).expenses, 'exp_row', 200),
        updatedAt: (v as any).updatedAt || calc.updatedAt || '',
        updatedByName: (v as any).updatedByName || calc.updatedByName || ''
      };
    }
  }

  // Backward-compatible migration of legacy single-day snapshot
  const legacyYmd = normalizeDateYMD(calc.date);
  if (legacyYmd && !days[legacyYmd] && hasCalcSheetContent(calc)) {
    const legacyTime = new Date(calc.updatedAt || 0).getTime();
    const delTime = deletedDays[legacyYmd] ? new Date(deletedDays[legacyYmd]).getTime() : 0;
    if (legacyTime >= delTime) {
      days[legacyYmd] = {
        date: legacyYmd,
        title: typeof calc.title === 'string' ? calc.title.trim().slice(0, 120) : 'ব্যাংক ও খরচ হিসাব শিট',
        notes: typeof calc.notes === 'string' ? calc.notes.slice(0, 1000) : '',
        accounts: sanitizeCalcItemsList(calc.accounts, 'acc_row', 100),
        expenses: sanitizeCalcItemsList(calc.expenses, 'exp_row', 200),
        updatedAt: calc.updatedAt || '',
        updatedByName: calc.updatedByName || ''
      };
    }
  }

  return { days, deletedDays };
}

function capCalcDays(days: Record<string, any>, maxDays: number = 400): Record<string, any> {
  const keys = Object.keys(days).sort().reverse().slice(0, maxDays);
  const capped: Record<string, any> = {};
  for (const k of keys) {
    capped[k] = days[k];
  }
  return capped;
}

function mergeAdminCalculatorData(localCalc: any, cloudCalc: any) {
  if (!localCalc && !cloudCalc) return undefined;
  const localEx = extractCalcDaysAndTombstones(localCalc);
  const cloudEx = extractCalcDaysAndTombstones(cloudCalc);

  const mergedDeletedDays: Record<string, string> = { ...localEx.deletedDays };
  for (const [ymd, ts] of Object.entries(cloudEx.deletedDays)) {
    const prevTs = mergedDeletedDays[ymd] ? new Date(mergedDeletedDays[ymd]).getTime() : 0;
    if (new Date(ts).getTime() >= prevTs) {
      mergedDeletedDays[ymd] = ts;
    }
  }

  const allDates = new Set([...Object.keys(localEx.days), ...Object.keys(cloudEx.days)]);
  const mergedDays: Record<string, any> = {};
  for (const ymd of allDates) {
    const lDay = localEx.days[ymd];
    const cDay = cloudEx.days[ymd];
    let picked = lDay;
    if (lDay && cDay) {
      picked = new Date(cDay.updatedAt || 0).getTime() > new Date(lDay.updatedAt || 0).getTime() ? cDay : lDay;
    } else if (!lDay) {
      picked = cDay;
    }
    if (!picked) continue;
    const pickedTime = new Date(picked.updatedAt || 0).getTime();
    const delTime = mergedDeletedDays[ymd] ? new Date(mergedDeletedDays[ymd]).getTime() : 0;
    if (delTime > pickedTime) continue;
    mergedDays[ymd] = picked;
  }

  const localNp = extractNotepadMonthsAndTombstones(localCalc);
  const cloudNp = extractNotepadMonthsAndTombstones(cloudCalc);

  const mergedDeletedNotepadMonths: Record<string, string> = { ...localNp.deletedNotepadMonths };
  for (const [ym, ts] of Object.entries(cloudNp.deletedNotepadMonths)) {
    const prevTs = mergedDeletedNotepadMonths[ym] ? new Date(mergedDeletedNotepadMonths[ym]).getTime() : 0;
    if (new Date(ts).getTime() >= prevTs) {
      mergedDeletedNotepadMonths[ym] = ts;
    }
  }

  const allMonths = new Set([
    ...Object.keys(localNp.monthlyNotepads),
    ...Object.keys(cloudNp.monthlyNotepads)
  ]);
  const mergedMonthlyNotepads: Record<string, any> = {};
  for (const ym of allMonths) {
    const lSheet = localNp.monthlyNotepads[ym];
    const cSheet = cloudNp.monthlyNotepads[ym];
    let picked = lSheet;
    if (lSheet && cSheet) {
      picked =
        new Date(cSheet.updatedAt || 0).getTime() > new Date(lSheet.updatedAt || 0).getTime()
          ? cSheet
          : lSheet;
    } else if (!lSheet) {
      picked = cSheet;
    }
    if (!picked) continue;
    const pickedTime = new Date(picked.updatedAt || 0).getTime();
    const delTime = mergedDeletedNotepadMonths[ym]
      ? new Date(mergedDeletedNotepadMonths[ym]).getTime()
      : 0;
    if (delTime > pickedTime) continue;
    mergedMonthlyNotepads[ym] = picked;
  }

  const localTime = new Date(localCalc?.updatedAt || 0).getTime();
  const cloudTime = new Date(cloudCalc?.updatedAt || 0).getTime();
  const activeSource = cloudTime > localTime && cloudCalc ? cloudCalc : (localCalc || cloudCalc);

  return {
    title: typeof activeSource?.title === 'string' && activeSource.title.trim() ? activeSource.title.trim().slice(0, 120) : 'ব্যাংক ও খরচ হিসাব শিট',
    date: normalizeDateYMD(activeSource?.date) || getDhakaTodayYMD(),
    notes: typeof activeSource?.notes === 'string' ? activeSource.notes.slice(0, 1000) : '',
    accounts: sanitizeCalcItemsList(activeSource?.accounts, 'acc_row', 100),
    expenses: sanitizeCalcItemsList(activeSource?.expenses, 'exp_row', 200),
    days: capCalcDays(mergedDays, 400),
    deletedDays: mergedDeletedDays,
    monthlyNotepads: capNotepadMonths(mergedMonthlyNotepads, 36),
    deletedNotepadMonths: mergedDeletedNotepadMonths,
    updatedAt: activeSource?.updatedAt || new Date().toISOString(),
    updatedByName: activeSource?.updatedByName || ''
  };
}

function getDhakaNowHHmm(): string {
  try {
    return new Intl.DateTimeFormat('en-GB', {
      timeZone: 'Asia/Dhaka',
      hour: '2-digit',
      minute: '2-digit',
      hour12: false
    }).format(new Date());
  } catch {
    return new Date().toISOString().substring(11, 16);
  }
}

function bnToAsciiDigits(input: string): string {
  const map: Record<string, string> = {
    '০': '0', '১': '1', '২': '2', '৩': '3', '৪': '4',
    '৫': '5', '৬': '6', '৭': '7', '৮': '8', '৯': '9'
  };
  return input.replace(/[০-৯]/g, (ch) => map[ch] || ch);
}

function normalizePhone(phone?: string): string {
  if (!phone) return '';
  const ascii = bnToAsciiDigits(String(phone)).replace(/[^\d]/g, '');
  if (ascii.startsWith('00880') && ascii.length === 15) {
    return '0' + ascii.slice(5);
  }
  if (ascii.startsWith('880') && ascii.length === 13) {
    return '0' + ascii.slice(3);
  }
  return ascii;
}

function validateAndNormalizeBdPhone(rawInput?: string): {
  valid: boolean;
  normalized: string;
  e164: string;
  error?: string;
} {
  const raw = bnToAsciiDigits(String(rawInput || '')).trim();
  if (!raw) {
    return {
      valid: false,
      normalized: '',
      e164: '',
      error: 'বাংলাদেশি ১১ ডিজিটের মোবাইল নাম্বার প্রদান করুন (যেমন: 017XXXXXXXX)।'
    };
  }
  let cleaned = raw.replace(/[\s\-().]/g, '');
  if (/[^0-9+]/.test(cleaned) || cleaned.indexOf('+') > 0 || (cleaned.match(/\+/g)?.length || 0) > 1) {
    return {
      valid: false,
      normalized: '',
      e164: '',
      error: 'ফোন নাম্বারে শুধুমাত্র সংখ্যা (০-৯ / 0-9) এবং শুরুতে +880 ব্যবহার করা যাবে।'
    };
  }
  if (cleaned.startsWith('+880')) {
    cleaned = '0' + cleaned.slice(4);
  } else if (cleaned.startsWith('00880')) {
    cleaned = '0' + cleaned.slice(5);
  } else if (cleaned.startsWith('880')) {
    cleaned = '0' + cleaned.slice(3);
  } else if (cleaned.startsWith('+')) {
    return {
      valid: false,
      normalized: '',
      e164: '',
      error: 'শুধুমাত্র বাংলাদেশি (+880) মোবাইল নাম্বার গ্রহণযোগ্য (যেমন: 017XXXXXXXX বা +88017XXXXXXXX)।'
    };
  }
  if (!/^01[3-9]\d{8}$/.test(cleaned)) {
    return {
      valid: false,
      normalized: '',
      e164: '',
      error: 'সঠিক ১১ ডিজিটের বাংলাদেশি মোবাইল নাম্বার দিন (০১৩, ০১৪, ০১৫, ০১৬, ০১৭, ০১৮ বা ০১৯ দিয়ে শুরু), যাতে OTP পাঠানো যায়।'
    };
  }
  if (/^01[3-9](\d)\1{7}$/.test(cleaned)) {
    return {
      valid: false,
      normalized: '',
      e164: '',
      error: 'ভুয়া বা একই ডিজিটের নাম্বার গ্রহণযোগ্য নয়। আপনার সচল বাংলাদেশি নাম্বার দিন।'
    };
  }
  return {
    valid: true,
    normalized: cleaned,
    e164: `+88${cleaned}`
  };
}

function getDhakaDayWindowCutoffMs(days: number): number {
  const nowMs = Date.now();
  const rollingCutoff = nowMs - days * 24 * 60 * 60 * 1000;
  try {
    const todayDhaka = getDhakaTodayYMD(); // YYYY-MM-DD in Asia/Dhaka
    const [y, m, d] = todayDhaka.split('-').map(Number);
    // Start of today in Asia/Dhaka (UTC+6) in epoch ms
    const todayStartDhakaMs = Date.UTC(y, m - 1, d, 0, 0, 0) - 6 * 60 * 60 * 1000;
    const calCutoff = todayStartDhakaMs - Math.max(0, days - 1) * 24 * 60 * 60 * 1000;
    return Math.min(rollingCutoff, calCutoff);
  } catch {
    return rollingCutoff;
  }
}

function getNormalizedUserRole(u: any): { role: 'owner' | 'moderator'; roleLevel: 3 | 2 | 1 } {
  const unameLower = (u?.username || '').trim().toLowerCase();
  if (u?.id === DEFAULT_OWNER_ID || unameLower === 'bashar') {
    return { role: 'owner', roleLevel: 3 };
  }
  if (u?.role === 'owner') {
    return { role: 'owner', roleLevel: 2 };
  }
  return { role: 'moderator', roleLevel: 1 };
}

function resolveEffectiveRole(user: any, req?: express.Request, store?: any) {
  const actual = getNormalizedUserRole(user);
  const previewHeader = String(req?.headers?.['x-preview-role'] || '').trim().toLowerCase();
  const superAdminId = String(req?.headers?.['x-super-admin-id'] || '').trim();
  const isActualSuperAdmin = actual.roleLevel === 3;

  const verifiedSuperAdmin = superAdminId && Array.isArray(store?.users)
    ? store.users.find((u: any) => u && u.id === superAdminId && getNormalizedUserRole(u).roleLevel === 3)
    : (superAdminId && isActualSuperAdmin && superAdminId === user?.id ? user : null);

  if (isActualSuperAdmin && (previewHeader === 'admin' || previewHeader === 'moderator')) {
    return {
      actualRoleLevel: 3 as const,
      effectiveRole: previewHeader === 'admin' ? ('owner' as const) : ('moderator' as const),
      effectiveRoleLevel: previewHeader === 'admin' ? (2 as const) : (1 as const),
      previewMode: previewHeader,
      impersonatedBy: user.id as string,
      auditorUser: user,
      isAuditOrPreview: true
    };
  }

  if (verifiedSuperAdmin && (verifiedSuperAdmin.id !== user?.id || previewHeader === 'account_switch')) {
    return {
      actualRoleLevel: actual.roleLevel,
      effectiveRole: actual.role,
      effectiveRoleLevel: actual.roleLevel,
      previewMode: 'account_switch',
      impersonatedBy: verifiedSuperAdmin.id as string,
      auditorUser: verifiedSuperAdmin,
      isAuditOrPreview: true
    };
  }

  return {
    actualRoleLevel: actual.roleLevel,
    effectiveRole: actual.role,
    effectiveRoleLevel: actual.roleLevel,
    previewMode: '',
    impersonatedBy: '',
    auditorUser: null as any,
    isAuditOrPreview: false
  };
}

function getRoleLabelBn(u: any, previewMode?: string): string {
  const { roleLevel } = getNormalizedUserRole(u);
  if (previewMode === 'admin') return 'সুপার এডমিন (এডমিন প্রিভিউ)';
  if (previewMode === 'moderator') return 'সুপার এডমিন (মডারেটর প্রিভিউ)';
  if (previewMode === 'account_switch') return 'সুপার এডমিন (অ্যাকাউন্ট অডিট)';
  if (roleLevel === 3) return 'সুপার এডমিন';
  if (roleLevel === 2) return 'এডমিন';
  return 'মডারেটর';
}

function recordActivityLog(
  store: any,
  params: {
    ownerId?: string;
    category: 'transaction' | 'user' | 'profile' | 'account' | 'investment' | 'sms' | 'auth' | 'system';
    action: string;
    summary: string;
    actor?: any;
    actorName?: string;
    actorUsername?: string;
    actorRoleLabel?: string;
    targetName?: string;
    changes?: Array<{ field: string; from?: string; to?: string }>;
    previewMode?: string;
    superAdminOnly?: boolean;
    impersonatedBy?: string;
    roleCtx?: ReturnType<typeof resolveEffectiveRole>;
  }
) {
  if (!Array.isArray(store.activityLogs)) store.activityLogs = [];
  const nowIso = new Date().toISOString();
  const roleCtx = params.roleCtx;
  const effectivePreviewMode = params.previewMode || roleCtx?.previewMode || '';
  const effectiveImpersonatedBy = params.impersonatedBy || roleCtx?.impersonatedBy || '';
  const isSuperAdminAudit = Boolean(
    params.superAdminOnly ||
    roleCtx?.isAuditOrPreview ||
    effectivePreviewMode ||
    effectiveImpersonatedBy
  );

  const actorObj = (isSuperAdminAudit && roleCtx?.auditorUser) ? roleCtx.auditorUser : params.actor;
  const auditedTargetUser = (isSuperAdminAudit && roleCtx?.auditorUser && params.actor && params.actor.id !== roleCtx.auditorUser.id)
    ? params.actor
    : null;
  const resolvedActorOwner = params.actor
    ? (params.actor.role === 'owner' ? params.actor.id : params.actor.ownerId)
    : (actorObj ? (actorObj.role === 'owner' ? actorObj.id : actorObj.ownerId) : '');

  let computedRoleLabel = params.actorRoleLabel;
  if (!computedRoleLabel) {
    if (auditedTargetUser) {
      computedRoleLabel = `সুপার এডমিন (অডিট: ${auditedTargetUser.name})`;
    } else if (actorObj) {
      computedRoleLabel = getRoleLabelBn(actorObj, effectivePreviewMode);
    } else {
      computedRoleLabel = 'সিস্টেম';
    }
  }

  const entry: any = {
    id: `log_${Date.now()}_${Math.random().toString(36).substring(2, 7)}`,
    ownerId: params.ownerId || resolvedActorOwner || '',
    category: params.category,
    action: params.action,
    summary: params.summary,
    timestamp: nowIso,
    actorId: actorObj?.id || 'system',
    actorName: params.actorName || actorObj?.name || 'সিস্টেম',
    actorUsername: params.actorUsername !== undefined ? params.actorUsername : (actorObj?.username || ''),
    actorRoleLabel: computedRoleLabel,
    targetName: params.targetName || '',
    changes: Array.isArray(params.changes) && params.changes.length > 0 ? params.changes : undefined
  };
  if (isSuperAdminAudit) {
    entry.superAdminOnly = true;
    if (effectiveImpersonatedBy) {
      entry.impersonatedBy = effectiveImpersonatedBy;
    }
  }
  store.activityLogs = [entry, ...store.activityLogs].slice(0, 600);
  return entry;
}

const TXN_TYPE_LABELS: Record<string, string> = {
  cash_in: 'টাকা জমা',
  cash_out: 'টাকা খরচ',
  transfer: 'ফান্ড স্থানান্তর',
  investment: 'মূলধন যোগ'
};

interface ParsedBankingSms {
  action: 'record' | 'ignore';
  type?: 'cash_in' | 'cash_out';
  provider: 'bkash' | 'nagad' | 'rocket' | 'bank';
  providerLabel: string;
  bankKeyword?: string;
  amount?: number;
  trxId?: string;
  partyPhone?: string;
  reason?: string;
}

function parseBangladeshiBankingSms(rawMessage: string, senderHint: string = '', recordCashOut: boolean = false): ParsedBankingSms {
  const cleanRaw = String(rawMessage || '').trim();
  const normalized = bnToAsciiDigits(cleanRaw);
  const combinedLower = `${senderHint} ${normalized}`.toLowerCase();

  // 1. Detect Provider
  let provider: 'bkash' | 'nagad' | 'rocket' | 'bank' = 'bank';
  let providerLabel = 'ব্যাংক';
  let bankKeyword = '';

  if (/\bbkash\b|বিকাশ/.test(combinedLower)) {
    provider = 'bkash';
    providerLabel = 'বিকাশ (bKash)';
  } else if (/\bnagad\b|নগদ/.test(combinedLower)) {
    provider = 'nagad';
    providerLabel = 'নগদ (Nagad)';
  } else if (/\brocket\b|16216|রকেট/.test(combinedLower)) {
    provider = 'rocket';
    providerLabel = 'রকেট (Rocket)';
  } else {
    const bankChecks: Array<{ regex: RegExp; keyword: string; label: string }> = [
      { regex: /sonali|সোনালী/, keyword: 'সোনালী', label: 'সোনালী ব্যাংক' },
      { regex: /dbbl|dutch[\s-]*bangla|ডাচ্|ডাচ/, keyword: 'ডাচ্ বাংলা', label: 'ডাচ্ বাংলা ব্যাংক' },
      { regex: /eastern|\bebl\b|ইস্টার্ন/, keyword: 'ইস্টার্ন', label: 'ইস্টার্ন ব্যাংক' },
      { regex: /pubali|পূবালী/, keyword: 'পূবালী', label: 'পূবালী ব্যাংক' },
      { regex: /islami|\bibbl\b|cellfin|ইসলামী/, keyword: 'ইসলামী', label: 'ইসলামী ব্যাংক' },
      { regex: /brac|বিকাশ না|ব্র্যাক/, keyword: 'ব্র্যাক', label: 'ব্র্যাক ব্যাংক' },
      { regex: /city[\s-]*bank|the city|সিটি ব্যাংক/, keyword: 'সিটি', label: 'সিটি ব্যাংক' },
      { regex: /ucb|united commercial/, keyword: 'ইউসিবি', label: 'ইউসিবি ব্যাংক' },
      { regex: /prime bank|প্রাইম/, keyword: 'প্রাইম', label: 'প্রাইম ব্যাংক' },
      { regex: /bank asia|ব্যাংক এশিয়া/, keyword: 'এশিয়া', label: 'ব্যাংক এশিয়া' },
      { regex: /trust bank|ট্রাস্ট/, keyword: 'ট্রাস্ট', label: 'ট্রাস্ট ব্যাংক' },
      { regex: /mtb|mutual trust/, keyword: 'মিউচুয়াল', label: 'মিউচুয়াল ট্রাস্ট ব্যাংক' },
      { regex: /upay|উপায়/, keyword: 'উপায়', label: 'উপায় (Upay)' }
    ];
    for (const bc of bankChecks) {
      if (bc.regex.test(combinedLower)) {
        bankKeyword = bc.keyword;
        providerLabel = bc.label;
        break;
      }
    }
  }

  // 2. Ignore OTP / verification / promo SMS immediately
  if (/\b(otp|one[\s-]*time[\s-]*password|verification code|pin code|do not share|secret code)\b|ওটিপি|পিন কোড/.test(combinedLower)) {
    return {
      action: 'ignore',
      provider,
      providerLabel,
      bankKeyword,
      reason: 'OTP / পিন বা ভেরিফিকেশন SMS উপেক্ষা করা হয়েছে।'
    };
  }

  // 3. Detect Direction (Credit/Cash-In vs Debit/Cash-Out)
  const isCredit =
    /\b(received|cash[\s-]*in|credited|credit|deposited|deposit|add money|money received|payment received)\b|\bcr\b\.?|জমা(?:\s*হয়েছে)?|পেয়েছেন|পেয়েছি|টাকা\s*জমা|রিসিভ|প্রাপ্ত/.test(combinedLower);
  const isDebit =
    /\b(cash[\s-]*out|send money|sent|debited|debit|withdrawn|withdraw|transferred|purchase|paid to|mobile recharge)\b|\bdr\b\.?|খরচ|ক্যাশ আউট|পাঠানো হয়েছে|উত্তোলন/.test(combinedLower);

  let txnType: 'cash_in' | 'cash_out' | null = null;
  if (isCredit && !/\bcash[\s-]*out\b|\bdebited\b|\bwithdrawn\b/.test(combinedLower)) {
    txnType = 'cash_in';
  } else if (isDebit) {
    txnType = 'cash_out';
  }

  if (!txnType) {
    return {
      action: 'ignore',
      provider,
      providerLabel,
      bankKeyword,
      reason: 'এটি টাকা জমা বা খরচের নিশ্চিত ব্যাংকিং SMS হিসেবে শনাক্ত হয়নি।'
    };
  }

  if (txnType === 'cash_out' && !recordCashOut) {
    return {
      action: 'ignore',
      type: 'cash_out',
      provider,
      providerLabel,
      bankKeyword,
      reason: 'খরচ/Cash-Out SMS উপেক্ষা করা হয়েছে (শুধুমাত্র জমা অটো এন্ট্রি চালু আছে)।'
    };
  }

  // 4. Strip Balance / Fee / Charge segments so we NEVER extract balance instead of transaction amount
  const strippedForAmount = normalized
    .replace(/(?:avail(?:able)?\s*)?(?:new\s+|current\s+)?(?:your\s+a\/c\s+)?(?:balance|bal|fee|charge|vat|comm(?:ission)?)\s*[:\-]?\s*(?:tk\.?|bdt|৳|টাকা)?\s*[0-9,]+(?:\.[0-9]{1,2})?/gi, ' ')
    .replace(/\b(?:tk\.?|bdt|৳|টাকা)\s*[0-9,]+(?:\.[0-9]{1,2})?\s*(?:balance|fee)\b/gi, ' ');

  let amount: number | undefined;
  const amountPatterns = [
    /(?:amount|received|credited|cash[\s-]*in|deposited|deposit|cash[\s-]*out|debited|payment)\s*[:\-]?\s*(?:by\s+|of\s+|with\s+)?(?:tk\.?|bdt|৳|টাকা)?\s*([0-9][0-9,]*(?:\.[0-9]{1,2})?)/i,
    /(?:tk\.?|bdt|৳|টাকা)\s*([0-9][0-9,]*(?:\.[0-9]{1,2})?)/i,
    /([0-9][0-9,]*(?:\.[0-9]{1,2})?)\s*(?:tk\.?|bdt|৳|টাকা)/i
  ];

  for (const pat of amountPatterns) {
    const m = strippedForAmount.match(pat);
    if (m && m[1]) {
      const parsedNum = parseFloat(m[1].replace(/,/g, ''));
      if (!isNaN(parsedNum) && parsedNum > 0) {
        amount = parsedNum;
        break;
      }
    }
  }

  if (!amount || amount <= 0) {
    return {
      action: 'ignore',
      provider,
      providerLabel,
      bankKeyword,
      reason: 'SMS থেকে সঠিক টাকার পরিমাণ পাওয়া যায়নি।'
    };
  }

  // 5. Extract TrxID / TxnID / RRN / STAN / Ref
  let trxId = '';
  const trxMatch = normalized.match(/(?:trx\s*id|txn\s*id|txnid|trxid|rrn|stan|trace(?:\s*no)?|ref(?:\s*no)?)\s*[:#\-]?\s*([A-Z0-9][A-Z0-9\-]{4,24})/i);
  if (trxMatch && trxMatch[1]) {
    trxId = trxMatch[1].trim();
  }

  // 6. Extract Sender Phone / Masked Account
  let partyPhone = '';
  const phoneMatch = normalized.match(/(?:from|sender|to)\s*[:#\-]?\s*(01[3-9]\d{8})/i) || normalized.match(/\b(01[3-9]\d{8})\b/);
  if (phoneMatch && phoneMatch[1]) {
    partyPhone = phoneMatch[1].trim();
  } else {
    const accMaskMatch = normalized.match(/(?:a\/c|acc|account)\s*[:#\-]?\s*([0-9*xX\-]{4,18})/i);
    if (accMaskMatch && accMaskMatch[1]) {
      partyPhone = accMaskMatch[1].trim();
    }
  }

  return {
    action: 'record',
    type: txnType,
    provider,
    providerLabel,
    bankKeyword,
    amount,
    trxId,
    partyPhone
  };
}

function findMatchingSmsAccount(accounts: any[], parsed: ParsedBankingSms) {
  if (!Array.isArray(accounts) || accounts.length === 0) return null;
  if (parsed.provider === 'bank' && parsed.bankKeyword) {
    const specificBank = accounts.find((a: any) =>
      a.name && a.name.toLowerCase().includes(parsed.bankKeyword!.toLowerCase())
    );
    if (specificBank) return specificBank;
  }
  const byType = accounts.find((a: any) => a.type === parsed.provider);
  if (byType) return byType;
  if (parsed.provider === 'bank') {
    const anyBank = accounts.find((a: any) => a.type === 'bank' || (a.name || '').includes('ব্যাংক'));
    if (anyBank) return anyBank;
  }
  return accounts.find((a: any) => a.type === 'cash' || a.isDefault) || accounts[0];
}

function sortTransactionsChronologicalDesc(txns: any[]): any[] {
  if (!Array.isArray(txns)) return [];
  return [...txns].sort((a, b) => {
    const dA = normalizeDateYMD(a.date);
    const dB = normalizeDateYMD(b.date);
    const dComp = dB.localeCompare(dA);
    if (dComp !== 0) return dComp;
    const tComp = (b.time || '').trim().localeCompare((a.time || '').trim());
    if (tComp !== 0) return tComp;
    return (b.createdAt || '').localeCompare(a.createdAt || '');
  });
}

function sanitizeUserPublic(u: any, includePassword: boolean = false) {
  const { role, roleLevel } = getNormalizedUserRole(u);
  return {
    id: u.id,
    userCode: u.userCode || `UID-${String(u.id || '').substring(0, 4)}`,
    username: u.username,
    email: u.email || `${(u.username || '').toLowerCase()}@gmail.com`,
    phone: u.phone || '',
    name: u.name,
    role,
    roleLevel,
    ownerId: roleLevel === 2 || roleLevel === 3 ? (u.ownerId || u.id) : u.ownerId,
    status: u.status || 'active',
    password: includePassword ? u.password : undefined,
    permissions: u.permissions,
    avatarUrl: u.avatarUrl,
    pendingEmailChange: u.pendingEmailChange,
    pendingPhoneChange: u.pendingPhoneChange,
    emailChangeNotice: u.emailChangeNotice,
    phoneChangeNotice: u.phoneChangeNotice,
    createdAt: u.createdAt,
    updatedAt: u.updatedAt
  };
}

function getWorkspacePayload(store: any, ownerId: string, currentUserId?: string, req?: express.Request) {
  const ws = store.workspaces[ownerId] || createDefaultWorkspace(ownerId);
  const currentUser =
    (currentUserId ? store.users.find((u: any) => u.id === currentUserId) : null) ||
    store.users.find((u: any) => u.id === ownerId);

  const roleCtx = currentUser
    ? resolveEffectiveRole(currentUser, req, store)
    : { effectiveRole: 'moderator' as const, effectiveRoleLevel: 1 as const, previewMode: '', isAuditOrPreview: false };
  const isMainAdmin = roleCtx.effectiveRoleLevel === 3;
  const isBusinessAdmin = roleCtx.effectiveRoleLevel === 2;

  // Scoped User Visibility:
  // 1. Main Admin (Role 3, bashar) can see ALL users
  // 2. Sub-Admin (Role 2) can ONLY see moderators they appointed (u.ownerId === currentUser.id && u.id !== currentUser.id)
  // 3. Moderator (Role 1) cannot see any other users ([]).
  let relevantUsers: any[] = [];

  if (isMainAdmin) {
    relevantUsers = store.users;
  } else if (isBusinessAdmin && currentUser) {
    relevantUsers = store.users.filter((u: any) => u.ownerId === currentUser.id && u.id !== currentUser.id);
  } else {
    relevantUsers = [];
  }

  const sanitizedUsers = relevantUsers.map((u: any) => sanitizeUserPublic(u, isMainAdmin || isBusinessAdmin));

  const existingIds = new Set((ws.transactions || []).map((t: any) => t.id));
  const countRecoverable = (days: number) => {
    const cutoff = getDhakaDayWindowCutoffMs(days);
    const delCount = (Array.isArray(ws.quickRestoreTxns) ? ws.quickRestoreTxns : []).filter(
      (item: any) => item && new Date(item.deletedAt || 0).getTime() >= cutoff && !existingIds.has(item.id)
    ).length;
    const snapCount = (Array.isArray(ws.quickRestoreResetSnapshots) ? ws.quickRestoreResetSnapshots : []).filter(
      (s: any) => s && new Date(s.savedAt || 0).getTime() >= cutoff
    ).reduce((sum: number, s: any) => {
      const txCount = Array.isArray(s.transactions) ? s.transactions.length : 0;
      return sum + (txCount > 0 ? txCount : ((s.initialInvestment || 0) > 0 ? 1 : 0));
    }, 0);
    return delCount + snapCount;
  };

  return {
    initialInvestment: ws.initialInvestment || 0,
    investmentHistory: ws.investmentHistory || [],
    accounts: ws.accounts || [],
    transactions: sortTransactionsChronologicalDesc(ws.transactions || []),
    users: sanitizedUsers,
    currentUser: currentUser ? sanitizeUserPublic(currentUser, false) : undefined,
    quickRestoreCounts: (isMainAdmin || isBusinessAdmin)
      ? {
          day1: countRecoverable(1),
          day2: countRecoverable(2),
          day3: countRecoverable(3),
          total: countRecoverable(7)
        }
      : { day1: 0, day2: 0, day3: 0, total: 0 },
    customLogoUrl: ws.customLogoUrl || '',
    smsWebhookEnabled: ws.smsWebhookEnabled !== false && Boolean(ws.smsWebhookSecret),
    adminCalculatorData: (isMainAdmin || isBusinessAdmin) ? (ws.adminCalculatorData || undefined) : undefined,
    cloudStatus: {
      connected: firestoreDb !== null,
      status: cloudSyncStatus,
      quotaExceeded: cloudQuotaExceeded,
      pendingCloudSync,
      lastSynced: lastCloudSyncTime
    },
    lastUpdated: ws.lastUpdated || new Date().toISOString()
  };
}

// ----------------- Auth API Endpoints -----------------

// Login Endpoint: Strictly authenticates exact user by username, email, OR phone number + password
app.post('/api/login', async (req, res) => {
  try {
    const store = readStore();
    const rawIdentifier = req.body.identifier ?? req.body.username ?? req.body.email ?? req.body.phone ?? '';
    const rawPassword = req.body.password ?? '';

    const trimmedInput = String(rawIdentifier).trim();
    const trimmedPass = String(rawPassword).trim();

    if (!trimmedInput || !trimmedPass) {
      return res.status(400).json({ error: 'ইউজারনেম, ইমেইল বা ফোন নাম্বার এবং পাসওয়ার্ড প্রদান করুন' });
    }

    const lowerInput = trimmedInput.toLowerCase();
    const phoneInput = normalizePhone(trimmedInput);

    const user = store.users.find((u: any) => {
      const matchesPassword = String(u.password || '').trim() === trimmedPass;
      if (!matchesPassword) return false;
      const matchesUsername = (u.username || '').trim().toLowerCase() === lowerInput;
      const matchesEmail = Boolean(u.email && u.email.trim().toLowerCase() === lowerInput);
      const userPhoneNorm = normalizePhone(u.phone);
      const matchesPhone = Boolean(phoneInput.length >= 6 && userPhoneNorm && userPhoneNorm === phoneInput);
      return matchesUsername || matchesEmail || matchesPhone;
    });

    if (!user) {
      return res.status(401).json({ error: 'ভুল ইউজারনেম/ইমেইল/ফোন নাম্বার অথবা পাসওয়ার্ড' });
    }

    const status = user.status || 'active';
    if (status === 'pending') {
      return res.status(403).json({ 
        error: 'আপনার অ্যাকাউন্টটি এখনো প্রধান অ্যাডমিন কর্তৃক সক্রিয় (Active) করা হয়নি। অনুগ্রহ করে অ্যাডমিনের অনুমোদনের জন্য অপেক্ষা করুন।' 
      });
    }

    if (status === 'inactive') {
      return res.status(403).json({ 
        error: 'আপনার অ্যাকাউন্টটি নিষ্ক্রিয় (Inactive) রয়েছে। প্রধান অ্যাডমিনের সাথে যোগাযোগ করুন।' 
      });
    }

    const { role, roleLevel } = getNormalizedUserRole(user);
    const ownerId = role === 'owner' ? user.id : user.ownerId;
    if (!store.workspaces[ownerId]) {
      store.workspaces[ownerId] = createDefaultWorkspace(ownerId);
    }

    recordActivityLog(store, {
      ownerId,
      category: 'auth',
      action: 'অ্যাকাউন্ট লগইন',
      summary: `${user.name} (@${user.username}) সিস্টেমে লগইন করেছেন।`,
      actor: user
    });
    const saved = writeStore(store, false);
    // Avoid pushing entire workspace & logs to Firestore on every login to conserve daily Firestore write quota
    void saved;

    const safeUser = {
      ...sanitizeUserPublic(user, false),
      role,
      roleLevel,
      ownerId: role === 'owner' ? user.id : user.ownerId,
      status: 'active'
    };
    return res.json({ success: true, user: safeUser });
  } catch (err) {
    return res.status(500).json({ error: 'লগইন সার্ভার ত্রুটি' });
  }
});

// Register Endpoint: Requires email, optional phone, enforces uniqueness of username, email & phone
app.post('/api/register', async (req, res) => {
  try {
    const store = readStore();
    const { name, username, email, phone, password } = req.body;

    if (!name || !username || !email || !phone || !password) {
      return res.status(400).json({ error: 'সম্পূর্ণ নাম, ইউজারনেম, ইমেইল, ফোন নাম্বার এবং পাসওয়ার্ড পূরণ করুন' });
    }

    const trimmedUser = username.trim().toLowerCase();
    const trimmedEmail = email.trim().toLowerCase();
    const phoneCheck = validateAndNormalizeBdPhone(phone);

    if (!phoneCheck.valid) {
      return res.status(400).json({ error: phoneCheck.error || 'সঠিক বাংলাদেশি মোবাইল নাম্বার দিন' });
    }
    const normPhone = phoneCheck.normalized;

    // Email domain validation (Gmail or Outlook/Hotmail/Live only)
    const emailRegex = /^[a-zA-Z0-9._%+-]+@(gmail\.com|outlook\.com|hotmail\.com|live\.com)$/i;
    if (!emailRegex.test(trimmedEmail)) {
      return res.status(400).json({ 
        error: 'শুধুমাত্র জিমেইল (@gmail.com) অথবা মাইক্রোসফট আউটলুক (@outlook.com / @hotmail.com) ইমেইল গ্রহণযোগ্য। অন্য কোনো ইমেইল দিয়ে অ্যাকাউন্ট তৈরি করা যাবে না।' 
      });
    }

    // Unique Username Check
    if (store.users.some((u: any) => u.username.toLowerCase() === trimmedUser)) {
      return res.status(400).json({ error: 'এই ইউজারনেম দিয়ে ইতিমধ্যে একটি অ্যাকাউন্ট তৈরি আছে। ভিন্ন ইউজারনেম দিন।' });
    }

    // Unique Email Check
    if (store.users.some((u: any) => (u.email || '').toLowerCase() === trimmedEmail)) {
      return res.status(400).json({ error: 'এই ইমেইল অ্যাড্রেস দিয়ে ইতিমধ্যে একটি অ্যাকাউন্ট তৈরি আছে। একটি ইমেইল দিয়ে কেবল একটি অ্যাকাউন্ট করা যাবে।' });
    }

    // Unique Phone Check
    if (store.users.some((u: any) => normalizePhone(u.phone) === normPhone)) {
      return res.status(400).json({ error: 'এই ফোন নাম্বার দিয়ে ইতিমধ্যে একটি অ্যাকাউন্ট তৈরি আছে। ভিন্ন ফোন নাম্বার দিন।' });
    }

    const nowIso = new Date().toISOString();
    const newOwnerId = `owner_${Date.now()}_${Math.random().toString(36).substring(2, 6)}`;
    const newOwner = {
      id: newOwnerId,
      userCode: `UID-${1000 + store.users.length}`,
      username: username.trim(),
      email: trimmedEmail,
      phone: normPhone,
      name: name.trim(),
      role: 'owner',
      roleLevel: 2,
      ownerId: newOwnerId,
      password: password.trim(),
      status: 'pending',
      permissions: {
        canCashIn: true,
        canCashOut: true,
        canTransfer: true,
        canEditDelete: true,
        canManageInvestment: true,
        canManageAccounts: true,
        canViewReports: true,
        canViewProfitLoss: true
      },
      createdAt: nowIso,
      updatedAt: nowIso
    };

    store.users.push(newOwner);
    store.workspaces[newOwnerId] = createDefaultWorkspace(newOwnerId);
    recordActivityLog(store, {
      ownerId: newOwnerId,
      category: 'auth',
      action: 'নতুন অ্যাকাউন্ট রেজিস্ট্রেশন',
      summary: `${newOwner.name} (@${newOwner.username}) নতুন ব্যবসার অ্যাকাউন্টের জন্য নিবন্ধন করেছেন (অনুমোদন পেন্ডিং)।`,
      actor: newOwner
    });
    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.status(201).json({ 
      success: true, 
      pendingApproval: true,
      message: 'আপনার অ্যাকাউন্ট সফলভাবে তৈরি হয়েছে। প্রধান অ্যাডমিন আইডি অনুমোদন ও সক্রিয় (Active) করার পর আপনি লগইন করতে পারবেন।' 
    });
  } catch (err) {
    return res.status(500).json({ error: 'রেজিস্ট্রেশন ব্যর্থ হয়েছে' });
  }
});

// Forgot Password - Step 1: Send 6-digit OTP directly to User Email (NO client-side otpPreview)
app.post('/api/forgot-password', async (req, res) => {
  try {
    const store = readStore();
    const { email } = req.body;

    if (!email || !email.trim()) {
      return res.status(400).json({ error: 'আপনার নিবন্ধিত ইমেইল ঠিকানা প্রদান করুন' });
    }

    const trimmedEmail = email.trim().toLowerCase();
    const user = store.users.find((u: any) => (u.email || '').toLowerCase() === trimmedEmail);

    if (!user) {
      return res.status(404).json({ error: 'এই ইমেইল ঠিকানা দিয়ে কোনো নিবন্ধিত অ্যাকাউন্ট পাওয়া যায়নি' });
    }

    // Generate cryptographically random 6-digit OTP
    const otp = crypto.randomInt(100000, 1000000).toString();
    const expiresAt = Date.now() + 15 * 60 * 1000; // 15 minutes

    passwordResetOtps.set(trimmedEmail, {
      otp,
      expiresAt,
      userId: user.id,
      attempts: 0
    });
    saveOtpsToDisk();

    try {
      await sendOtpEmail(trimmedEmail, otp, user.name || user.username || 'User');
    } catch (mailErr: any) {
      passwordResetOtps.delete(trimmedEmail);
      saveOtpsToDisk();
      console.error('[Forgot Password Email Error]:', mailErr);
      if (mailErr?.code === 'EMAIL_NOT_CONFIGURED') {
        return res.status(503).json({
          error: 'ইমেইলে ওটিপি পাঠানোর জন্য সার্ভারে SMTP কনফিগার করা নেই (SMTP_USER ও SMTP_PASS / Gmail App Password সেট করুন)।'
        });
      }
      return res.status(500).json({
        error: 'ইমেইলে ওটিপি পাঠানো সম্ভব হয়নি। অনুগ্রহ করে SMTP সেটিংস ও ইমেইল ঠিকানা যাচাই করুন।'
      });
    }

    return res.json({
      success: true,
      message: `আপনার নিবন্ধিত ইমেইল (${trimmedEmail})-এ ৬ ডিজিটের ওটিপি (OTP) পাঠানো হয়েছে। অনুগ্রহ করে ইনবক্স বা Spam ফোল্ডার চেক করুন।`,
      email: trimmedEmail
    });
  } catch (err) {
    return res.status(500).json({ error: 'ওটিপি পাঠাতে সমস্যা হয়েছে' });
  }
});

// Forgot Password - Step 2: Verify Email OTP and Reset Password
app.post('/api/reset-password-otp', async (req, res) => {
  try {
    const store = readStore();
    const { email, otp, newPassword, confirmPassword } = req.body;

    if (!email || !otp || !newPassword) {
      return res.status(400).json({ error: 'ইমেইল, ইমেইলে প্রাপ্ত ৬ ডিজিটের ওটিপি এবং নতুন পাসওয়ার্ড প্রদান করুন' });
    }

    if (confirmPassword !== undefined && String(newPassword).trim() !== String(confirmPassword).trim()) {
      return res.status(400).json({ error: 'নতুন পাসওয়ার্ড দুটি ফিল্ডে মিলছে না' });
    }

    if (String(newPassword).trim().length < 3) {
      return res.status(400).json({ error: 'পাসওয়ার্ড ন্যূনতম ৩ অক্ষরের হতে হবে' });
    }

    const trimmedEmail = String(email).trim().toLowerCase();
    const trimmedOtp = String(otp).trim();

    if (!/^\d{6}$/.test(trimmedOtp)) {
      return res.status(400).json({ error: 'সঠিক ৬ ডিজিটের ওটিপি কোড প্রদান করুন' });
    }

    const record = passwordResetOtps.get(trimmedEmail);
    if (!record) {
      return res.status(400).json({ error: 'কোনো সক্রিয় ওটিপি পাওয়া যায়নি অথবা মেয়াদ শেষ হয়েছে। পুনরায় ওটিপি পাঠান।' });
    }

    if (Date.now() > record.expiresAt) {
      passwordResetOtps.delete(trimmedEmail);
      saveOtpsToDisk();
      return res.status(400).json({ error: 'ওটিপি-এর মেয়াদ শেষ হয়েছে। অনুগ্রহ করে আবার ওটিপি পাঠান।' });
    }

    if (record.otp !== trimmedOtp) {
      record.attempts = (record.attempts || 0) + 1;
      if (record.attempts >= 5) {
        passwordResetOtps.delete(trimmedEmail);
        saveOtpsToDisk();
        return res.status(400).json({ error: 'অতিরিক্ত ভুল ওটিপি চেষ্টার কারণে কোডটি বাতিল হয়েছে। পুনরায় নতুন ওটিপি পাঠান।' });
      }
      saveOtpsToDisk();
      return res.status(400).json({ error: 'ভুল ওটিপি কোড প্রদান করেছেন। ইমেইলে যাওয়া সঠিক ৬ ডিজিটের কোড দিন।' });
    }

    const user = store.users.find((u: any) => u.id === record.userId || (u.email || '').toLowerCase() === trimmedEmail);
    if (!user) {
      return res.status(404).json({ error: 'ব্যবহারকারী পাওয়া যায়নি' });
    }

    user.password = String(newPassword).trim();
    recordActivityLog(store, {
      ownerId: user.role === 'owner' ? user.id : user.ownerId,
      category: 'auth',
      action: 'ওটিপি দিয়ে পাসওয়ার্ড রিসেট',
      summary: `${user.name} (@${user.username}) ইমেইল OTP যাচাই করে পাসওয়ার্ড রিসেট করেছেন।`,
      actor: user
    });
    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    passwordResetOtps.delete(trimmedEmail);
    saveOtpsToDisk();

    return res.json({
      success: true,
      message: 'ইমেইল ওটিপি যাচাই সফল হয়েছে! পাসওয়ার্ড পরিবর্তন সম্পন্ন হয়েছে, এখন নতুন পাসওয়ার্ড দিয়ে লগইন করুন।'
    });
  } catch (err) {
    return res.status(500).json({ error: 'পাসওয়ার্ড পরিবর্তন ব্যর্থ হয়েছে' });
  }
});

// Profile Email Change Request (Requires Super Admin approval)
app.post('/api/profile/email-request', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const { requestedEmail, reason } = req.body;

    if (!userId || !requestedEmail) {
      return res.status(400).json({ error: 'ইউজার আইডি এবং নতুন ইমেইল আবশ্যক' });
    }

    const user = store.users.find((u: any) => u.id === userId);
    if (!user) {
      return res.status(404).json({ error: 'ব্যবহারকারী পাওয়া যায়নি' });
    }

    const roleCtx = resolveEffectiveRole(user, req, store);
    const trimmedNewEmail = String(requestedEmail).trim().toLowerCase();
    const emailRegex = /^[a-zA-Z0-9._%+-]+@(gmail\.com|outlook\.com|hotmail\.com|live\.com)$/i;
    if (!emailRegex.test(trimmedNewEmail)) {
      return res.status(400).json({ 
        error: 'শুধুমাত্র জিমেইল (@gmail.com) অথবা মাইক্রোসফট আউটলুক (@outlook.com / @hotmail.com) ইমেইল গ্রহণযোগ্য।' 
      });
    }

    if ((user.email || '').toLowerCase() === trimmedNewEmail) {
      return res.status(400).json({ error: 'এটি আপনার বর্তমান ইমেইল। পরিবর্তনের জন্য নতুন ইমেইল দিন।' });
    }

    const conflict = store.users.find((u: any) => u.id !== user.id && (u.email || '').toLowerCase() === trimmedNewEmail);
    if (conflict) {
      return res.status(400).json({ error: 'এই ইমেইলটি ইতিমধ্যে অন্য অ্যাকাউন্টে ব্যবহৃত হচ্ছে' });
    }

    const prevEmail = user.email || 'নাই';
    user.pendingEmailChange = {
      requestedEmail: trimmedNewEmail,
      requestedAt: new Date().toISOString(),
      reason: (reason || '').trim()
    };
    delete user.emailChangeNotice;
    user.updatedAt = new Date().toISOString();

    recordActivityLog(store, {
      ownerId: user.role === 'owner' ? user.id : user.ownerId,
      category: 'profile',
      action: 'ইমেইল পরিবর্তনের রিকুয়েস্ট',
      summary: `${user.name} (@${user.username}) ইমেইল (${prevEmail} → ${trimmedNewEmail}) পরিবর্তনের রিকুয়েস্ট পাঠিয়েছেন।`,
      actor: user,
      targetName: user.name,
      roleCtx,
      changes: [{ field: 'ইমেইল আবেদন', from: prevEmail, to: trimmedNewEmail }]
    });

    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({
      success: true,
      user: sanitizeUserPublic(user, false),
      message: 'ইমেইল পরিবর্তনের অনুরোধ সফলভাবে সুপার এডমিনের নিকট পাঠানো হয়েছে। অনুমোদিত হলে পরিবর্তন হবে।'
    });
  } catch (err) {
    return res.status(500).json({ error: 'ইমেইল পরিবর্তনের অনুরোধ পাঠানো যায়নি' });
  }
});

// Profile Email Change Approval / Rejection by Super Admin ONLY
app.post('/api/profile/email-approve', async (req, res) => {
  try {
    const store = readStore();
    const currentUserId = (req.body.currentUserId as string) || (req.headers['x-user-id'] as string);
    const currentUser = store.users.find((u: any) => u.id === currentUserId);
    if (!currentUser) {
      return res.status(401).json({ error: 'অননুমোদিত অ্যাক্সেস।' });
    }

    const roleCtx = resolveEffectiveRole(currentUser, req, store);
    if (roleCtx.actualRoleLevel !== 3 || roleCtx.effectiveRoleLevel !== 3 || roleCtx.isAuditOrPreview) {
      return res.status(403).json({ error: 'শুধুমাত্র সুপার এডমিন ইমেইল পরিবর্তন অনুমোদন বা রিজেক্ট করতে পারেন।' });
    }

    const { targetUserId, approve } = req.body;
    const targetUser = store.users.find((u: any) => u.id === targetUserId);
    if (!targetUser || !targetUser.pendingEmailChange) {
      return res.status(404).json({ error: 'ইমেইল পরিবর্তনের কোনো পেন্ডিং আবেদন পাওয়া যায়নি' });
    }

    const oldEmail = targetUser.email || 'নাই';
    const requestedEmail = targetUser.pendingEmailChange.requestedEmail;
    const nowIso = new Date().toISOString();

    if (approve) {
      const conflict = store.users.find((u: any) => u.id !== targetUser.id && (u.email || '').toLowerCase() === requestedEmail.toLowerCase());
      if (conflict) {
        return res.status(400).json({ error: 'এই ইমেইলটি ইতিমধ্যে অন্য অ্যাকাউন্টে ব্যবহৃত হচ্ছে' });
      }
      targetUser.email = requestedEmail;
      targetUser.emailChangeNotice = {
        status: 'approved',
        requestedEmail,
        decidedAt: nowIso,
        message: `আপনার নতুন ইমেইল (${requestedEmail}) সুপার এডমিন কর্তৃক এপ্রুভ ও আপডেট করা হয়েছে।`
      };
    } else {
      targetUser.emailChangeNotice = {
        status: 'rejected',
        requestedEmail,
        decidedAt: nowIso,
        message: `আপনার ইমেইল (${requestedEmail}) পরিবর্তনের রিকুয়েস্টটি সুপার এডমিন কর্তৃক এপ্রুভ হয়নি / রিজেক্ট করা হয়েছে।`
      };
    }
    delete targetUser.pendingEmailChange;
    targetUser.updatedAt = nowIso;

    recordActivityLog(store, {
      ownerId: targetUser.role === 'owner' ? targetUser.id : (targetUser.ownerId || currentUser.id),
      category: 'user',
      action: approve ? 'ইমেইল পরিবর্তন এপ্রুভ' : 'ইমেইল রিকুয়েস্ট রিজেক্ট',
      summary: approve
        ? `সুপার এডমিন ${currentUser.name} (@${currentUser.username}) ${targetUser.name} (@${targetUser.username})-এর ইমেইল (${oldEmail} → ${requestedEmail}) পরিবর্তন এপ্রুভ করেছেন।`
        : `সুপার এডমিন ${currentUser.name} (@${currentUser.username}) ${targetUser.name} (@${targetUser.username})-এর ইমেইল পরিবর্তনের রিকুয়েস্ট রিজেক্ট করেছেন।`,
      actor: currentUser,
      targetName: targetUser.name,
      roleCtx,
      changes: approve
        ? [{ field: 'ইমেইল', from: oldEmail, to: requestedEmail }]
        : [{ field: 'রিজেক্টকৃত ইমেইল আবেদন', to: requestedEmail }]
    });

    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    const ownerId = currentUser.role === 'owner' ? currentUser.id : currentUser.ownerId;
    const payload = getWorkspacePayload(store, ownerId, currentUser.id, req);

    return res.json({
      success: true,
      message: approve ? 'ইমেইল সফলভাবে এপ্রুভ ও পরিবর্তন করা হয়েছে।' : 'ইমেইল পরিবর্তনের রিকুয়েস্ট রিজেক্ট করা হয়েছে।',
      users: payload.users,
      data: payload
    });
  } catch (err) {
    return res.status(500).json({ error: 'ইমেইল অনুমোদন ব্যর্থ হয়েছে' });
  }
});

// Profile Phone Number Change Request (Strict Bangladeshi OTP-ready validation; Requires Super Admin approval)
app.post('/api/profile/phone-request', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const { requestedPhone, reason } = req.body;

    if (!userId || !requestedPhone) {
      return res.status(400).json({ error: 'ইউজার আইডি এবং নতুন ফোন নাম্বার আবশ্যক' });
    }

    const user = store.users.find((u: any) => u.id === userId);
    if (!user) {
      return res.status(404).json({ error: 'ব্যবহারকারী পাওয়া যায়নি' });
    }

    const roleCtx = resolveEffectiveRole(user, req, store);
    const phoneCheck = validateAndNormalizeBdPhone(requestedPhone);
    if (!phoneCheck.valid) {
      return res.status(400).json({ error: phoneCheck.error || 'সঠিক বাংলাদেশি মোবাইল নাম্বার দিন' });
    }
    const normNewPhone = phoneCheck.normalized;

    if (normalizePhone(user.phone) === normNewPhone) {
      return res.status(400).json({ error: 'এটি আপনার বর্তমান ফোন নাম্বার। পরিবর্তনের জন্য নতুন নাম্বার দিন।' });
    }

    const conflict = store.users.find(
      (u: any) => u.id !== user.id && normalizePhone(u.phone) === normNewPhone
    );
    if (conflict) {
      return res.status(400).json({ error: 'এই ফোন নাম্বারটি ইতিমধ্যে অন্য অ্যাকাউন্টে ব্যবহৃত হচ্ছে' });
    }

    const prevPhone = user.phone || 'নাই';
    user.pendingPhoneChange = {
      requestedPhone: normNewPhone,
      requestedAt: new Date().toISOString(),
      reason: (reason || '').trim()
    };
    delete user.phoneChangeNotice;
    user.updatedAt = new Date().toISOString();

    recordActivityLog(store, {
      ownerId: user.role === 'owner' ? user.id : user.ownerId,
      category: 'profile',
      action: 'ফোন নাম্বার পরিবর্তনের রিকুয়েস্ট',
      summary: `${user.name} (@${user.username}) ফোন নাম্বার (${prevPhone} → ${normNewPhone}) পরিবর্তনের রিকুয়েস্ট পাঠিয়েছেন।`,
      actor: user,
      targetName: user.name,
      roleCtx,
      changes: [{ field: 'ফোন নাম্বার আবেদন', from: prevPhone, to: normNewPhone }]
    });

    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({
      success: true,
      user: sanitizeUserPublic(user, false),
      message: 'ফোন নাম্বার পরিবর্তনের রিকুয়েস্ট সুপার এডমিনের নিকট পাঠানো হয়েছে। সুপার এডমিন এপ্রুভ করলে পরিবর্তন হবে।'
    });
  } catch (err) {
    return res.status(500).json({ error: 'ফোন নাম্বার পরিবর্তনের রিকুয়েস্ট পাঠানো যায়নি' });
  }
});

// Profile Phone Number Change Approval / Rejection by Super Admin ONLY
app.post('/api/profile/phone-approve', async (req, res) => {
  try {
    const store = readStore();
    const currentUserId = (req.body.currentUserId as string) || (req.headers['x-user-id'] as string);
    const currentUser = store.users.find((u: any) => u.id === currentUserId);
    if (!currentUser) {
      return res.status(401).json({ error: 'অননুমোদিত অ্যাক্সেস।' });
    }

    const roleCtx = resolveEffectiveRole(currentUser, req, store);
    if (roleCtx.actualRoleLevel !== 3 || roleCtx.effectiveRoleLevel !== 3 || roleCtx.isAuditOrPreview) {
      return res.status(403).json({ error: 'শুধুমাত্র সুপার এডমিন ফোন নাম্বার পরিবর্তন এপ্রুভ বা রিজেক্ট করতে পারবেন।' });
    }

    const { targetUserId, approve } = req.body;
    const targetUser = store.users.find((u: any) => u.id === targetUserId);
    if (!targetUser || !targetUser.pendingPhoneChange) {
      return res.status(404).json({ error: 'ফোন নাম্বার পরিবর্তনের কোনো পেন্ডিং রিকুয়েস্ট পাওয়া যায়নি' });
    }

    const oldPhone = targetUser.phone || 'নাই';
    const requestedPhone = targetUser.pendingPhoneChange.requestedPhone;
    const nowIso = new Date().toISOString();

    if (approve) {
      const phoneCheck = validateAndNormalizeBdPhone(requestedPhone);
      const normReqPhone = phoneCheck.valid ? phoneCheck.normalized : normalizePhone(requestedPhone);
      const conflict = store.users.find(
        (u: any) => u.id !== targetUser.id && normalizePhone(u.phone) === normReqPhone
      );
      if (conflict) {
        return res.status(400).json({ error: 'এই ফোন নাম্বারটি ইতিমধ্যে অন্য অ্যাকাউন্টে ব্যবহৃত হচ্ছে' });
      }
      targetUser.phone = normReqPhone;
      targetUser.phoneChangeNotice = {
        status: 'approved',
        requestedPhone: normReqPhone,
        decidedAt: nowIso,
        message: `আপনার নতুন ফোন নাম্বার (${normReqPhone}) সুপার এডমিন কর্তৃক এপ্রুভ ও আপডেট করা হয়েছে।`
      };
    } else {
      targetUser.phoneChangeNotice = {
        status: 'rejected',
        requestedPhone,
        decidedAt: nowIso,
        message: `আপনার ফোন নাম্বার (${requestedPhone}) পরিবর্তনের রিকুয়েস্টটি সুপার এডমিন কর্তৃক এপ্রুভ হয়নি / রিজেক্ট করা হয়েছে।`
      };
    }
    delete targetUser.pendingPhoneChange;
    targetUser.updatedAt = nowIso;

    recordActivityLog(store, {
      ownerId: targetUser.role === 'owner' ? targetUser.id : (targetUser.ownerId || currentUser.id),
      category: 'user',
      action: approve ? 'ফোন নাম্বার পরিবর্তন এপ্রুভ' : 'ফোন নাম্বার রিকুয়েস্ট রিজেক্ট',
      summary: approve
        ? `সুপার এডমিন ${currentUser.name} (@${currentUser.username}) ${targetUser.name} (@${targetUser.username})-এর ফোন নাম্বার (${oldPhone} → ${targetUser.phone}) পরিবর্তন এপ্রুভ করেছেন।`
        : `সুপার এডমিন ${currentUser.name} (@${currentUser.username}) ${targetUser.name} (@${targetUser.username})-এর ফোন নাম্বার পরিবর্তনের রিকুয়েস্ট রিজেক্ট করেছেন।`,
      actor: currentUser,
      targetName: targetUser.name,
      roleCtx,
      changes: approve
        ? [{ field: 'ফোন নাম্বার', from: oldPhone, to: targetUser.phone }]
        : [{ field: 'রিজেক্টকৃত নাম্বার আবেদন', to: requestedPhone }]
    });

    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    const ownerId = currentUser.role === 'owner' ? currentUser.id : currentUser.ownerId;
    const payload = getWorkspacePayload(store, ownerId, currentUser.id, req);

    return res.json({
      success: true,
      message: approve ? 'ফোন নাম্বার সফলভাবে এপ্রুভ ও পরিবর্তন করা হয়েছে।' : 'ফোন নাম্বার পরিবর্তনের রিকুয়েস্ট রিজেক্ট করা হয়েছে।',
      users: payload.users,
      data: payload
    });
  } catch (err) {
    return res.status(500).json({ error: 'ফোন নাম্বার অনুমোদন ব্যর্থ হয়েছে' });
  }
});

// Dismiss Email/Phone Change Decision Notice
app.post('/api/profile/dismiss-change-notice', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const { type } = req.body; // 'phone' | 'email' | 'all'
    if (!userId) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const user = store.users.find((u: any) => u.id === userId);
    if (!user) return res.status(404).json({ error: 'ব্যবহারকারী পাওয়া যায়নি' });

    if (type === 'phone' || type === 'all' || !type) {
      delete user.phoneChangeNotice;
    }
    if (type === 'email' || type === 'all' || !type) {
      delete user.emailChangeNotice;
    }
    user.updatedAt = new Date().toISOString();

    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({
      success: true,
      user: sanitizeUserPublic(user, false)
    });
  } catch {
    return res.status(500).json({ error: 'নোটিফিকেশন বন্ধ করা যায়নি' });
  }
});

// ----------------- Financial Data Endpoints (Strictly Isolated per Owner) -----------------

// 1. Get Financial Data for the logged-in user's workspace
app.get('/api/data', async (req, res) => {
  res.setHeader('Cache-Control', 'no-store, no-cache, must-revalidate, proxy-revalidate');
  res.setHeader('Pragma', 'no-cache');
  res.setHeader('Expires', '0');
  try {
    let store = getStoreFast();
    const userId = (req.query.userId as string) || (req.headers['x-user-id'] as string);
    
    if (!userId) {
      return res.status(401).json({ error: 'অননুমোদিত অ্যাক্সেস। অনুগ্রহ করে লগইন করুন।' });
    }

    const userPeek = store.users.find((u: any) => u.id === userId);
    if (!userPeek) {
      return res.status(401).json({ error: 'ব্যবহারকারী পাওয়া যায়নি।' });
    }
    const peekOwnerId = userPeek.role === 'owner' ? userPeek.id : userPeek.ownerId;
    if (!store.workspaces?.[peekOwnerId]) {
      store = readStore();
    }

    let resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) {
      return res.status(401).json({ error: 'ব্যবহারকারী পাওয়া যায়নি।' });
    }
    let roleCtx = resolveEffectiveRole(resolved.user, req, store);
    if (
      !roleCtx.isAuditOrPreview &&
      resolved.user.status &&
      resolved.user.status !== 'active' &&
      resolved.user.username?.toLowerCase() !== 'bashar'
    ) {
      return res.status(401).json({ error: 'আপনার অ্যাকাউন্টটি নিষ্ক্রিয় রয়েছে।' });
    }

    const knownUpdated = typeof req.query.knownUpdated === 'string' ? req.query.knownUpdated : '';
    const knownUsersSig = typeof req.query.knownUsersSig === 'string' ? req.query.knownUsersSig : '';
    const knownRoleSig = typeof req.query.knownRoleSig === 'string' ? req.query.knownRoleSig : '';

    // Ensure any SMS/notification forwarded to Cloud Firestore while the website/container was asleep is drained immediately
    const initialWs = resolved.workspace;
    if (
      firestoreDb &&
      initialWs?.smsWebhookSecret &&
      initialWs.smsWebhookEnabled !== false
    ) {
      const lastDrainMs = lastSmsDrainAt.get(resolved.ownerId) || 0;
      const shouldDrainNow = !knownUpdated || Date.now() - lastDrainMs >= 6000;
      if (shouldDrainNow) {
        const imported = await Promise.race([
          drainCloudSmsInboxForWorkspace(resolved.ownerId, String(initialWs.smsWebhookSecret)),
          new Promise<number>((resolve) => setTimeout(() => resolve(0), 2500))
        ]).catch(() => 0);

        if (imported > 0) {
          store = getStoreFast();
          const refreshed = resolveUserAndWorkspace(store, userId);
          if (refreshed) {
            resolved = refreshed;
            roleCtx = resolveEffectiveRole(resolved.user, req, store);
          }
        }
      }
    }

    const { ownerId, workspace } = resolved;
    const wsUpdated = String(workspace?.lastUpdated || '');
    const usersSig = computeUsersSignature(store);
    const roleSig = `${resolved.user.id}:${roleCtx.effectiveRole}:${roleCtx.effectiveRoleLevel}:${roleCtx.previewMode || ''}`;

    if (
      knownUpdated &&
      wsUpdated &&
      knownUpdated === wsUpdated &&
      knownUsersSig === usersSig &&
      knownRoleSig === roleSig
    ) {
      return res.json({
        unchanged: true,
        lastUpdated: wsUpdated,
        usersSig,
        roleSig
      });
    }

    const payload = getWorkspacePayload(store, ownerId, resolved.user.id, req);
    return res.json({
      ...payload,
      usersSig,
      roleSig
    });
  } catch (err) {
    return res.status(500).json({ error: 'ডেটা লোড করতে ব্যর্থ' });
  }
});

// 2. Add Transaction in user's isolated workspace
app.post('/api/transactions', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { user, ownerId, workspace } = resolved;
    const { 
      type, 
      amount, 
      accountId, 
      toAccountId, 
      partyName, 
      partyPhone, 
      trxId, 
      category, 
      note, 
      date, 
      time 
    } = req.body;

    const parsedAmount = Number(amount);
    if (!parsedAmount || parsedAmount <= 0) {
      return res.status(400).json({ error: 'সঠিক টাকার পরিমাণ দিন' });
    }

    const roleCtx = resolveEffectiveRole(user, req, store);
    if (type === 'investment' && roleCtx.effectiveRoleLevel < 2) {
      return res.status(403).json({ error: 'মডারেটরের মূল ইনভেস্টমেন্ট যোগ বা পরিবর্তনের অনুমতি নেই' });
    }

    const newTxn = {
      id: `trx_${Date.now()}_${Math.random().toString(36).substring(2, 6)}`,
      ownerId,
      type,
      amount: parsedAmount,
      accountId,
      toAccountId: type === 'transfer' ? toAccountId : undefined,
      partyName: partyName?.trim() || 'সাধারণ লেনদেন',
      partyPhone: partyPhone?.trim() || '',
      trxId: trxId?.trim() || '', // Optional
      category: category?.trim() || 'অন্যান্য',
      note: note?.trim() || '',
      date: normalizeDateYMD(date) || getDhakaTodayYMD(),
      time: time || '12:00',
      createdAt: new Date().toISOString(),
      createdBy: { id: user.id, name: user.name, role: roleCtx.effectiveRole }
    };

    // Recalculate account balances inside this workspace
    const findAcc = (accId?: string) =>
      workspace.accounts.find((a: any) => a.id === accId) ||
      (accId === 'cash' ? workspace.accounts.find((a: any) => a.type === 'cash' || a.id.startsWith('cash_')) : undefined);

    if (type === 'cash_in') {
      const acc = findAcc(accountId);
      if (acc) {
        acc.currentBalance += parsedAmount;
        acc.updatedAt = new Date().toISOString();
      }
    } else if (type === 'cash_out') {
      const acc = findAcc(accountId);
      if (acc) {
        acc.currentBalance -= parsedAmount;
        acc.updatedAt = new Date().toISOString();
      }
    } else if (type === 'transfer') {
      const srcAcc = findAcc(accountId);
      const destAcc = findAcc(toAccountId);
      if (srcAcc && destAcc) {
        srcAcc.currentBalance -= parsedAmount;
        destAcc.currentBalance += parsedAmount;
        srcAcc.updatedAt = new Date().toISOString();
        destAcc.updatedAt = new Date().toISOString();
      } else if (srcAcc) {
        srcAcc.currentBalance -= parsedAmount;
        srcAcc.updatedAt = new Date().toISOString();
      }
    } else if (type === 'investment') {
      const acc = findAcc(accountId);
      if (acc) {
        acc.currentBalance += parsedAmount;
        acc.updatedAt = new Date().toISOString();
      }
      workspace.initialInvestment += parsedAmount;
      if (!Array.isArray(workspace.investmentHistory)) workspace.investmentHistory = [];
      workspace.investmentHistory.push({
        id: `inv_${Date.now()}`,
        transactionId: newTxn.id,
        ownerId,
        amount: parsedAmount,
        date: newTxn.date,
        sourceAccountId: acc ? acc.id : 'cash',
        source: acc ? acc.name : 'সরাসরি বিনিয়োগ',
        note: newTxn.note || 'অতিরিক্ত মূলধন',
        createdAt: new Date().toISOString()
      });
    }

    const srcAccObj = findAcc(accountId);
    const destAccObj = type === 'transfer' ? findAcc(toAccountId) : undefined;
    recordActivityLog(store, {
      ownerId,
      category: 'transaction',
      action: `নতুন লেনদেন (${TXN_TYPE_LABELS[type] || type})`,
      summary: `${srcAccObj?.name || 'অ্যাকাউন্ট'}${destAccObj ? ` → ${destAccObj.name}` : ''}-এ ৳${parsedAmount} (${newTxn.partyName}) এন্ট্রি করা হয়েছে।`,
      actor: user,
      targetName: newTxn.partyName,
      roleCtx,
      changes: [
        { field: 'ধরন', to: TXN_TYPE_LABELS[type] || type },
        { field: 'পরিমাণ', to: `৳${parsedAmount}` },
        { field: 'অ্যাকাউন্ট', to: destAccObj ? `${srcAccObj?.name || ''} → ${destAccObj.name}` : (srcAccObj?.name || accountId) }
      ]
    });

    workspace.transactions = sortTransactionsChronologicalDesc([newTxn, ...workspace.transactions]);
    workspace.resetAt = '';
    workspace.lastUpdated = new Date().toISOString();
    markDirtyTransactionIds([newTxn.id]);
    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.status(201).json({ success: true, transaction: newTxn, data: getWorkspacePayload(store, ownerId, user.id, req) });
  } catch (err) {
    return res.status(500).json({ error: 'লেনদেন সংরক্ষণ করা যায়নি' });
  }
});

// 3. Delete Transaction (Permanently deletes & cleanly reverts balance/investment totals — never auto-restores)
app.delete('/api/transactions/:id', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.query.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { user, ownerId, workspace } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    if (roleCtx.effectiveRoleLevel < 2 && (roleCtx.previewMode === 'moderator' || !user.permissions?.canEditDelete)) {
      return res.status(403).json({ error: 'আপনার লেনদেন মুছে ফেলার অনুমতি নেই।' });
    }
    const { id } = req.params;
    const index = workspace.transactions.findIndex((t: any) => t.id === id);
    if (index === -1) {
      return res.status(404).json({ error: 'লেনদেনটি পাওয়া যায়নি' });
    }

    const txn = workspace.transactions[index];
    const amount = Number(txn.amount) || 0;
    const nowIso = new Date().toISOString();
    const findAcc = (accId?: string) =>
      workspace.accounts.find((a: any) => a.id === accId) ||
      (accId === 'cash' ? workspace.accounts.find((a: any) => a.type === 'cash' || a.id.startsWith('cash_')) : undefined);

    if (txn.type === 'cash_in') {
      const acc = findAcc(txn.accountId);
      if (acc) {
        acc.currentBalance -= amount;
        acc.updatedAt = nowIso;
      }
    } else if (txn.type === 'cash_out') {
      const acc = findAcc(txn.accountId);
      if (acc) {
        acc.currentBalance += amount;
        acc.updatedAt = nowIso;
      }
    } else if (txn.type === 'transfer') {
      const srcAcc = findAcc(txn.accountId);
      const destAcc = findAcc(txn.toAccountId);
      if (srcAcc) {
        srcAcc.currentBalance += amount;
        srcAcc.updatedAt = nowIso;
      }
      if (destAcc) {
        destAcc.currentBalance -= amount;
        destAcc.updatedAt = nowIso;
      }
    } else if (txn.type === 'investment') {
      const acc = findAcc(txn.accountId);
      if (acc) {
        acc.currentBalance -= amount;
        acc.updatedAt = nowIso;
      }
      workspace.initialInvestment = Math.max(0, (workspace.initialInvestment || 0) - amount);
      if (Array.isArray(workspace.investmentHistory)) {
        const byTxnIdIdx = workspace.investmentHistory.findIndex((h: any) => h && h.transactionId === id);
        if (byTxnIdIdx !== -1) {
          workspace.investmentHistory.splice(byTxnIdIdx, 1);
        } else {
          // Legacy investment history match by amount + date + createdAt proximity (within 10s)
          const txnMs = new Date(txn.createdAt || 0).getTime();
          const legacyIdx = workspace.investmentHistory.findIndex((h: any) =>
            h &&
            Number(h.amount) === amount &&
            Math.abs(new Date(h.createdAt || 0).getTime() - txnMs) < 10000
          );
          if (legacyIdx !== -1) {
            workspace.investmentHistory.splice(legacyIdx, 1);
          }
        }
      }
    }

    workspace.transactions.splice(index, 1);
    if (!Array.isArray(workspace.deletedTransactionIds)) {
      workspace.deletedTransactionIds = [];
    }
    if (!workspace.deletedTransactionIds.includes(id)) {
      workspace.deletedTransactionIds.push(id);
    }
    if (workspace.deletedTransactionIds.length > 10000) {
      workspace.deletedTransactionIds = workspace.deletedTransactionIds.slice(-10000);
    }
    if (!workspace.deletedTransactionTombstones || typeof workspace.deletedTransactionTombstones !== 'object') {
      workspace.deletedTransactionTombstones = {};
    }
    workspace.deletedTransactionTombstones[id] = nowIso;
    if (workspace.restoredTransactionTombstones && workspace.restoredTransactionTombstones[id]) {
      delete workspace.restoredTransactionTombstones[id];
    }

    // Save deleted transaction to rolling 30-day Quick Restore buffer so ONLY explicit Admin/Super Admin restore can bring it back (never auto-restores)
    const retentionCutoff = Date.now() - ARCHIVE_RETENTION_MS;
    const prevBuffer = Array.isArray(workspace.quickRestoreTxns) ? workspace.quickRestoreTxns : [];
    workspace.quickRestoreTxns = [
      ...prevBuffer.filter((item: any) => item && item.id !== id && new Date(item.deletedAt || 0).getTime() >= retentionCutoff),
      { ...txn, deletedAt: nowIso }
    ].slice(-2000);

    const delAccObj = findAcc(txn.accountId);
    recordActivityLog(store, {
      ownerId,
      category: 'transaction',
      action: `লেনদেন ডিলিট (${TXN_TYPE_LABELS[txn.type] || txn.type})`,
      summary: `${delAccObj?.name || 'অ্যাকাউন্ট'} থেকে ${txn.partyName || 'লেনদেন'}-এর ৳${amount} (${txn.date || ''}) স্থায়ীভাবে ডিলিট করা হয়েছে।`,
      actor: user,
      targetName: txn.partyName || txn.id,
      roleCtx,
      changes: [
        { field: 'মুছে ফেলা পরিমাণ', from: `৳${amount}`, to: 'ডিলিটেড' },
        { field: 'তারিখ', to: txn.date || '' }
      ]
    });

    workspace.lastUpdated = nowIso;
    markDirtyTransactionIds([id]);
    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({ success: true, message: 'লেনদেন স্থায়ীভাবে মুছে ফেলা হয়েছে এবং মোট হিসাব থেকে বাদ দেওয়া হয়েছে', data: getWorkspacePayload(store, ownerId, resolved.user.id, req) });
  } catch (err) {
    return res.status(500).json({ error: 'লেনদেন মুছতে সমস্যা হয়েছে' });
  }
});

// 4. Update / Edit Transaction
app.put('/api/transactions/:id', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { user, ownerId, workspace } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    if (roleCtx.effectiveRoleLevel < 2 && (roleCtx.previewMode === 'moderator' || !user.permissions?.canEditDelete)) {
      return res.status(403).json({ error: 'আপনার লেনদেন সম্পাদনা করার অনুমতি নেই।' });
    }
    const { id } = req.params;
    const index = workspace.transactions.findIndex((t: any) => t.id === id);
    if (index === -1) {
      return res.status(404).json({ error: 'লেনদেনটি পাওয়া যায়নি' });
    }

    const oldTxn = workspace.transactions[index];
    const oldAmount = Number(oldTxn.amount) || 0;
    const nowIso = new Date().toISOString();
    const findAcc = (accId?: string) =>
      workspace.accounts.find((a: any) => a.id === accId) ||
      (accId === 'cash' ? workspace.accounts.find((a: any) => a.type === 'cash' || a.id.startsWith('cash_')) : undefined);

    // Revert old effect
    if (oldTxn.type === 'cash_in') {
      const acc = findAcc(oldTxn.accountId);
      if (acc) {
        acc.currentBalance -= oldAmount;
        acc.updatedAt = nowIso;
      }
    } else if (oldTxn.type === 'cash_out') {
      const acc = findAcc(oldTxn.accountId);
      if (acc) {
        acc.currentBalance += oldAmount;
        acc.updatedAt = nowIso;
      }
    } else if (oldTxn.type === 'transfer') {
      const srcAcc = findAcc(oldTxn.accountId);
      const destAcc = findAcc(oldTxn.toAccountId);
      if (srcAcc) {
        srcAcc.currentBalance += oldAmount;
        srcAcc.updatedAt = nowIso;
      }
      if (destAcc) {
        destAcc.currentBalance -= oldAmount;
        destAcc.updatedAt = nowIso;
      }
    } else if (oldTxn.type === 'investment') {
      const acc = findAcc(oldTxn.accountId);
      if (acc) {
        acc.currentBalance -= oldAmount;
        acc.updatedAt = nowIso;
      }
      workspace.initialInvestment = Math.max(0, (workspace.initialInvestment || 0) - oldAmount);
    }

    const { type, amount, accountId, toAccountId, partyName, partyPhone, trxId, category, note, date, time } = req.body;
    const newAmount = Number(amount) || 0;

    const updatedTxn = {
      ...oldTxn,
      type: type || oldTxn.type,
      amount: newAmount,
      accountId: accountId || oldTxn.accountId,
      toAccountId: (type || oldTxn.type) === 'transfer' ? toAccountId : undefined,
      partyName: partyName !== undefined ? partyName.trim() : oldTxn.partyName,
      partyPhone: partyPhone !== undefined ? partyPhone.trim() : oldTxn.partyPhone,
      trxId: trxId !== undefined ? trxId.trim() : oldTxn.trxId,
      category: category !== undefined ? category.trim() : oldTxn.category,
      note: note !== undefined ? note.trim() : oldTxn.note,
      date: date || oldTxn.date,
      time: time || oldTxn.time,
      updatedAt: nowIso
    };

    if (updatedTxn.type === 'cash_in') {
      const acc = findAcc(updatedTxn.accountId);
      if (acc) {
        acc.currentBalance += newAmount;
        acc.updatedAt = nowIso;
      }
    } else if (updatedTxn.type === 'cash_out') {
      const acc = findAcc(updatedTxn.accountId);
      if (acc) {
        acc.currentBalance -= newAmount;
        acc.updatedAt = nowIso;
      }
    } else if (updatedTxn.type === 'transfer') {
      const srcAcc = findAcc(updatedTxn.accountId);
      const destAcc = findAcc(updatedTxn.toAccountId);
      if (srcAcc) {
        srcAcc.currentBalance -= newAmount;
        srcAcc.updatedAt = nowIso;
      }
      if (destAcc) {
        destAcc.currentBalance += newAmount;
        destAcc.updatedAt = nowIso;
      }
    } else if (updatedTxn.type === 'investment') {
      const acc = findAcc(updatedTxn.accountId);
      if (acc) {
        acc.currentBalance += newAmount;
        acc.updatedAt = nowIso;
      }
      workspace.initialInvestment = (workspace.initialInvestment || 0) + newAmount;
      if (Array.isArray(workspace.investmentHistory)) {
        const invRec = workspace.investmentHistory.find((h: any) => h && h.transactionId === id);
        if (invRec) invRec.amount = newAmount;
      }
    }

    const txnChanges: Array<{ field: string; from?: string; to?: string }> = [];
    if (oldAmount !== newAmount) txnChanges.push({ field: 'পরিমাণ', from: `৳${oldAmount}`, to: `৳${newAmount}` });
    if (oldTxn.type !== updatedTxn.type) txnChanges.push({ field: 'ধরন', from: TXN_TYPE_LABELS[oldTxn.type] || oldTxn.type, to: TXN_TYPE_LABELS[updatedTxn.type] || updatedTxn.type });
    if ((oldTxn.partyName || '') !== (updatedTxn.partyName || '')) txnChanges.push({ field: 'পার্টি', from: oldTxn.partyName, to: updatedTxn.partyName });
    if ((oldTxn.date || '') !== (updatedTxn.date || '')) txnChanges.push({ field: 'তারিখ', from: oldTxn.date, to: updatedTxn.date });

    recordActivityLog(store, {
      ownerId,
      category: 'transaction',
      action: 'লেনদেন সম্পাদনা (এডিট)',
      summary: `${updatedTxn.partyName || 'লেনদেন'}-এর লেনদেন আপডেট করা হয়েছে (৳${oldAmount} → ৳${newAmount})।`,
      actor: user,
      targetName: updatedTxn.partyName,
      roleCtx,
      changes: txnChanges.length > 0 ? txnChanges : [{ field: 'পরিমাণ', to: `৳${newAmount}` }]
    });

    workspace.transactions[index] = updatedTxn;
    workspace.transactions = sortTransactionsChronologicalDesc(workspace.transactions);
    workspace.lastUpdated = nowIso;
    markDirtyTransactionIds([id]);
    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({ success: true, transaction: updatedTxn, data: getWorkspacePayload(store, ownerId, resolved.user.id, req) });
  } catch (err) {
    return res.status(500).json({ error: 'লেনদেন আপডেট করতে সমস্যা হয়েছে' });
  }
});

// 4b. Toggle Visual Audit Checkmark on Transaction (strictly no balance/total side-effects)
app.patch('/api/transactions/:id/check', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { user, ownerId, workspace } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    const { id } = req.params;
    const index = (workspace.transactions || []).findIndex((t: any) => t.id === id);
    if (index === -1) {
      return res.status(404).json({ error: 'লেনদেনটি পাওয়া যায়নি' });
    }

    const isChecked = Boolean(req.body.isChecked);
    const nowIso = new Date().toISOString();
    const targetTxn = workspace.transactions[index];
    workspace.transactions[index] = {
      ...targetTxn,
      isChecked,
      updatedAt: nowIso
    };

    recordActivityLog(store, {
      ownerId,
      category: 'transaction',
      action: isChecked ? 'অডিট চেকমার্ক সম্পন্ন' : 'অডিট চেকমার্ক বাতিল',
      summary: `${targetTxn.partyName || 'লেনদেন'} (৳${targetTxn.amount})-এ চেকমার্ক ${isChecked ? 'দেওয়া হয়েছে' : 'বাতিল করা হয়েছে'}।`,
      actor: user,
      targetName: targetTxn.partyName,
      roleCtx
    });

    workspace.lastUpdated = nowIso;
    markDirtyTransactionIds([id]);

    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({
      success: true,
      transaction: workspace.transactions[index],
      data: getWorkspacePayload(store, ownerId, resolved.user.id, req)
    });
  } catch (err) {
    return res.status(500).json({ error: 'চেক স্ট্যাটাস সেভ করতে সমস্যা হয়েছে' });
  }
});

// 5. Update Investment
app.post('/api/investment', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { user, ownerId, workspace } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    if (roleCtx.effectiveRoleLevel < 2) {
      return res.status(403).json({ error: 'মডারেটরের মূল ইনভেস্টমেন্ট পরিবর্তনের অনুমতি নেই' });
    }
    const { initialInvestment, addition, sourceAccountId, source, note, addToBalance } = req.body;
    const prevCapital = workspace.initialInvestment || 0;

    const targetAccountId = sourceAccountId || workspace.accounts[0]?.id;
    const targetAccount = workspace.accounts.find((a: any) => a.id === targetAccountId) || workspace.accounts[0];

    if (addition && Number(addition) > 0) {
      const addAmt = Number(addition);
      workspace.initialInvestment += addAmt;

      if (addToBalance !== false && targetAccount) {
        targetAccount.currentBalance += addAmt;
        targetAccount.updatedAt = new Date().toISOString();
      }

      workspace.investmentHistory.push({
        id: `inv_${Date.now()}`,
        ownerId,
        amount: addAmt,
        date: new Date().toISOString().split('T')[0],
        sourceAccountId: targetAccount ? targetAccount.id : undefined,
        source: source || (targetAccount ? `${targetAccount.name}-এ জমা` : 'অতিরিক্ত মূলধন'),
        note: note || '',
        createdAt: new Date().toISOString()
      });

      recordActivityLog(store, {
        ownerId,
        category: 'investment',
        action: 'অতিরিক্ত মূলধন যোগ',
        summary: `ব্যবসায় ৳${addAmt} অতিরিক্ত মূলধন যোগ করা হয়েছে (মোট মূলধন: ৳${prevCapital} → ৳${workspace.initialInvestment})।`,
        actor: user,
        targetName: targetAccount?.name || 'মূলধন',
        roleCtx,
        changes: [{ field: 'মূলধন', from: `৳${prevCapital}`, to: `৳${workspace.initialInvestment}` }]
      });
    } else if (initialInvestment !== undefined && Number(initialInvestment) >= 0) {
      const newCap = Number(initialInvestment);
      const diff = newCap - workspace.initialInvestment;
      workspace.initialInvestment = newCap;

      if (addToBalance !== false && targetAccount) {
        targetAccount.currentBalance = Math.max(0, targetAccount.currentBalance + diff);
        targetAccount.updatedAt = new Date().toISOString();
      }

      workspace.investmentHistory.push({
        id: `inv_${Date.now()}`,
        ownerId,
        amount: newCap,
        date: new Date().toISOString().split('T')[0],
        sourceAccountId: targetAccount ? targetAccount.id : undefined,
        source: 'মূল ইনভেস্টমেন্ট নির্ধারণ',
        note: note || `মূলধন নির্ধারণ (ব্যালেন্স সমন্বয়: ${targetAccount ? targetAccount.name : ''})`,
        createdAt: new Date().toISOString()
      });

      recordActivityLog(store, {
        ownerId,
        category: 'investment',
        action: 'মূল ইনভেস্টমেন্ট আপডেট',
        summary: `ব্যবসার মূল ইনভেস্টমেন্ট ৳${prevCapital} থেকে ৳${newCap} নির্ধারণ করা হয়েছে।`,
        actor: user,
        targetName: 'মূল ইনভেস্টমেন্ট',
        roleCtx,
        changes: [{ field: 'মূলধন', from: `৳${prevCapital}`, to: `৳${newCap}` }]
      });
    }

    workspace.lastUpdated = new Date().toISOString();
    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({ success: true, data: getWorkspacePayload(store, ownerId, resolved.user.id, req) });
  } catch (err) {
    return res.status(500).json({ error: 'মূলধন আপডেট করতে সমস্যা হয়েছে' });
  }
});

// 6. Manage Accounts
app.post('/api/accounts', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { user, ownerId, workspace } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    if (roleCtx.effectiveRoleLevel < 2 && (roleCtx.previewMode === 'moderator' || !user.permissions?.canManageAccounts)) {
      return res.status(403).json({ error: 'আপনার অ্যাকাউন্ট বা ব্যালেন্স পরিবর্তন করার অনুমতি নেই।' });
    }
    const { id, name, type, accountNumber, currentBalance, notes, color } = req.body;

    if (id) {
      const existing = workspace.accounts.find((a: any) => a.id === id);
      if (existing) {
        const prevName = existing.name;
        const prevBal = existing.currentBalance;
        if (name) existing.name = name.trim();
        if (type) existing.type = type;
        if (accountNumber !== undefined) existing.accountNumber = accountNumber.trim();
        if (currentBalance !== undefined) existing.currentBalance = Number(currentBalance);
        if (notes !== undefined) existing.notes = notes.trim();
        if (color) existing.color = color;
        existing.updatedAt = new Date().toISOString();

        const accChanges: Array<{ field: string; from?: string; to?: string }> = [];
        if (prevName !== existing.name) accChanges.push({ field: 'নাম', from: prevName, to: existing.name });
        if (prevBal !== existing.currentBalance) accChanges.push({ field: 'ব্যালেন্স', from: `৳${prevBal}`, to: `৳${existing.currentBalance}` });
        recordActivityLog(store, {
          ownerId,
          category: 'account',
          action: 'অ্যাকাউন্ট সম্পাদনা',
          summary: `${existing.name} অ্যাকাউন্টের তথ্য/ব্যালেন্স আপডেট করা হয়েছে।`,
          actor: user,
          targetName: existing.name,
          roleCtx,
          changes: accChanges
        });
      }
    } else {
      const newAcc = {
        id: `acc_${Date.now()}`,
        ownerId,
        name: name?.trim() || 'নতুন হিসাব',
        type: type || 'other',
        accountNumber: accountNumber?.trim() || '',
        currentBalance: Number(currentBalance) || 0,
        initialBalance: Number(currentBalance) || 0,
        color: color || '#3B82F6',
        notes: notes?.trim() || '',
        updatedAt: new Date().toISOString()
      };
      workspace.accounts.push(newAcc);
      recordActivityLog(store, {
        ownerId,
        category: 'account',
        action: 'নতুন অ্যাকাউন্ট তৈরি',
        summary: `${newAcc.name} নামে নতুন অ্যাকাউন্ট যুক্ত করা হয়েছে (শুরু ব্যালেন্স: ৳${newAcc.currentBalance})।`,
        actor: user,
        targetName: newAcc.name,
        roleCtx,
        changes: [{ field: 'শুরু ব্যালেন্স', to: `৳${newAcc.currentBalance}` }]
      });
    }

    workspace.lastUpdated = new Date().toISOString();
    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({ success: true, data: getWorkspacePayload(store, ownerId, resolved.user.id, req) });
  } catch (err) {
    return res.status(500).json({ error: 'অ্যাকাউন্ট সংরক্ষণ করতে সমস্যা হয়েছে' });
  }
});

// 7. User Panel Management (Super Admin approves/activates; Sub-admins manage their own moderators)
app.post('/api/users/status', async (req, res) => {
  try {
    const store = readStore();
    const currentUserId = (req.body.currentUserId as string) || (req.headers['x-user-id'] as string);
    const currentUser = store.users.find((u: any) => u.id === currentUserId);

    const roleCtx = resolveEffectiveRole(currentUser || {}, req, store);
    if (!currentUser || roleCtx.effectiveRoleLevel < 2) {
      return res.status(403).json({ error: 'স্ট্যাটাস পরিবর্তনের অনুমতি নেই।' });
    }

    const isMainAdmin = roleCtx.effectiveRoleLevel === 3;
    const { targetUserId, status, role, permissions } = req.body;
    if (!targetUserId) {
      return res.status(400).json({ error: 'সঠিক ইউজার আইডি প্রদান করুন' });
    }

    const targetUser = store.users.find((u: any) => u.id === targetUserId);
    if (!targetUser) {
      return res.status(404).json({ error: 'ইউজার পাওয়া যায়নি' });
    }

    // Requirement 4: ONLY Super Admin can approve pending accounts or create/activate admin accounts
    if (targetUser.status === 'pending' && !isMainAdmin) {
      return res.status(403).json({ error: 'শুধুমাত্র প্রধান অ্যাডমিন (সুপার অ্যাডমিন) নতুন অ্যাকাউন্ট অনুমোদন ও সক্রিয় করতে পারেন।' });
    }

    // Non-main admin can only manage their own moderators
    if (!isMainAdmin && targetUser.ownerId !== currentUser.id) {
      return res.status(403).json({ error: 'আপনার শুধুমাত্র নিজের মডারেটরের স্ট্যাটাস পরিবর্তনের অনুমতি রয়েছে।' });
    }

    if (targetUser.username === 'bashar' && status && status !== 'active') {
      return res.status(400).json({ error: 'প্রধান অ্যাডমিন আইডি নিষ্ক্রিয় করা যাবে না।' });
    }

    const prevStatus = targetUser.status;
    const prevRole = targetUser.role;

    if (status && ['active', 'inactive', 'pending'].includes(status)) {
      targetUser.status = status;
    }

    if (isMainAdmin && role && ['owner', 'moderator'].includes(role)) {
      if (!(targetUser.username === 'bashar' && role !== 'owner')) {
        targetUser.role = role;
        targetUser.roleLevel = role === 'owner' ? 2 : 1;
        if (role === 'owner') {
          targetUser.ownerId = targetUser.id;
          if (!store.workspaces[targetUser.id]) {
            store.workspaces[targetUser.id] = createDefaultWorkspace(targetUser.id);
          }
        } else if (!targetUser.ownerId || targetUser.ownerId === targetUser.id) {
          targetUser.ownerId = currentUser.id;
        }
      }
    }

    if (permissions && typeof permissions === 'object') {
      targetUser.permissions = {
        ...targetUser.permissions,
        ...permissions
      };
    }

    const statusChanges: Array<{ field: string; from?: string; to?: string }> = [];
    if (prevStatus !== targetUser.status) statusChanges.push({ field: 'স্ট্যাটাস', from: prevStatus, to: targetUser.status });
    if (prevRole !== targetUser.role) statusChanges.push({ field: 'রোল', from: prevRole, to: targetUser.role });

    recordActivityLog(store, {
      ownerId: targetUser.role === 'owner' ? targetUser.id : (targetUser.ownerId || currentUser.id),
      category: 'user',
      action: 'ইউজার স্ট্যাটাস ও পারমিশন আপডেট',
      summary: `${targetUser.name} (@${targetUser.username})-এর স্ট্যাটাস/পারমিশন পরিবর্তন করা হয়েছে।`,
      actor: currentUser,
      targetName: targetUser.name,
      roleCtx,
      changes: statusChanges
    });

    targetUser.updatedAt = new Date().toISOString();
    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    const ownerId = currentUser.role === 'owner' ? currentUser.id : currentUser.ownerId;
    const payload = getWorkspacePayload(store, ownerId, currentUser.id, req);

    return res.json({ 
      success: true, 
      message: `আইডি সফলভাবে আপডেট ও ${targetUser.status === 'active' ? 'সক্রিয় (Active)' : targetUser.status === 'inactive' ? 'নিষ্ক্রিয় (Inactive)' : 'পেন্ডিং'} করা হয়েছে`,
      users: payload.users,
      data: payload
    });
  } catch (err) {
    return res.status(500).json({ error: 'স্ট্যাটাস আপডেট ব্যর্থ' });
  }
});

app.post('/api/users', async (req, res) => {
  try {
    const store = readStore();
    const currentUserId = (req.body.currentUserId as string) || (req.headers['x-user-id'] as string);
    const currentUser = store.users.find((u: any) => u.id === currentUserId);

    const roleCtx = resolveEffectiveRole(currentUser || {}, req, store);
    if (!currentUser || roleCtx.effectiveRoleLevel < 2) {
      return res.status(403).json({ error: 'ব্যবহারকারী পরিচালনার অনুমতি নেই।' });
    }

    const isMainAdmin = roleCtx.effectiveRoleLevel === 3;
    const { id, username, email, phone, name, password, permissions, status, role, userCode, avatarUrl } = req.body;
    if (!username || !name) {
      return res.status(400).json({ error: 'ইউজারনেম ও নাম প্রদান করুন' });
    }

    const trimmedPhone = phone !== undefined ? String(phone || '').trim() : undefined;
    let normPhone = '';
    if (trimmedPhone) {
      const phoneCheck = validateAndNormalizeBdPhone(trimmedPhone);
      if (!phoneCheck.valid) {
        return res.status(400).json({ error: phoneCheck.error || 'সঠিক বাংলাদেশি মোবাইল নাম্বার প্রদান করুন' });
      }
      normPhone = phoneCheck.normalized;
    }

    const nowIso = new Date().toISOString();

    if (id) {
      const existing = store.users.find((u: any) => u.id === id);
      if (!existing) {
        return res.status(404).json({ error: 'ব্যবহারকারী পাওয়া যায়নি' });
      }

      // Non-main admin can only edit their own moderators
      if (!isMainAdmin && existing.ownerId !== currentUser.id) {
        return res.status(403).json({ error: 'আপনার শুধুমাত্র নিজের মডারেটর সম্পাদনার অনুমতি রয়েছে।' });
      }

      const prevName = existing.name;
      const prevRole = existing.role;
      if (isMainAdmin && userCode && userCode.trim()) {
        existing.userCode = userCode.trim();
      }
      if (isMainAdmin && username && username.trim()) {
        const trimmedUser = username.trim().toLowerCase();
        const conflict = store.users.find((u: any) => u.id !== existing.id && u.username.toLowerCase() === trimmedUser);
        if (conflict) {
          return res.status(400).json({ error: 'এই ইউজারনেম ইতিমধ্যে অন্য অ্যাকাউন্টে ব্যবহৃত হচ্ছে।' });
        }
        existing.username = username.trim();
      }

      if (email && email.trim()) {
        const trimmedEmail = email.trim().toLowerCase();
        const conflict = store.users.find((u: any) => u.id !== existing.id && (u.email || '').toLowerCase() === trimmedEmail);
        if (conflict) {
          return res.status(400).json({ error: 'এই ইমেইল ইতিমধ্যে অন্য অ্যাকাউন্টে ব্যবহৃত হচ্ছে।' });
        }
        existing.email = trimmedEmail;
      }

      if (trimmedPhone !== undefined && isMainAdmin && !roleCtx.isAuditOrPreview) {
        if (normPhone) {
          const phoneConflict = store.users.find((u: any) => u.id !== existing.id && normalizePhone(u.phone) === normPhone);
          if (phoneConflict) {
            return res.status(400).json({ error: 'এই ফোন নাম্বার ইতিমধ্যে অন্য অ্যাকাউন্টে ব্যবহৃত হচ্ছে।' });
          }
          existing.phone = normPhone;
        } else {
          existing.phone = '';
        }
      }

      existing.name = name.trim();
      if (avatarUrl !== undefined) existing.avatarUrl = avatarUrl;
      if (password && password.trim()) existing.password = password.trim();
      if (permissions) existing.permissions = permissions;
      
      if (status && ['active', 'inactive', 'pending'].includes(status)) {
        if (!(existing.username === 'bashar' && status !== 'active')) {
          existing.status = status;
        }
      }
      if (isMainAdmin && role && ['owner', 'moderator'].includes(role)) {
        if (!(existing.username === 'bashar' && role !== 'owner')) {
          existing.role = role;
          existing.roleLevel = existing.username === 'bashar' ? 3 : role === 'owner' ? 2 : 1;
          if (role === 'owner') {
            existing.ownerId = existing.id;
            if (!store.workspaces[existing.id]) {
              store.workspaces[existing.id] = createDefaultWorkspace(existing.id);
            }
          } else if (!existing.ownerId || existing.ownerId === existing.id) {
            existing.ownerId = currentUser.id;
          }
        }
      }
      existing.updatedAt = nowIso;

      const uChanges: Array<{ field: string; from?: string; to?: string }> = [];
      if (prevName !== existing.name) uChanges.push({ field: 'নাম', from: prevName, to: existing.name });
      if (prevRole !== existing.role) uChanges.push({ field: 'রোল', from: prevRole, to: existing.role });
      recordActivityLog(store, {
        ownerId: existing.role === 'owner' ? existing.id : (existing.ownerId || currentUser.id),
        category: 'user',
        action: 'ইউজার তথ্য সম্পাদনা',
        summary: `${existing.name} (@${existing.username})-এর প্রোফাইল/রোল তথ্য আপডেট করা হয়েছে।`,
        actor: currentUser,
        targetName: existing.name,
        roleCtx,
        changes: uChanges
      });
    } else {
      if (!password || !password.trim()) {
        return res.status(400).json({ error: 'পাসওয়ার্ড প্রদান করুন' });
      }
      if (!normPhone) {
        return res.status(400).json({ error: 'নতুন অ্যাকাউন্ট তৈরি করতে সঠিক ১১ ডিজিটের বাংলাদেশি মোবাইল নাম্বার দেওয়া বাধ্যতামূলক।' });
      }
      const trimmedUser = username.trim().toLowerCase();
      if (store.users.some((u: any) => u.username.toLowerCase() === trimmedUser)) {
        return res.status(400).json({ error: 'এই ইউজারনেম ইতিমধ্যে ব্যবহৃত হয়েছে। ভিন্ন ইউজারনেম দিন।' });
      }

      let assignedEmail = email ? email.trim().toLowerCase() : `${trimmedUser}@gmail.com`;
      if (store.users.some((u: any) => (u.email || '').toLowerCase() === assignedEmail)) {
        return res.status(400).json({ error: 'এই ইমেইল দিয়ে ইতিমধ্যে একটি অ্যাকাউন্ট তৈরি আছে।' });
      }

      if (store.users.some((u: any) => normalizePhone(u.phone) === normPhone)) {
        return res.status(400).json({ error: 'এই ফোন নাম্বার দিয়ে ইতিমধ্যে একটি অ্যাকাউন্ট তৈরি আছে।' });
      }

      const assignedRole = (isMainAdmin && role === 'owner') ? 'owner' : 'moderator';
      const assignedRoleLevel = assignedRole === 'owner' ? 2 : 1;
      const assignedUserCode = userCode?.trim() || `UID-${1000 + store.users.length}`;
      const newUserId = `${assignedRole === 'owner' ? 'owner' : 'user'}_${Date.now()}_${Math.random().toString(36).substring(2, 6)}`;

      const newMod = {
        id: newUserId,
        userCode: assignedUserCode,
        username: username.trim(),
        email: assignedEmail,
        phone: normPhone,
        name: name.trim(),
        role: assignedRole,
        roleLevel: assignedRoleLevel,
        ownerId: assignedRole === 'owner' ? newUserId : currentUser.id,
        password: password.trim(),
        status: status || 'active',
        avatarUrl: avatarUrl || '',
        permissions: permissions || {
          canCashIn: true,
          canCashOut: true,
          canTransfer: true,
          canEditDelete: false,
          canManageInvestment: false,
          canManageAccounts: false,
          canViewReports: true,
          canViewProfitLoss: false
        },
        createdAt: nowIso,
        updatedAt: nowIso
      };
      store.users.push(newMod);
      if (assignedRole === 'owner' && !store.workspaces[newUserId]) {
        store.workspaces[newUserId] = createDefaultWorkspace(newUserId);
      }
      recordActivityLog(store, {
        ownerId: assignedRole === 'owner' ? newUserId : currentUser.id,
        category: 'user',
        action: 'নতুন ইউজার তৈরি',
        summary: `${newMod.name} (@${newMod.username})-কে ${assignedRole === 'owner' ? 'এডমিন' : 'মডারেটর'} হিসেবে যুক্ত করা হয়েছে।`,
        actor: currentUser,
        targetName: newMod.name,
        roleCtx,
        changes: [{ field: 'রোল', to: assignedRole === 'owner' ? 'এডমিন' : 'মডারেটর' }]
      });
    }

    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    const ownerId = currentUser.role === 'owner' ? currentUser.id : currentUser.ownerId;
    const payload = getWorkspacePayload(store, ownerId, currentUser.id, req);

    return res.json({ success: true, users: payload.users, data: payload });
  } catch (err) {
    return res.status(500).json({ error: 'ব্যবহারকারী সংরক্ষণ করা যায়নি' });
  }
});

app.delete('/api/users/:id', async (req, res) => {
  try {
    const store = readStore();
    const currentUserId = (req.query.currentUserId as string) || (req.headers['x-user-id'] as string);
    const currentUser = store.users.find((u: any) => u.id === currentUserId);

    const roleCtx = resolveEffectiveRole(currentUser || {}, req, store);
    if (!currentUser || roleCtx.effectiveRoleLevel < 2) {
      return res.status(403).json({ error: 'অনুমতি নেই' });
    }

    const isMainAdmin = roleCtx.effectiveRoleLevel === 3;
    const { id } = req.params;
    const targetIdx = store.users.findIndex((u: any) => u.id === id);
    if (targetIdx === -1) {
      return res.status(404).json({ error: 'ব্যবহারকারী পাওয়া যায়নি' });
    }

    const targetUser = store.users[targetIdx];
    if (targetUser.username === 'bashar' || targetUser.id === currentUser.id) {
      return res.status(400).json({ error: 'প্রধান অ্যাডমিন আইডি মুছে ফেলা যাবে না।' });
    }

    // Sub-admin can only delete their own appointed moderators
    if (!isMainAdmin && targetUser.ownerId !== currentUser.id) {
      return res.status(403).json({ error: 'আপনার শুধুমাত্র নিজের মডারেটর মুছে ফেলার অনুমতি রয়েছে।' });
    }

    store.users.splice(targetIdx, 1);
    if (store.workspaces[id]) {
      delete store.workspaces[id];
    }
    if (!Array.isArray(store.deletedUserIds)) {
      store.deletedUserIds = [];
    }
    if (!store.deletedUserIds.includes(id)) {
      store.deletedUserIds.push(id);
    }

    recordActivityLog(store, {
      ownerId: targetUser.role === 'owner' ? currentUser.id : (targetUser.ownerId || currentUser.id),
      category: 'user',
      action: 'ইউজার অ্যাকাউন্ট ডিলিট',
      summary: `${targetUser.name} (@${targetUser.username}) অ্যাকাউন্টটি ডিলিট করা হয়েছে।`,
      actor: currentUser,
      targetName: targetUser.name,
      roleCtx
    });

    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    const ownerId = currentUser.role === 'owner' ? currentUser.id : currentUser.ownerId;
    const payload = getWorkspacePayload(store, ownerId, currentUser.id, req);

    return res.json({ success: true, message: 'ব্যবহারকারী মুছে ফেলা হয়েছে', users: payload.users, data: payload });
  } catch (err) {
    return res.status(500).json({ error: 'ব্যবহারকারী মুছতে সমস্যা হয়েছে' });
  }
});

// Profile update endpoint (ID, Name, Email for Role 3, Username for Role 3, Strict Old + Confirmed Password, Avatar)
app.post('/api/profile', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    if (!userId) {
      return res.status(401).json({ error: 'লগইন আবশ্যক' });
    }

    const user = store.users.find((u: any) => u.id === userId);
    if (!user) {
      return res.status(404).json({ error: 'ব্যবহারকারী পাওয়া যায়নি' });
    }

    const roleCtx = resolveEffectiveRole(user, req, store);
    const { name, phone, avatarUrl, oldPassword, newPassword, confirmPassword, username, userCode, email } = req.body;
    const isMainAdmin = roleCtx.effectiveRoleLevel === 3;

    // Strict Password Change Verification: Requires oldPassword + matching newPassword & confirmPassword
    const hasOldPwd = typeof oldPassword === 'string' && oldPassword.trim().length > 0;
    const hasNewPwd = typeof newPassword === 'string' && newPassword.trim().length > 0;
    const hasConfirmPwd = typeof confirmPassword === 'string' && confirmPassword.trim().length > 0;

    if (hasOldPwd || hasNewPwd || hasConfirmPwd) {
      if (!hasOldPwd) {
        return res.status(400).json({ error: 'পাসওয়ার্ড পরিবর্তন করতে অবশ্যই পুরাতন (বর্তমান) পাসওয়ার্ড দিতে হবে।' });
      }
      if (oldPassword.trim() !== String(user.password)) {
        return res.status(400).json({ error: 'পুরাতন পাসওয়ার্ডটি সঠিক নয়! পাসওয়ার্ড পরিবর্তন হয়নি।' });
      }
      if (!hasNewPwd || !hasConfirmPwd) {
        return res.status(400).json({ error: 'নতুন পাসওয়ার্ড উভয় ফিল্ডে (২টি ঘরেই) সঠিকভাবে প্রদান করুন।' });
      }
      if (newPassword.trim().length < 3) {
        return res.status(400).json({ error: 'নতুন পাসওয়ার্ড কমপক্ষে ৩ অক্ষরের হতে হবে।' });
      }
      if (newPassword.trim() !== confirmPassword.trim()) {
        return res.status(400).json({ error: 'নতুন পাসওয়ার্ড দুটি ফিল্ডে মিলছে না! পাসওয়ার্ড পরিবর্তন হয়নি।' });
      }
    }

    if (name && name.trim()) {
      user.name = name.trim();
    }
    if (phone !== undefined) {
      const trimmedPhone = String(phone || '').trim();
      const normCurrent = normalizePhone(user.phone);
      const isClearing = !trimmedPhone;
      const checkRes = isClearing ? null : validateAndNormalizeBdPhone(trimmedPhone);
      const normPhone = checkRes ? checkRes.normalized : '';
      const isChangingPhone = normCurrent !== normPhone || trimmedPhone !== String(user.phone || '').trim();
      if (isChangingPhone) {
        if (!(isMainAdmin && !roleCtx.isAuditOrPreview)) {
          return res.status(403).json({
            error: 'ফোন নাম্বার সরাসরি পরিবর্তন করা যাবে না। প্রোফাইল থেকে নাম্বার পরিবর্তনের রিকুয়েস্ট দিন, সুপার এডমিন এপ্রুভ করলে পরিবর্তন হবে।'
          });
        }
        if (isClearing || !checkRes?.valid) {
          return res.status(400).json({ error: checkRes?.error || 'সঠিক ১১ ডিজিটের বাংলাদেশি মোবাইল নাম্বার প্রদান করুন।' });
        }
        const phoneConflict = store.users.find((u: any) => u.id !== user.id && normalizePhone(u.phone) === normPhone);
        if (phoneConflict) {
          return res.status(400).json({ error: 'এই ফোন নাম্বার ইতিমধ্যে অন্য অ্যাকাউন্টে ব্যবহৃত হচ্ছে।' });
        }
        user.phone = normPhone;
      }
    }
    if (avatarUrl !== undefined) {
      user.avatarUrl = avatarUrl.trim();
    }

    // Only Main Admin (Role 3, bashar) can directly edit username, userCode, or email
    if (isMainAdmin) {
      if (username && username.trim()) {
        const trimmedUser = username.trim().toLowerCase();
        const conflict = store.users.find((u: any) => u.id !== user.id && u.username.toLowerCase() === trimmedUser);
        if (conflict) {
          return res.status(400).json({ error: 'এই ইউজারনেম ইতিমধ্যে অন্য অ্যাকাউন্টে ব্যবহৃত হচ্ছে।' });
        }
        user.username = username.trim();
      }
      if (userCode && userCode.trim()) {
        user.userCode = userCode.trim();
      }
      if (email && email.trim()) {
        const trimmedEmail = email.trim().toLowerCase();
        const conflict = store.users.find((u: any) => u.id !== user.id && (u.email || '').toLowerCase() === trimmedEmail);
        if (conflict) {
          return res.status(400).json({ error: 'এই ইমেইল ইতিমধ্যে অন্য অ্যাকাউন্টে ব্যবহৃত হচ্ছে।' });
        }
        user.email = trimmedEmail;
      }
    }

    // Apply password update only after all checks succeeded
    if (hasOldPwd && hasNewPwd && hasConfirmPwd) {
      user.password = newPassword.trim();
    }

    user.updatedAt = new Date().toISOString();
    recordActivityLog(store, {
      ownerId: user.role === 'owner' ? user.id : user.ownerId,
      category: 'profile',
      action: hasNewPwd ? 'প্রোফাইল ও পাসওয়ার্ড পরিবর্তন' : 'প্রোফাইল আপডেট',
      summary: `${user.name} (@${user.username}) নিজের প্রোফাইল তথ্য হালনাগাদ করেছেন।`,
      actor: user,
      targetName: user.name,
      roleCtx
    });
    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    const safeUser = sanitizeUserPublic(user, false);
    return res.json({ 
      success: true, 
      message: hasNewPwd ? 'প্রোফাইল ও পাসওয়ার্ড সফলভাবে আপডেট করা হয়েছে' : 'প্রোফাইল সফলভাবে আপডেট করা হয়েছে', 
      user: safeUser 
    });
  } catch (err) {
    return res.status(500).json({ error: 'প্রোফাইল আপডেট ব্যর্থ হয়েছে' });
  }
});

// 8. Public Branding & Custom Logo Endpoints (App Header/Sidebar/Login + Daily Report Print)
app.get('/api/public-branding', (_req, res) => {
  res.setHeader('Cache-Control', 'no-store, no-cache, must-revalidate');
  try {
    const store = getStoreFast();
    const defaultWs = store.workspaces?.[DEFAULT_OWNER_ID];
    return res.json({
      customLogoUrl: defaultWs?.customLogoUrl || ''
    });
  } catch {
    return res.json({ customLogoUrl: '' });
  }
});

app.post('/api/workspace/logo', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { ownerId, workspace, user } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    const { customLogoUrl } = req.body;
    const cleanLogo = typeof customLogoUrl === 'string' ? customLogoUrl : '';
    workspace.customLogoUrl = cleanLogo;
    workspace.lastUpdated = new Date().toISOString();

    recordActivityLog(store, {
      ownerId,
      category: 'system',
      action: 'অ্যাপ ও রিপোর্ট লোগো পরিবর্তন',
      summary: workspace.customLogoUrl ? 'ওয়েব অ্যাপ ও প্রিন্ট রিপোর্টের জন্য নতুন কাস্টম লোগো স্থায়ীভাবে সেট করা হয়েছে।' : 'ডিফল্ট "হিসাব খাতা" লোগো পুনঃস্থাপন করা হয়েছে।',
      actor: user,
      roleCtx
    });

    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({
      success: true,
      message: workspace.customLogoUrl ? 'কাস্টম লোগো স্থায়ীভাবে সেভ হয়েছে' : 'ডিফল্ট লোগো পুনঃস্থাপন করা হয়েছে',
      data: getWorkspacePayload(store, ownerId, user.id, req)
    });
  } catch (err) {
    return res.status(500).json({ error: 'লোগো সংরক্ষণ করা যায়নি' });
  }
});

// 8b. Admin-only Standalone Day-wise Account & Expense Calculator Persistence (Isolated from main cashbook)
app.post('/api/workspace/admin-calculator', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { ownerId, workspace, user } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    if (roleCtx.effectiveRoleLevel < 2) {
      return res.status(403).json({
        error: 'শুধুমাত্র অ্যাডমিন বা সুপার এডমিন হিসাব ক্যালকুলেটর ব্যবহার ও সংরক্ষণ করতে পারবেন।'
      });
    }

    const nowIso = new Date().toISOString();
    const rawTitle = typeof req.body.title === 'string' ? req.body.title.trim().slice(0, 120) : '';
    const rawDate = typeof req.body.date === 'string' ? req.body.date.trim().slice(0, 30) : '';
    const rawNotes = typeof req.body.notes === 'string' ? req.body.notes.slice(0, 1000) : '';
    const action = typeof req.body.action === 'string' ? req.body.action : 'save_day';
    const targetDate = normalizeDateYMD(rawDate) || getDhakaTodayYMD();

    const { days: daysMap, deletedDays } = extractCalcDaysAndTombstones(workspace.adminCalculatorData);
    const { monthlyNotepads, deletedNotepadMonths } = extractNotepadMonthsAndTombstones(
      workspace.adminCalculatorData
    );

    let nextCalculatorData: any;
    let successMsg = 'হিসাব ক্যালকুলেটর স্থায়ীভাবে সংরক্ষণ করা হয়েছে';

    if (action === 'save_notepad_month' || action === 'delete_notepad_month') {
      const targetMonth =
        normalizeMonthYM(req.body.notepadMonth || req.body.month || req.body.date) ||
        getDhakaTodayYMD().slice(0, 7);

      if (action === 'delete_notepad_month') {
        delete monthlyNotepads[targetMonth];
        deletedNotepadMonths[targetMonth] = nowIso;
        successMsg = 'নির্বাচিত মাসের খরচের নোটপ্যাড পরিষ্কার করা হয়েছে';
      } else {
        const sanitizedRows = sanitizeNotepadRowsList(req.body.notepadRows || req.body.rows, targetMonth, 600);
        if (hasNotepadSheetContent(sanitizedRows)) {
          monthlyNotepads[targetMonth] = {
            month: targetMonth,
            rows: sanitizedRows,
            updatedAt: nowIso,
            updatedByName: user.name
          };
          delete deletedNotepadMonths[targetMonth];
        } else if (monthlyNotepads[targetMonth]) {
          delete monthlyNotepads[targetMonth];
          deletedNotepadMonths[targetMonth] = nowIso;
        }
        successMsg = 'মাসিক খরচের নোটপ্যাড সফলভাবে সংরক্ষণ করা হয়েছে';
      }

      const prevCalc = workspace.adminCalculatorData || {};
      nextCalculatorData = {
        title:
          typeof prevCalc.title === 'string' && prevCalc.title.trim()
            ? prevCalc.title.trim().slice(0, 120)
            : 'ব্যাংক ও খরচ হিসাব শিট',
        date: normalizeDateYMD(prevCalc.date) || getDhakaTodayYMD(),
        notes: typeof prevCalc.notes === 'string' ? prevCalc.notes.slice(0, 1000) : '',
        accounts: sanitizeCalcItemsList(prevCalc.accounts, 'acc_row', 100),
        expenses: sanitizeCalcItemsList(prevCalc.expenses, 'exp_row', 200),
        days: capCalcDays(daysMap, 400),
        deletedDays,
        monthlyNotepads: capNotepadMonths(monthlyNotepads, 36),
        deletedNotepadMonths,
        updatedAt: nowIso,
        updatedByName: prevCalc.updatedByName || user.name
      };
    } else {
      let nextActiveSheet: any;

      if (action === 'delete_day') {
        delete daysMap[targetDate];
        deletedDays[targetDate] = nowIso;
        nextActiveSheet = {
          date: targetDate,
          title: 'ব্যাংক ও খরচ হিসাব শিট',
          notes: '',
          accounts: [],
          expenses: [],
          updatedAt: nowIso,
          updatedByName: user.name
        };
        successMsg = 'নির্বাচিত দিনের হিসাব পরিষ্কার করা হয়েছে (অন্যান্য দিনের হিসাব সুরক্ষিত আছে)';
      } else {
        const sanitizedAccounts = sanitizeCalcItemsList(req.body.accounts, 'acc_row', 100);
        const sanitizedExpenses = sanitizeCalcItemsList(req.body.expenses, 'exp_row', 200);
        nextActiveSheet = {
          date: targetDate,
          title: rawTitle || 'ব্যাংক ও খরচ হিসাব শিট',
          notes: rawNotes,
          accounts: sanitizedAccounts,
          expenses: sanitizedExpenses,
          updatedAt: nowIso,
          updatedByName: user.name
        };

        if (hasCalcSheetContent(nextActiveSheet)) {
          daysMap[targetDate] = nextActiveSheet;
          delete deletedDays[targetDate];
        } else if (daysMap[targetDate]) {
          delete daysMap[targetDate];
          deletedDays[targetDate] = nowIso;
        }
      }

      nextCalculatorData = {
        ...nextActiveSheet,
        days: capCalcDays(daysMap, 400),
        deletedDays,
        monthlyNotepads: capNotepadMonths(monthlyNotepads, 36),
        deletedNotepadMonths
      };
    }

    workspace.adminCalculatorData = nextCalculatorData;
    workspace.lastUpdated = nowIso;

    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({
      success: true,
      message: successMsg,
      adminCalculatorData: nextCalculatorData,
      data: getWorkspacePayload(store, ownerId, user.id, req)
    });
  } catch (err) {
    return res.status(500).json({ error: 'হিসাব ক্যালকুলেটর সংরক্ষণ করা যায়নি' });
  }
});

// 9. Explicit Admin Manual Backup Restore Endpoint (NEVER runs automatically after delete/reset)
app.post('/api/backup/restore', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { user, ownerId } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    if (roleCtx.effectiveRoleLevel < 2) {
      return res.status(403).json({ error: 'শুধুমাত্র অ্যাডমিন বা সুপার এডমিন ব্যাকআপ রিস্টোর করতে পারবেন।' });
    }

    const { backupData, explicitAdminRestore } = req.body;
    if (!explicitAdminRestore || !backupData || typeof backupData !== 'object') {
      return res.status(400).json({ error: 'সঠিক ব্যাকআপ ফাইল বা তথ্য প্রদান করুন।' });
    }

    const currentWs = store.workspaces[ownerId] || createDefaultWorkspace(ownerId);
    const nowIso = new Date().toISOString();
    const rawTxns = Array.isArray(backupData.transactions) ? backupData.transactions : [];
    const dedupMap = new Map<string, any>();
    const restoredTombstones: Record<string, string> = { ...(currentWs.restoredTransactionTombstones || {}) };
    const deletedTombstones: Record<string, string> = { ...(currentWs.deletedTransactionTombstones || {}) };
    for (const t of rawTxns) {
      if (t && t.id && !dedupMap.has(t.id)) {
        dedupMap.set(t.id, t);
        restoredTombstones[t.id] = nowIso;
        delete deletedTombstones[t.id];
      }
    }
    if (Array.isArray(currentWs.transactions)) {
      for (const curTxn of currentWs.transactions) {
        if (curTxn?.id && !dedupMap.has(curTxn.id)) {
          deletedTombstones[curTxn.id] = nowIso;
          delete restoredTombstones[curTxn.id];
        }
      }
    }
    const restoredWorkspace = {
      initialInvestment: Number(backupData.initialInvestment) || 0,
      investmentHistory: Array.isArray(backupData.investmentHistory) ? backupData.investmentHistory : [],
      accounts: Array.isArray(backupData.accounts) && backupData.accounts.length > 0
        ? backupData.accounts
        : (Array.isArray(currentWs.accounts) && currentWs.accounts.length > 0 ? currentWs.accounts : createDefaultAccounts(ownerId)),
      transactions: sortTransactionsChronologicalDesc(Array.from(dedupMap.values())),
      customLogoUrl: typeof backupData.customLogoUrl === 'string' ? backupData.customLogoUrl : (currentWs.customLogoUrl || ''),
      deletedTransactionIds: Object.keys(deletedTombstones),
      deletedTransactionTombstones: deletedTombstones,
      restoredTransactionTombstones: restoredTombstones,
      quickRestoreTxns: Array.isArray(currentWs.quickRestoreTxns) ? currentWs.quickRestoreTxns : [],
      quickRestoreResetSnapshots: Array.isArray(currentWs.quickRestoreResetSnapshots) ? currentWs.quickRestoreResetSnapshots : [],
      smsWebhookSecret: currentWs.smsWebhookSecret,
      smsWebhookEnabled: currentWs.smsWebhookEnabled,
      smsRecordCashOut: currentWs.smsRecordCashOut,
      smsAutoEntryLogs: Array.isArray(currentWs.smsAutoEntryLogs) ? currentWs.smsAutoEntryLogs : [],
      resetAt: '',
      restoredAt: nowIso,
      lastUpdated: nowIso
    };

    store.workspaces[ownerId] = restoredWorkspace;
    recordActivityLog(store, {
      ownerId,
      category: 'system',
      action: 'ফাইল ব্যাকআপ রিস্টোর',
      summary: `ব্যাকআপ ফাইল থেকে ${dedupMap.size}টি লেনদেন রিস্টোর করা হয়েছে।`,
      actor: user,
      roleCtx,
      changes: [{ field: 'রিস্টোরকৃত লেনদেন', to: `${dedupMap.size}টি` }]
    });
    markDirtyTransactionIds([
      ...Array.from(dedupMap.keys()),
      ...Object.keys(deletedTombstones)
    ]);
    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({
      success: true,
      message: 'ব্যাকআপ থেকে ডাটা সফলভাবে রিস্টোর সম্পন্ন হয়েছে!',
      data: getWorkspacePayload(store, ownerId, user.id, req)
    });
  } catch (err) {
    return res.status(500).json({ error: 'ব্যাকআপ রিস্টোর করতে সমস্যা হয়েছে' });
  }
});

// 9b. Explicit 1-Click Quick Restore (STRICTLY Super Admin or Admin ONLY — never auto-restores, never Moderator)
app.post('/api/backup/quick-restore', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { user, ownerId, workspace } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    const isAdmin = roleCtx.effectiveRoleLevel >= 2;
    if (!isAdmin) {
      return res.status(403).json({ error: 'শুধুমাত্র সুপার এডমিন বা এডমিন ডিলিট হওয়া ডাটা রিস্টোর করতে পারবেন।' });
    }

    const rawDays = Number(req.body?.days);
    const days = rawDays === 2 ? 2 : rawDays === 3 ? 3 : 1;
    const bnDays = days === 1 ? '১' : days === 2 ? '২' : '৩';

    const nowMs = Date.now();
    const cutoffMs = getDhakaDayWindowCutoffMs(days);
    const retentionCutoffMs = nowMs - ARCHIVE_RETENTION_MS;
    const todayYMD = getDhakaTodayYMD();

    const findAcc = (accId?: string) =>
      workspace.accounts.find((a: any) => a.id === accId) ||
      (accId === 'cash' || !accId ? workspace.accounts.find((a: any) => a.type === 'cash' || a.id.startsWith('cash_')) : undefined) ||
      workspace.accounts[0];

    const applyTxnToAccounts = (txn: any) => {
      const amt = Number(txn.amount) || 0;
      if (amt <= 0) return;
      if (txn.type === 'cash_in') {
        const acc = findAcc(txn.accountId);
        if (acc) {
          acc.currentBalance += amt;
          acc.updatedAt = new Date().toISOString();
        }
      } else if (txn.type === 'cash_out') {
        const acc = findAcc(txn.accountId);
        if (acc) {
          acc.currentBalance -= amt;
          acc.updatedAt = new Date().toISOString();
        }
      } else if (txn.type === 'transfer') {
        const srcAcc = findAcc(txn.accountId);
        const destAcc = findAcc(txn.toAccountId);
        if (srcAcc) {
          srcAcc.currentBalance -= amt;
          srcAcc.updatedAt = new Date().toISOString();
        }
        if (destAcc && destAcc.id !== srcAcc?.id) {
          destAcc.currentBalance += amt;
          destAcc.updatedAt = new Date().toISOString();
        }
      } else if (txn.type === 'investment') {
        const acc = findAcc(txn.accountId);
        if (acc) {
          acc.currentBalance += amt;
          acc.updatedAt = new Date().toISOString();
        }
        workspace.initialInvestment = (workspace.initialInvestment || 0) + amt;
        if (!Array.isArray(workspace.investmentHistory)) workspace.investmentHistory = [];
        if (!workspace.investmentHistory.some((h: any) => h && h.transactionId === txn.id)) {
          workspace.investmentHistory.push({
            id: `inv_${Date.now()}_${Math.random().toString(36).substring(2, 5)}`,
            transactionId: txn.id,
            ownerId,
            amount: amt,
            date: txn.date || todayYMD,
            sourceAccountId: acc ? acc.id : 'cash',
            source: acc ? acc.name : 'কুইক রিস্টোর মূলধন',
            note: txn.note || 'কুইক রিস্টোর',
            createdAt: new Date().toISOString()
          });
        }
      }
    };

    let restoredCount = 0;
    const existingIds = new Set((workspace.transactions || []).map((t: any) => t.id));
    const restoredIds = new Set<string>();

    // Step 1: Restore ALL reset snapshots taken within the selected N-day window (100% complete — never drops older transactions inside a snapshot!)
    const allSnapshots = Array.isArray(workspace.quickRestoreResetSnapshots) ? workspace.quickRestoreResetSnapshots : [];
    const windowSnapshots = isAdmin
      ? allSnapshots.filter((s: any) => s && new Date(s.savedAt || 0).getTime() >= cutoffMs)
      : [];

    if (windowSnapshots.length > 0) {
      // Process chronologically so full account snapshot restores cleanly if workspace is empty, and all transactions across snapshots restore without loss
      windowSnapshots.sort((a: any, b: any) => new Date(a.savedAt || 0).getTime() - new Date(b.savedAt || 0).getTime());
      const consumedSnapIds = new Set<string>();

      for (const snap of windowSnapshots) {
        consumedSnapIds.add(snap.id);
        const snapTxns = Array.isArray(snap.transactions) ? snap.transactions : [];
        const canRestoreWholeWorkspace =
          (workspace.transactions || []).length === 0 &&
          (workspace.initialInvestment || 0) === 0 &&
          Array.isArray(snap.accounts) &&
          snap.accounts.length > 0;

        if (canRestoreWholeWorkspace) {
          workspace.initialInvestment = Number(snap.initialInvestment) || 0;
          workspace.investmentHistory = Array.isArray(snap.investmentHistory) ? snap.investmentHistory : [];
          workspace.accounts = snap.accounts;
          workspace.transactions = sortTransactionsChronologicalDesc(snapTxns);
          snapTxns.forEach((t: any) => {
            if (t?.id) {
              existingIds.add(t.id);
              restoredIds.add(t.id);
            }
          });
          restoredCount += snapTxns.length || (workspace.initialInvestment > 0 ? 1 : 0);
        } else {
          // Ensure any missing custom accounts from the reset snapshot are restored with 0 initial before applying txns
          if (Array.isArray(snap.accounts)) {
            for (const sAcc of snap.accounts) {
              if (sAcc && sAcc.id && !workspace.accounts.some((a: any) => a.id === sAcc.id)) {
                workspace.accounts.push({ ...sAcc, currentBalance: Number(sAcc.initialBalance) || 0 });
              }
            }
          }
          if (snapTxns.length > 0) {
            for (const t of snapTxns) {
              if (t && t.id && !existingIds.has(t.id)) {
                workspace.transactions.push(t);
                existingIds.add(t.id);
                restoredIds.add(t.id);
                applyTxnToAccounts(t);
                restoredCount += 1;
              }
            }
          } else if ((snap.initialInvestment || 0) > 0 && (workspace.initialInvestment || 0) === 0) {
            workspace.initialInvestment = Number(snap.initialInvestment) || 0;
            workspace.investmentHistory = Array.isArray(snap.investmentHistory) ? snap.investmentHistory : [];
            restoredCount += 1;
          }
        }
      }

      workspace.quickRestoreResetSnapshots = allSnapshots.filter(
        (s: any) => s && !consumedSnapIds.has(s.id) && new Date(s.savedAt || 0).getTime() >= retentionCutoffMs
      );
    }

    // Step 2: Restore ALL individually deleted transactions from the last `days` days (retaining unconsumed older ones up to 30 days)
    const deletedPool = Array.isArray(workspace.quickRestoreTxns) ? workspace.quickRestoreTxns : [];
    const remainingPool: any[] = [];
    for (const item of deletedPool) {
      const deletedMs = item ? new Date(item.deletedAt || 0).getTime() : 0;
      const isInWindow = item && deletedMs >= cutoffMs;
      if (isInWindow && !existingIds.has(item.id)) {
        const { deletedAt: _ignored, ...cleanTxn } = item;
        workspace.transactions.push(cleanTxn);
        existingIds.add(cleanTxn.id);
        restoredIds.add(cleanTxn.id);
        applyTxnToAccounts(cleanTxn);
        restoredCount += 1;
      } else if (isInWindow && existingIds.has(item.id)) {
        // Already present — make sure tombstone is cleared
        restoredIds.add(item.id);
      } else if (item && deletedMs >= retentionCutoffMs) {
        remainingPool.push(item);
      }
    }

    if (restoredCount === 0) {
      return res.status(404).json({
        error: `গত ${bnDays} দিন (${days * 24} ঘণ্টা)-এর মধ্যে ডিলিট বা রিসেট করা কোনো ডাটা রিস্টোর করার জন্য পাওয়া যায়নি।`
      });
    }

    const nowIso = new Date().toISOString();
    workspace.quickRestoreTxns = remainingPool;
    if (Array.isArray(workspace.deletedTransactionIds) && restoredIds.size > 0) {
      workspace.deletedTransactionIds = workspace.deletedTransactionIds.filter((id: string) => !restoredIds.has(id));
    }
    if (!workspace.restoredTransactionTombstones || typeof workspace.restoredTransactionTombstones !== 'object') {
      workspace.restoredTransactionTombstones = {};
    }
    if (!workspace.deletedTransactionTombstones || typeof workspace.deletedTransactionTombstones !== 'object') {
      workspace.deletedTransactionTombstones = {};
    }
    restoredIds.forEach((rid) => {
      workspace.restoredTransactionTombstones[rid] = nowIso;
      delete workspace.deletedTransactionTombstones[rid];
    });

    workspace.transactions = sortTransactionsChronologicalDesc(workspace.transactions);
    workspace.resetAt = '';
    workspace.restoredAt = nowIso;
    workspace.lastUpdated = nowIso;

    recordActivityLog(store, {
      ownerId,
      category: 'system',
      action: `কুইক রিস্টোর (${bnDays} দিন)`,
      summary: `গত ${bnDays} দিনের ডিলিট/রিসেট হওয়া ${restoredCount}টি ডাটা সম্পূর্ণ রিস্টোর করা হয়েছে।`,
      actor: user,
      roleCtx,
      changes: [{ field: 'রিস্টোরকৃত আইটেম', to: `${restoredCount}টি` }]
    });

    markDirtyTransactionIds(Array.from(restoredIds));
    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({
      success: true,
      days,
      restoredCount,
      message: `গত ${bnDays} দিনের ${restoredCount}টি ডাটা সফলভাবে সম্পূর্ণ রিস্টোর হয়েছে!`,
      data: getWorkspacePayload(store, ownerId, user.id, req)
    });
  } catch (err) {
    return res.status(500).json({ error: 'কুইক রিস্টোর করতে সমস্যা হয়েছে' });
  }
});

// 9c. Super Admin User Backup Restore Endpoint
app.post('/api/users/restore', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const currentUser = store.users.find((u: any) => u.id === userId);
    if (!currentUser) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { roleLevel } = getNormalizedUserRole(currentUser);
    if (roleLevel !== 3) {
      return res.status(403).json({ error: 'শুধুমাত্র প্রধান অ্যাডমিন ইউজার ব্যাকআপ রিস্টোর করতে পারবেন।' });
    }

    const { cachedUsers } = req.body;
    if (!Array.isArray(cachedUsers) || cachedUsers.length === 0) {
      return res.status(400).json({ error: 'সঠিক ইউজার ব্যাকআপ ফাইল প্রদান করুন।' });
    }

    let restoredUsersCount = 0;
    const nowIso = new Date().toISOString();
    const deletedSet = new Set(Array.isArray(store.deletedUserIds) ? store.deletedUserIds : []);

    for (const u of cachedUsers) {
      if (!u || !u.id || !u.username) continue;
      if (u.username.toLowerCase() === 'bashar' || u.id === DEFAULT_OWNER_ID) continue;
      deletedSet.delete(u.id);
      const { role, roleLevel: normLvl } = getNormalizedUserRole(u);
      const existingIdx = store.users.findIndex((ex: any) => ex.id === u.id || ex.username.toLowerCase() === u.username.toLowerCase());
      const cleanUser = {
        ...u,
        role,
        roleLevel: normLvl,
        ownerId: role === 'owner' ? u.id : (u.ownerId || currentUser.id),
        status: u.status || 'active',
        updatedAt: nowIso
      };
      if (existingIdx === -1) {
        store.users.push(cleanUser);
      } else {
        store.users[existingIdx] = { ...store.users[existingIdx], ...cleanUser };
      }
      if (role === 'owner' && !store.workspaces[cleanUser.id]) {
        store.workspaces[cleanUser.id] = createDefaultWorkspace(cleanUser.id);
      }
      restoredUsersCount++;
    }

    store.deletedUserIds = Array.from(deletedSet);
    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    const payload = getWorkspacePayload(store, currentUser.id, currentUser.id);
    return res.json({
      success: true,
      restoredUsersCount,
      message: `${restoredUsersCount}টি ইউজার অ্যাকাউন্ট সফলভাবে রিস্টোর করা হয়েছে!`,
      users: payload.users,
      data: payload
    });
  } catch (err) {
    return res.status(500).json({ error: 'ইউজার ব্যাকআপ রিস্টোর করতে সমস্যা হয়েছে' });
  }
});

// Keep /api/sync-restore strictly disabled unless explicitAdminRestore=true is sent by an Admin
app.post('/api/sync-restore', async (req, res) => {
  try {
    const store = readStore();
    const { userId, cachedWorkspace, explicitAdminRestore } = req.body;
    if (!userId) return res.status(400).json({ error: 'User ID required' });

    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'User not recognized' });

    const { ownerId, user } = resolved;
    const isAdmin = getNormalizedUserRole(user).roleLevel >= 2;

    // Never auto-restore! Only allow if explicitly requested by Admin
    if (!explicitAdminRestore || !isAdmin || !cachedWorkspace) {
      return res.json({
        success: true,
        restored: false,
        data: getWorkspacePayload(store, ownerId, user.id)
      });
    }

    const nowIso = new Date().toISOString();
    const txnsList = Array.isArray(cachedWorkspace.transactions) ? sortTransactionsChronologicalDesc(cachedWorkspace.transactions) : [];
    const restoredTombstones: Record<string, string> = { ...(store.workspaces[ownerId]?.restoredTransactionTombstones || {}) };
    const deletedTombstones: Record<string, string> = { ...(store.workspaces[ownerId]?.deletedTransactionTombstones || {}) };
    for (const t of txnsList) {
      if (t?.id) {
        restoredTombstones[t.id] = nowIso;
        delete deletedTombstones[t.id];
      }
    }
    store.workspaces[ownerId] = {
      ...store.workspaces[ownerId],
      initialInvestment: Number(cachedWorkspace.initialInvestment) || 0,
      investmentHistory: Array.isArray(cachedWorkspace.investmentHistory) ? cachedWorkspace.investmentHistory : [],
      accounts: Array.isArray(cachedWorkspace.accounts) && cachedWorkspace.accounts.length > 0 ? cachedWorkspace.accounts : store.workspaces[ownerId].accounts,
      transactions: txnsList,
      deletedTransactionIds: Object.keys(deletedTombstones),
      deletedTransactionTombstones: deletedTombstones,
      restoredTransactionTombstones: restoredTombstones,
      resetAt: '',
      restoredAt: nowIso,
      lastUpdated: nowIso
    };

    markDirtyTransactionIds(txnsList.map((t: any) => t?.id));
    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({
      success: true,
      restored: true,
      data: getWorkspacePayload(store, ownerId, user.id)
    });
  } catch (err) {
    return res.status(500).json({ error: 'Sync failed' });
  }
});

// 10. Reset Workspace to 0 (Strictly gated ONLY to Main Super Admin bashar / Role 3 — never auto-restores)
app.post('/api/reset', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    // Strict Gating: Requirement 2: Only bashar / Role 3 (and not in preview mode) can use reset
    const roleCtx = resolveEffectiveRole(resolved.user, req, store);
    if (roleCtx.effectiveRoleLevel !== 3) {
      return res.status(403).json({ 
        error: 'শুধুমাত্র প্রধান অ্যাডমিন (মোঃ আবুল বাসার নয়ন) এই সমস্ত হিসাব রিসেট অপশনটি ব্যবহার করতে পারবেন।' 
      });
    }

    const { ownerId } = resolved;
    const prevWs = store.workspaces[ownerId];
    const existingLogo = prevWs?.customLogoUrl || '';
    const nowIso = new Date().toISOString();
    const retentionCutoff = Date.now() - ARCHIVE_RETENTION_MS;

    // Preserve 30-day Quick Restore buffer inside workspace so explicit Admin/Super Admin 1, 2, and 3-day restore work reliably
    const prevQuickTxns = Array.isArray(prevWs?.quickRestoreTxns)
      ? prevWs.quickRestoreTxns.filter((item: any) => item && new Date(item.deletedAt || 0).getTime() >= retentionCutoff)
      : [];
    const prevSnapshots = Array.isArray(prevWs?.quickRestoreResetSnapshots)
      ? prevWs.quickRestoreResetSnapshots.filter((s: any) => s && new Date(s.savedAt || 0).getTime() >= retentionCutoff)
      : [];

    if (prevWs && ((prevWs.transactions && prevWs.transactions.length > 0) || (prevWs.initialInvestment || 0) > 0)) {
      prevSnapshots.push({
        id: `rst_${Date.now()}`,
        savedAt: nowIso,
        initialInvestment: prevWs.initialInvestment || 0,
        investmentHistory: Array.isArray(prevWs.investmentHistory) ? prevWs.investmentHistory : [],
        accounts: Array.isArray(prevWs.accounts) ? prevWs.accounts : [],
        transactions: Array.isArray(prevWs.transactions) ? prevWs.transactions : []
      });
    }

    // Preserve all deletion tombstones AND stamp tombstones on every cleared transaction so reset items can NEVER auto-resurrect
    const deletedTombstones: Record<string, string> = { ...(prevWs?.deletedTransactionTombstones || {}) };
    const restoredTombstones: Record<string, string> = { ...(prevWs?.restoredTransactionTombstones || {}) };
    const deletedIdSet = new Set<string>(Array.isArray(prevWs?.deletedTransactionIds) ? prevWs.deletedTransactionIds : []);
    if (Array.isArray(prevWs?.transactions)) {
      for (const t of prevWs.transactions) {
        if (t?.id) {
          deletedTombstones[t.id] = nowIso;
          deletedIdSet.add(t.id);
          delete restoredTombstones[t.id];
        }
      }
    }

    const nextWs: any = createDefaultWorkspace(ownerId, existingLogo, false);
    nextWs.deletedTransactionTombstones = deletedTombstones;
    nextWs.restoredTransactionTombstones = restoredTombstones;
    nextWs.deletedTransactionIds = Array.from(deletedIdSet).slice(-10000);
    nextWs.resetAt = nowIso;
    nextWs.lastUpdated = nowIso;
    nextWs.quickRestoreTxns = prevQuickTxns.slice(-2000);
    nextWs.quickRestoreResetSnapshots = prevSnapshots.slice(-25);
    if (prevWs?.smsWebhookSecret) nextWs.smsWebhookSecret = prevWs.smsWebhookSecret;
    if (prevWs?.smsWebhookEnabled !== undefined) nextWs.smsWebhookEnabled = prevWs.smsWebhookEnabled;
    if (prevWs?.smsRecordCashOut !== undefined) nextWs.smsRecordCashOut = prevWs.smsRecordCashOut;
    if (Array.isArray(prevWs?.smsAutoEntryLogs)) nextWs.smsAutoEntryLogs = prevWs.smsAutoEntryLogs.slice(0, 50);
    if (prevWs?.adminCalculatorData) nextWs.adminCalculatorData = prevWs.adminCalculatorData;
    store.workspaces[ownerId] = nextWs;

    recordActivityLog(store, {
      ownerId,
      category: 'system',
      action: 'সমস্ত হিসাব রিসেট (০০)',
      summary: `সমস্ত হিসাব রিসেট করে ০০ ব্যালেন্স করা হয়েছে (${prevWs?.transactions?.length || 0}টি লেনদেন আর্কাইভে সংরক্ষিত)।`,
      actor: resolved.user,
      roleCtx
    });

    markDirtyTransactionIds(Array.isArray(prevWs?.transactions) ? prevWs.transactions.map((t: any) => t?.id) : []);
    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({ success: true, data: getWorkspacePayload(store, ownerId, resolved.user.id, req) });
  } catch (err) {
    return res.status(500).json({ error: 'রিসেট করা যায়নি' });
  }
});

// 10b. Activity Log History Endpoints (Visible to ALL roles; Super Admin audit/switch logs strictly Super Admin ONLY; Deletable STRICTLY by Super Admin ONLY)
app.get('/api/logs', (req, res) => {
  res.setHeader('Cache-Control', 'no-store, no-cache, must-revalidate');
  try {
    const store = getStoreFast();
    const userId = (req.query.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) {
      return res.status(401).json({ error: 'অননুমোদিত অ্যাক্সেস।' });
    }

    const { user, ownerId } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    const allLogs = Array.isArray(store.activityLogs) ? store.activityLogs : [];

    // ONLY real Super Admin operating in normal (non-preview, non-audit) Super Admin mode can see Super Admin audit/preview/switch logs.
    // All other users (and Super Admin while previewing/auditing another role or user) never see superAdminOnly / audit / preview logs.
    const isViewingAsRealSuperAdmin =
      roleCtx.actualRoleLevel === 3 &&
      roleCtx.effectiveRoleLevel === 3 &&
      !roleCtx.isAuditOrPreview;

    const scopedLogs = isViewingAsRealSuperAdmin
      ? allLogs
      : allLogs.filter((l: any) => {
          if (!l) return false;
          if (l.superAdminOnly === true || l.impersonatedBy) return false;
          const roleLbl = String(l.actorRoleLabel || '');
          if (roleLbl.includes('প্রিভিউ') || roleLbl.includes('অডিট')) return false;
          return !l.ownerId || l.ownerId === ownerId;
        });

    return res.json({
      success: true,
      logs: scopedLogs,
      total: scopedLogs.length
    });
  } catch {
    return res.status(500).json({ error: 'লগ হিস্টোরি লোড করা যায়নি' });
  }
});

// Log Super Admin role-switch / account-audit entry (strictly visible to Super Admin ONLY)
app.post('/api/logs/audit-switch', async (req, res) => {
  try {
    const store = readStore();
    const superAdminId =
      (req.headers['x-super-admin-id'] as string) ||
      (req.body?.userId as string) ||
      (req.headers['x-user-id'] as string);
    const superAdmin = store.users.find(
      (u: any) => u && u.id === superAdminId && getNormalizedUserRole(u).roleLevel === 3
    );
    if (!superAdmin) {
      return res.status(403).json({ error: 'শুধুমাত্র সুপার এডমিন অডিট সুইচ লগ তৈরি করতে পারবেন।' });
    }

    const mode = String(req.body?.mode || '').trim().toLowerCase();
    const targetUserId = String(req.body?.targetUserId || '').trim();
    const fromMode = String(req.body?.fromMode || '').trim().toLowerCase();
    const targetUser = targetUserId ? store.users.find((u: any) => u && u.id === targetUserId) : null;

    let action = 'রোল প্রিভিউ সুইচ';
    let summary = '';
    let targetName = '';
    let logOwnerId = superAdmin.id;

    if (mode === 'return_super_admin') {
      action = 'অডিট/প্রিভিউ থেকে প্রত্যাবর্তন';
      const targetDesc = targetUser
        ? `${targetUser.name} (@${targetUser.username})`
        : fromMode === 'admin'
          ? 'এডমিন রোল প্রিভিউ'
          : 'মডারেটর রোল প্রিভিউ';
      summary = `সুপার এডমিন ${superAdmin.name} "${targetDesc}" অডিট/প্রিভিউ শেষ করে মূল সুপার এডমিন প্যানেলে ফিরেছেন।`;
      targetName = targetDesc;
      if (targetUser) {
        logOwnerId = targetUser.role === 'owner' ? targetUser.id : (targetUser.ownerId || superAdmin.id);
      }
    } else if (targetUser) {
      const targetRoleLabel = getNormalizedUserRole(targetUser).roleLevel === 2 ? 'এডমিন' : 'মডারেটর';
      action = 'অ্যাকাউন্ট প্রিভিউ ও অডিট সুইচ';
      summary = `সুপার এডমিন ${superAdmin.name} অডিট/প্রিভিউ করার জন্য ${targetUser.name} (@${targetUser.username}) [${targetRoleLabel}] অ্যাকাউন্টে সুইচ করেছেন।`;
      targetName = `${targetUser.name} (@${targetUser.username})`;
      logOwnerId = targetUser.role === 'owner' ? targetUser.id : (targetUser.ownerId || superAdmin.id);
    } else if (mode === 'admin' || mode === 'moderator') {
      const roleDesc = mode === 'admin' ? 'এডমিন (রোল ২)' : 'মডারেটর (রোল ১)';
      action = 'রোল প্রিভিউ সুইচ';
      summary = `সুপার এডমিন ${superAdmin.name} অডিট ও চেকিংয়ের জন্য ${roleDesc} প্রিভিউ মোডে সুইচ করেছেন।`;
      targetName = roleDesc;
    } else {
      return res.status(400).json({ error: 'সঠিক সুইচ মোড প্রদান করুন।' });
    }

    const entry = recordActivityLog(store, {
      ownerId: logOwnerId,
      category: 'auth',
      action,
      summary,
      actor: superAdmin,
      actorRoleLabel: 'সুপার এডমিন (অডিট/প্রিভিউ)',
      targetName,
      superAdminOnly: true,
      impersonatedBy: superAdmin.id
    });

    const saved = writeStore(store, false);
    // Avoid burning Firestore write quota on preview-switch audit logs (saved locally & synced with next data mutation)
    void saved;

    return res.json({ success: true, log: entry });
  } catch {
    return res.status(500).json({ error: 'অডিট সুইচ লগ সংরক্ষণ করা যায়নি' });
  }
});

const handleDeleteActivityLogs = async (req: express.Request, res: express.Response) => {
  try {
    const store = readStore();
    const userId = (req.body?.userId as string) || (req.query?.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) {
      return res.status(401).json({ error: 'অননুমোদিত ইউজার' });
    }

    const { user } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    // Strict Super Admin ONLY (both real Role 3 and not previewing/auditing as Admin/Moderator/User)
    if (roleCtx.actualRoleLevel !== 3 || roleCtx.effectiveRoleLevel !== 3 || roleCtx.isAuditOrPreview) {
      return res.status(403).json({
        error: 'শুধুমাত্র সুপার এডমিন লগ হিস্টোরি ডিলিট করতে পারবেন।'
      });
    }

    const { logIds, clearAll } = req.body || {};
    if (clearAll === true) {
      store.logsClearedBefore = new Date().toISOString();
      store.activityLogs = [];
      store.deletedLogIds = [];
    } else if (Array.isArray(logIds) && logIds.length > 0) {
      const delSet = new Set(logIds.map((id: any) => String(id)));
      store.deletedLogIds = Array.from(
        new Set([...(Array.isArray(store.deletedLogIds) ? store.deletedLogIds : []), ...delSet])
      ).slice(-2000);
      store.activityLogs = (Array.isArray(store.activityLogs) ? store.activityLogs : []).filter(
        (l: any) => l && !delSet.has(l.id)
      );
    } else {
      return res.status(400).json({ error: 'মুছে ফেলার জন্য লগ নির্বাচন করুন।' });
    }

    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);

    return res.json({
      success: true,
      message: clearAll ? 'সমস্ত লগ হিস্টোরি স্থায়ীভাবে মুছে ফেলা হয়েছে।' : 'নির্বাচিত লগ স্থায়ীভাবে মুছে ফেলা হয়েছে।',
      logs: saved.activityLogs || []
    });
  } catch {
    return res.status(500).json({ error: 'লগ মুছতে সমস্যা হয়েছে' });
  }
};

app.delete('/api/logs', handleDeleteActivityLogs);
app.post('/api/logs/delete', handleDeleteActivityLogs);

// 10. Cloud Database Status & Manual Sync Endpoints
app.get('/api/cloud-status', (_req, res) => {
  res.json({
    connected: firestoreDb !== null,
    status: cloudSyncStatus,
    quotaExceeded: cloudQuotaExceeded,
    pendingCloudSync,
    lastSynced: lastCloudSyncTime,
    lastError: lastCloudErrorMsg || undefined,
    provider: 'Google Cloud Firestore',
    databaseId: firestoreConfig?.firestoreDatabaseId || 'default',
    projectId: firestoreConfig?.projectId || 'qualified-citron-r078j',
    permanentStorage: true,
    message: !firestoreDb
      ? 'ক্লাউড সংযোগ ত্রুটি'
      : cloudQuotaExceeded
        ? 'Google Cloud Firestore দৈনিক ফ্রি Write Quota পূর্ণ হয়েছে — ডাটা লোকাল সার্ভারে সুরক্ষিত আছে এবং কোটা রিসেট হলে সিঙ্ক হবে।'
        : pendingCloudSync
          ? 'ক্লাউড সিঙ্ক অপেক্ষমান রয়েছে (লোকাল সার্ভারে ডাটা সুরক্ষিত)।'
          : '১০০% চিরস্থায়ী ক্লাউড ডাটাবেজ সক্রিয়'
  });
});

app.post('/api/cloud-sync', async (req, res) => {
  try {
    const store = readStore();
    const currentUserId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    cloudWriteCooldownUntilMs = 0;
    await Promise.race([
      pushToFirestore(store),
      new Promise<void>((resolve) => setTimeout(resolve, 7500))
    ]);

    if (!cloudQuotaExceeded && (cloudSyncStatus === 'error' || pendingCloudSync)) {
      await probeFirestoreQuotaExceeded(true);
    }

    const latestStore = readStore();
    let payload = null;
    if (currentUserId) {
      const resolved = resolveUserAndWorkspace(latestStore, currentUserId);
      if (resolved) {
        payload = getWorkspacePayload(latestStore, resolved.ownerId, currentUserId, req);
      }
    }

    if (cloudQuotaExceeded) {
      return res.json({
        success: false,
        quotaExceeded: true,
        status: cloudSyncStatus,
        pendingCloudSync,
        message: 'Google Cloud Firestore-এর আজকের ফ্রি Write Quota শেষ হয়ে গেছে (RESOURCE_EXHAUSTED)। নতুন কোটা চালু হলে বা Blaze প্ল্যানে আপগ্রেড করলে ক্লাউডে সিঙ্ক হবে।',
        lastSynced: lastCloudSyncTime,
        data: payload
      });
    }

    return res.json({
      success: cloudSyncStatus !== 'error',
      quotaExceeded: false,
      status: cloudSyncStatus,
      pendingCloudSync,
      message: cloudSyncStatus === 'error'
        ? 'ক্লাউড সিঙ্ক সাময়িকভাবে ব্যর্থ হয়েছে; লোকালে ডাটা সুরক্ষিত আছে।'
        : 'ক্লাউড ফায়ারস্টোর ডাটাবেজের সাথে সফলভাবে সিঙ্ক সম্পন্ন হয়েছে!',
      lastSynced: lastCloudSyncTime,
      data: payload
    });
  } catch (err) {
    return res.status(500).json({ error: 'ক্লাউড সিঙ্ক করতে সমস্যা হয়েছে' });
  }
});

// 11. Real-Time Phone SMS Auto-Entry Webhook Config, Tester & Receiver (bKash, Nagad, Rocket, Banks)
function ensureSmsWebhookConfig(workspace: any): boolean {
  let changed = false;
  if (!workspace.smsWebhookSecret) {
    workspace.smsWebhookSecret = crypto.randomBytes(18).toString('hex');
    changed = true;
  }
  if (workspace.smsWebhookEnabled === undefined) {
    workspace.smsWebhookEnabled = true;
    changed = true;
  }
  if (workspace.smsRecordCashOut === undefined) {
    workspace.smsRecordCashOut = false;
    changed = true;
  }
  if (!Array.isArray(workspace.smsAutoEntryLogs)) {
    workspace.smsAutoEntryLogs = [];
  }
  return changed;
}

function getCloudSmsWebhookUrl(secret?: string): string {
  if (!secret || !firestoreConfig?.projectId || !firestoreConfig?.apiKey) return '';
  const dbId = firestoreConfig.firestoreDatabaseId || '(default)';
  return `https://firestore.googleapis.com/v1/projects/${encodeURIComponent(firestoreConfig.projectId)}/databases/${encodeURIComponent(dbId)}/documents/sms_inbox_${encodeURIComponent(secret)}?key=${encodeURIComponent(firestoreConfig.apiKey)}`;
}

// Active Firestore Cloud SMS inbox pollers keyed by ownerId (avoids long-lived Node gRPC Listen streams)
const smsInboxUnsubscribers = new Map<string, { secret: string; unsubscribe: () => void }>();
const processingSmsDocPaths = new Set<string>();
const activeSmsDrainPromises = new Map<string, Promise<number>>();
const lastSmsDrainAt = new Map<string, number>();
const workspaceSmsMutexChains = new Map<string, Promise<any>>();
const SMS_INBOX_POLL_INTERVAL_MS = 8000;
const SMS_INBOX_MAX_BACKOFF_MS = 30000;

function withWorkspaceSmsLock<T>(ownerId: string, fn: () => Promise<T>): Promise<T> {
  const prev = workspaceSmsMutexChains.get(ownerId) || Promise.resolve();
  const next = prev.catch(() => {}).then(() => fn());
  const tail = next.then(() => undefined, () => undefined);
  workspaceSmsMutexChains.set(ownerId, tail);
  tail.finally(() => {
    if (workspaceSmsMutexChains.get(ownerId) === tail) {
      workspaceSmsMutexChains.delete(ownerId);
    }
  });
  return next;
}

async function drainCloudSmsInboxForWorkspace(ownerId: string, secret: string): Promise<number> {
  if (!firestoreDb || !secret) return 0;
  const existing = activeSmsDrainPromises.get(ownerId);
  if (existing) return existing;

  const task = (async () => {
    let processedCount = 0;
    try {
      const colRef = collection(firestoreDb!, `sms_inbox_${secret}`);
      const snapshot = await getDocs(colRef);
      lastSmsDrainAt.set(ownerId, Date.now());

      for (const docSnap of snapshot.docs) {
        const docPath = docSnap.ref.path;
        if (processingSmsDocPaths.has(docPath)) continue;
        processingSmsDocPaths.add(docPath);

        try {
          const payload = docSnap.data() || {};
          const rawMessage = String(
            payload.message ??
            payload.text ??
            payload.body ??
            payload.sms ??
            payload.content ??
            payload.msg ??
            ''
          ).trim();

          const senderHint = String(
            payload.sender ??
            payload.from ??
            payload.phone ??
            payload.address ??
            ''
          ).trim();

          if (rawMessage) {
            await withWorkspaceSmsLock(ownerId, async () => {
              const latestStore = readStore();
              const latestWs = latestStore.workspaces?.[ownerId];
              if (latestWs && latestWs.smsWebhookSecret === secret && latestWs.smsWebhookEnabled !== false) {
                await processIncomingSmsForWorkspace(latestStore, ownerId, latestWs, rawMessage, senderHint, false);
                processedCount += 1;
              }
            });
          }

          await deleteDoc(docSnap.ref).catch(() => {});
        } catch (err) {
          console.error('[Cloud SMS Bridge] Error processing inbox doc:', err);
        } finally {
          setTimeout(() => processingSmsDocPaths.delete(docPath), 30000);
        }
      }
    } finally {
      activeSmsDrainPromises.delete(ownerId);
    }
    return processedCount;
  })();

  activeSmsDrainPromises.set(ownerId, task);
  return task;
}

function syncSmsInboxListeners() {
  if (!firestoreDb) return;
  try {
    const store = getStoreFast();
    const activeEntries = new Map<string, string>();

    Object.entries(store.workspaces || {}).forEach(([ownerId, ws]: [string, any]) => {
      if (ws && ws.smsWebhookSecret && ws.smsWebhookEnabled !== false) {
        activeEntries.set(ownerId, String(ws.smsWebhookSecret));
      }
    });

    // Stop stale or disabled pollers
    for (const [ownerId, entry] of smsInboxUnsubscribers.entries()) {
      const targetSecret = activeEntries.get(ownerId);
      if (!targetSecret || targetSecret !== entry.secret) {
        try { entry.unsubscribe(); } catch {}
        smsInboxUnsubscribers.delete(ownerId);
      }
    }

    // Start missing pollers using short-lived getDocs requests (prevents gRPC Listen RST_STREAM code 2 drops)
    for (const [ownerId, secret] of activeEntries.entries()) {
      if (smsInboxUnsubscribers.has(ownerId)) continue;
      let stopped = false;
      let timer: ReturnType<typeof setTimeout> | null = null;
      let consecutiveErrors = 0;

      const scheduleNext = (delayMs: number) => {
        if (stopped) return;
        timer = setTimeout(() => {
          void pollOnce();
        }, delayMs);
      };

      const pollOnce = async () => {
        if (stopped || !firestoreDb) return;
        try {
          await drainCloudSmsInboxForWorkspace(ownerId, secret);
          if (stopped) return;
          consecutiveErrors = 0;
          scheduleNext(SMS_INBOX_POLL_INTERVAL_MS);
        } catch (err: any) {
          if (stopped) return;
          consecutiveErrors += 1;
          const backoffMs = Math.min(SMS_INBOX_MAX_BACKOFF_MS, SMS_INBOX_POLL_INTERVAL_MS * Math.pow(2, Math.min(consecutiveErrors, 3)));
          if (consecutiveErrors === 1 || consecutiveErrors % 5 === 0) {
            console.warn(`[Cloud SMS Bridge] Poll retry scheduled for ${ownerId} in ${backoffMs}ms:`, err?.code || err?.message || err);
          }
          scheduleNext(backoffMs);
        }
      };

      const unsubscribe = () => {
        stopped = true;
        if (timer) {
          clearTimeout(timer);
          timer = null;
        }
      };

      smsInboxUnsubscribers.set(ownerId, { secret, unsubscribe });
      void pollOnce();
    }
  } catch (err) {
    console.error('[Cloud SMS Bridge] syncSmsInboxListeners error:', err);
  }
}

app.get('/api/sms-webhook/config', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.query.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { user, workspace } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    if (roleCtx.effectiveRoleLevel < 2) {
      return res.status(403).json({ error: 'শুধুমাত্র অ্যাডমিন অটো SMS সেটিংস দেখতে পারবেন।' });
    }

    const changed = ensureSmsWebhookConfig(workspace);
    if (changed) {
      const saved = writeStore(store, false);
      void pushToFirestore(saved).catch(() => {});
    }
    syncSmsInboxListeners();

      return res.json({
      success: true,
      config: {
        enabled: workspace.smsWebhookEnabled !== false,
        recordCashOut: Boolean(workspace.smsRecordCashOut),
        webhookSecret: workspace.smsWebhookSecret,
        cloudWebhookUrl: getCloudSmsWebhookUrl(workspace.smsWebhookSecret),
        logs: Array.isArray(workspace.smsAutoEntryLogs) ? workspace.smsAutoEntryLogs : [],
        companionApk: getCompanionApkMeta()
      }
    });
  } catch {
    return res.status(500).json({ error: 'অটো SMS সেটিংস লোড করা যায়নি' });
  }
});

app.post('/api/sms-webhook/config', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { user, workspace } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    if (roleCtx.effectiveRoleLevel < 2) {
      return res.status(403).json({ error: 'শুধুমাত্র অ্যাডমিন অটো SMS সেটিংস পরিবর্তন করতে পারবেন।' });
    }

    ensureSmsWebhookConfig(workspace);
    const { enabled, recordCashOut, regenerateSecret, clearLogs, deleteLogId } = req.body;
    if (typeof enabled === 'boolean') workspace.smsWebhookEnabled = enabled;
    if (typeof recordCashOut === 'boolean') workspace.smsRecordCashOut = recordCashOut;
    if (regenerateSecret) {
      workspace.smsWebhookSecret = crypto.randomBytes(18).toString('hex');
    }
    if (clearLogs === true) {
      workspace.smsAutoEntryLogs = [];
    } else if (typeof deleteLogId === 'string' && deleteLogId.trim()) {
      workspace.smsAutoEntryLogs = (Array.isArray(workspace.smsAutoEntryLogs) ? workspace.smsAutoEntryLogs : []).filter(
        (l: any) => l?.id !== deleteLogId.trim()
      );
    }
    workspace.lastUpdated = new Date().toISOString();

    const configChanges: Array<{ field: string; to: string }> = [];
    if (typeof enabled === 'boolean') configChanges.push({ field: 'অটো SMS রিসিভার', to: enabled ? 'চালু' : 'বন্ধ' });
    if (typeof recordCashOut === 'boolean') configChanges.push({ field: 'খরচ SMS এন্ট্রি', to: recordCashOut ? 'চালু' : 'বন্ধ' });
    if (regenerateSecret) configChanges.push({ field: 'টোকেন', to: 'নতুন টোকেন তৈরি' });
    if (clearLogs === true) configChanges.push({ field: 'SMS লগ', to: 'সব ক্লিয়ার' });
    else if (typeof deleteLogId === 'string' && deleteLogId.trim()) configChanges.push({ field: 'SMS লগ', to: '১টি লগ মুছে ফেলা হয়েছে' });

    recordActivityLog(store, {
      ownerId: resolved.ownerId,
      category: 'sms',
      action: 'অটো SMS সেটিংস পরিবর্তন',
      summary: `${user.name} (@${user.username}) অটো SMS সেটিংস হালনাগাদ করেছেন।`,
      actor: user,
      targetName: 'অটো SMS কনফিগ',
      roleCtx,
      changes: configChanges
    });

    const saved = writeStore(store, false);
    await persistCriticalToFirestore(saved);
    syncSmsInboxListeners();

    return res.json({
      success: true,
      message: clearLogs
        ? 'সব অটো এন্ট্রি লগ ক্লিয়ার করা হয়েছে'
        : deleteLogId
          ? 'লগটি মুছে ফেলা হয়েছে'
          : regenerateSecret
            ? 'নতুন সিক্রেট টোকেন তৈরি করা হয়েছে'
            : 'অটো SMS সেটিংস সংরক্ষিত হয়েছে',
      config: {
        enabled: workspace.smsWebhookEnabled !== false,
        recordCashOut: Boolean(workspace.smsRecordCashOut),
        webhookSecret: workspace.smsWebhookSecret,
        cloudWebhookUrl: getCloudSmsWebhookUrl(workspace.smsWebhookSecret),
        logs: Array.isArray(workspace.smsAutoEntryLogs) ? workspace.smsAutoEntryLogs : [],
        companionApk: getCompanionApkMeta()
      }
    });
  } catch {
    return res.status(500).json({ error: 'অটো SMS সেটিংস সেভ করা যায়নি' });
  }
});

const CRC32_TABLE = (() => {
  const table = new Uint32Array(256);
  for (let i = 0; i < 256; i++) {
    let c = i;
    for (let j = 0; j < 8; j++) {
      c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
    }
    table[i] = c >>> 0;
  }
  return table;
})();

function computeCrc32(buf: Buffer): number {
  let crc = 0xffffffff;
  for (let i = 0; i < buf.length; i++) {
    crc = CRC32_TABLE[(crc ^ buf[i]) & 0xff] ^ (crc >>> 8);
  }
  return (crc ^ 0xffffffff) >>> 0;
}

function buildZipArchive(entries: Array<{ path: string; data: Buffer }>): Buffer {
  const localParts: Buffer[] = [];
  const centralParts: Buffer[] = [];
  let offset = 0;

  for (const entry of entries) {
    const nameBuf = Buffer.from(entry.path.replace(/\\/g, '/'), 'utf8');
    const dataBuf = entry.data;
    const crc = computeCrc32(dataBuf);

    const localHeader = Buffer.alloc(30);
    localHeader.writeUInt32LE(0x04034b50, 0);
    localHeader.writeUInt16LE(20, 4);
    localHeader.writeUInt16LE(0x0800, 6);
    localHeader.writeUInt16LE(0, 8);
    localHeader.writeUInt16LE(0, 10);
    localHeader.writeUInt16LE(0x5421, 12);
    localHeader.writeUInt32LE(crc, 14);
    localHeader.writeUInt32LE(dataBuf.length, 18);
    localHeader.writeUInt32LE(dataBuf.length, 22);
    localHeader.writeUInt16LE(nameBuf.length, 26);
    localHeader.writeUInt16LE(0, 28);

    localParts.push(localHeader, nameBuf, dataBuf);

    const centralHeader = Buffer.alloc(46);
    centralHeader.writeUInt32LE(0x02014b50, 0);
    centralHeader.writeUInt16LE(20, 4);
    centralHeader.writeUInt16LE(20, 6);
    centralHeader.writeUInt16LE(0x0800, 8);
    centralHeader.writeUInt16LE(0, 10);
    centralHeader.writeUInt16LE(0, 12);
    centralHeader.writeUInt16LE(0x5421, 14);
    centralHeader.writeUInt32LE(crc, 16);
    centralHeader.writeUInt32LE(dataBuf.length, 20);
    centralHeader.writeUInt32LE(dataBuf.length, 24);
    centralHeader.writeUInt16LE(nameBuf.length, 28);
    centralHeader.writeUInt16LE(0, 30);
    centralHeader.writeUInt16LE(0, 32);
    centralHeader.writeUInt16LE(0, 34);
    centralHeader.writeUInt16LE(0, 36);
    centralHeader.writeUInt32LE(0, 38);
    centralHeader.writeUInt32LE(offset, 42);

    centralParts.push(centralHeader, nameBuf);
    offset += 30 + nameBuf.length + dataBuf.length;
  }

  const centralSize = centralParts.reduce((s, b) => s + b.length, 0);
  const eocd = Buffer.alloc(22);
  eocd.writeUInt32LE(0x06054b50, 0);
  eocd.writeUInt16LE(0, 4);
  eocd.writeUInt16LE(0, 6);
  eocd.writeUInt16LE(entries.length, 8);
  eocd.writeUInt16LE(entries.length, 10);
  eocd.writeUInt32LE(centralSize, 12);
  eocd.writeUInt32LE(offset, 16);
  eocd.writeUInt16LE(0, 20);

  return Buffer.concat([...localParts, ...centralParts, eocd]);
}

function collectDirectoryFiles(dir: string, prefix: string): Array<{ path: string; data: Buffer }> {
  const results: Array<{ path: string; data: Buffer }> = [];
  if (!fs.existsSync(dir)) return results;
  for (const item of fs.readdirSync(dir, { withFileTypes: true })) {
    const fullPath = path.join(dir, item.name);
    const zipPath = `${prefix}/${item.name}`;
    if (item.isDirectory()) {
      if (item.name === 'build' || item.name === '.gradle' || item.name === '.idea') continue;
      results.push(...collectDirectoryFiles(fullPath, zipPath));
    } else if (item.isFile()) {
      results.push({ path: zipPath, data: fs.readFileSync(fullPath) });
    }
  }
  return results;
}

function escapeKotlinStringLiteral(val: string): string {
  return String(val || '')
    .replace(/\\/g, '\\\\')
    .replace(/"/g, '\\"')
    .replace(/\$/g, '\\$');
}

function getCompanionApkMeta() {
  try {
    if (!fs.existsSync(COMPANION_APK_FILE)) {
      return { available: false, fileName: '', sizeBytes: 0 };
    }
    const stat = fs.statSync(COMPANION_APK_FILE);
    let meta: any = {};
    if (fs.existsSync(COMPANION_APK_META_FILE)) {
      try {
        meta = JSON.parse(fs.readFileSync(COMPANION_APK_META_FILE, 'utf8'));
      } catch {
        meta = {};
      }
    }
    return {
      available: true,
      fileName: String(meta.fileName || 'HishabKhata_Bridge.apk'),
      sizeBytes: stat.size,
      versionLabel: String(meta.versionLabel || 'v3.1.0'),
      uploadedAt: String(meta.uploadedAt || stat.mtime.toISOString()),
      uploadedByName: String(meta.uploadedByName || '')
    };
  } catch {
    return { available: false, fileName: '', sizeBytes: 0 };
  }
}

app.post(
  '/api/sms-webhook/apk',
  express.raw({ type: ['application/vnd.android.package-archive', 'application/octet-stream'], limit: '45mb' }),
  async (req, res) => {
    try {
      const store = readStore();
      const userId = (req.query.userId as string) || (req.headers['x-user-id'] as string);
      const resolved = resolveUserAndWorkspace(store, userId);
      if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

      const { user, ownerId } = resolved;
      const roleCtx = resolveEffectiveRole(user, req, store);
      if (roleCtx.effectiveRoleLevel < 3) {
        return res.status(403).json({ error: 'শুধুমাত্র সুপার অ্যাডমিন নিজস্ব APK আপলোড করতে পারবেন।' });
      }

      const buf = req.body;
      if (!Buffer.isBuffer(buf) || buf.length < 1024) {
        return res.status(400).json({ error: 'সঠিক .apk ফাইল নির্বাচন করুন।' });
      }

      // Verify APK (ZIP) magic header PK\x03\x04
      if (buf[0] !== 0x50 || buf[1] !== 0x4b || buf[2] !== 0x03 || buf[3] !== 0x04) {
        return res.status(400).json({ error: 'ফাইলটি সঠিক Android APK ফরম্যাটে নেই।' });
      }

      const rawName = String(req.headers['x-apk-filename'] || '').trim();
      let decodedName = 'HishabKhata_Bridge.apk';
      if (rawName) {
        try {
          decodedName = decodeURIComponent(rawName);
        } catch {
          decodedName = rawName;
        }
      }
      const safeFileName = (decodedName.replace(/[^a-zA-Z0-9._-]+/g, '_').replace(/^_+|_+$/g, '') || 'HishabKhata_Bridge.apk')
        .replace(/(\.apk)?$/i, '.apk');

      const rawVersion = String(req.headers['x-apk-version'] || '').trim();
      let versionLabel = 'v3.1.0';
      if (rawVersion) {
        try {
          versionLabel = decodeURIComponent(rawVersion).slice(0, 30) || 'v3.1.0';
        } catch {
          versionLabel = rawVersion.slice(0, 30) || 'v3.1.0';
        }
      }

      if (!fs.existsSync(DATA_DIR)) {
        fs.mkdirSync(DATA_DIR, { recursive: true });
      }

      const tempApk = `${COMPANION_APK_FILE}.tmp`;
      fs.writeFileSync(tempApk, buf);
      fs.renameSync(tempApk, COMPANION_APK_FILE);

      const meta = {
        fileName: safeFileName,
        sizeBytes: buf.length,
        versionLabel,
        uploadedAt: new Date().toISOString(),
        uploadedByName: user.name || user.username || 'Super Admin'
      };
      fs.writeFileSync(COMPANION_APK_META_FILE, JSON.stringify(meta, null, 2), 'utf8');

      recordActivityLog(store, {
        ownerId,
        category: 'sms',
        action: 'Android APK আপলোড',
        summary: `${user.name} (@${user.username}) সরাসরি ডাউনলোডের জন্য ${safeFileName} (${versionLabel}) আপলোড করেছেন।`,
        actor: user,
        targetName: safeFileName,
        roleCtx,
        changes: [
          { field: 'ফাইল', to: safeFileName },
          { field: 'ভার্সন', to: versionLabel },
          { field: 'সাইজ', to: `${(buf.length / (1024 * 1024)).toFixed(2)} MB` }
        ]
      });
      writeStore(store, false);

      return res.json({
        success: true,
        message: 'আপনার বিল্ড করা APK সফলভাবে সেভ হয়েছে!',
        companionApk: getCompanionApkMeta()
      });
    } catch (err) {
      console.error('[Companion APK Upload] Failed:', err);
      return res.status(500).json({ error: 'APK আপলোড করতে সমস্যা হয়েছে' });
    }
  }
);

app.delete('/api/sms-webhook/apk', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.query.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { user, ownerId } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    if (roleCtx.effectiveRoleLevel < 3) {
      return res.status(403).json({ error: 'শুধুমাত্র সুপার অ্যাডমিন আপলোড করা APK মুছতে পারবেন।' });
    }

    if (fs.existsSync(COMPANION_APK_FILE)) fs.unlinkSync(COMPANION_APK_FILE);
    if (fs.existsSync(COMPANION_APK_META_FILE)) fs.unlinkSync(COMPANION_APK_META_FILE);

    recordActivityLog(store, {
      ownerId,
      category: 'sms',
      action: 'Android APK অপসারণ',
      summary: `${user.name} (@${user.username}) আপলোড করা APK ফাইলটি মুছে দিয়েছেন।`,
      actor: user,
      targetName: 'Android Companion APK',
      roleCtx
    });
    writeStore(store, false);

    return res.json({
      success: true,
      message: 'আপলোড করা APK মুছে ফেলা হয়েছে',
      companionApk: getCompanionApkMeta()
    });
  } catch {
    return res.status(500).json({ error: 'APK মুছতে সমস্যা হয়েছে' });
  }
});

app.get('/api/sms-webhook/apk/download', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.query.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const roleCtx = resolveEffectiveRole(resolved.user, req, store);
    if (roleCtx.effectiveRoleLevel < 2) {
      return res.status(403).json({ error: 'শুধুমাত্র অ্যাডমিন Android অ্যাপ ডাউনলোড করতে পারবেন।' });
    }

    const meta = getCompanionApkMeta();
    if (!meta.available || !fs.existsSync(COMPANION_APK_FILE)) {
      return res.status(404).json({ error: 'এখনো কোনো রেডিমেড APK আপলোড করা হয়নি।' });
    }

    res.setHeader('Content-Type', 'application/vnd.android.package-archive');
    res.setHeader('Content-Disposition', `attachment; filename="${meta.fileName || 'HishabKhata_Bridge.apk'}"`);
    res.setHeader('Cache-Control', 'no-store');
    return res.sendFile(COMPANION_APK_FILE);
  } catch (err) {
    console.error('[Companion APK Download] Failed:', err);
    return res.status(500).json({ error: 'APK ডাউনলোড করা যায়নি' });
  }
});

app.get('/api/sms-webhook/android-companion.zip', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.query.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { user, workspace } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    if (roleCtx.effectiveRoleLevel < 3) {
      return res.status(403).json({ error: 'শুধুমাত্র সুপার অ্যাডমিন Android সোর্স কোড ডাউনলোড করতে পারবেন।' });
    }

    const changed = ensureSmsWebhookConfig(workspace);
    if (changed) {
      const saved = writeStore(store, false);
      void pushToFirestore(saved).catch(() => {});
    }

    const companionDir = path.join(__dirname, 'android-sms-companion');
    if (!fs.existsSync(companionDir)) {
      return res.status(404).json({ error: 'Android companion template not found' });
    }

    const proto = (req.headers['x-forwarded-proto'] as string) || req.protocol || 'https';
    const host = (req.headers['x-forwarded-host'] as string) || req.get('host') || '';
    const appOrigin = (process.env.APP_URL || (host ? `${proto}://${host}` : '')).replace(/\/+$/, '');
    const directUrl = appOrigin && workspace.smsWebhookSecret
      ? `${appOrigin}/api/sms-webhook/receive?token=${encodeURIComponent(workspace.smsWebhookSecret)}`
      : '';
    const cloudUrl = getCloudSmsWebhookUrl(workspace.smsWebhookSecret);

    const primaryUrl = cloudUrl || directUrl;
    const fallbackUrl = cloudUrl ? directUrl : '';

    const files = collectDirectoryFiles(companionDir, 'hishab-khata-android-sms-companion').map((entry) => {
      if (entry.path.endsWith('/DefaultConfig.kt')) {
        const kotlinContent = `package com.hishabkhata.smscompanion\n\nobject DefaultConfig {\n    const val PRIMARY_WEBHOOK_URL = "${escapeKotlinStringLiteral(primaryUrl)}"\n    const val FALLBACK_WEBHOOK_URL = "${escapeKotlinStringLiteral(fallbackUrl)}"\n}\n`;
        return { path: entry.path, data: Buffer.from(kotlinContent, 'utf8') };
      }
      return entry;
    });

    const zipBuffer = buildZipArchive(files);
    res.setHeader('Content-Type', 'application/zip');
    res.setHeader('Content-Disposition', 'attachment; filename="hishab-khata-android-sms-companion.zip"');
    res.setHeader('Cache-Control', 'no-store');
    return res.send(zipBuffer);
  } catch (err) {
    console.error('[Android Companion ZIP] Failed:', err);
    return res.status(500).json({ error: 'Android সোর্স কোড ZIP তৈরি করা যায়নি' });
  }
});

async function processIncomingSmsForWorkspace(
  store: any,
  ownerId: string,
  workspace: any,
  rawMessage: string,
  senderHint: string = '',
  isTest: boolean = false,
  auditRoleCtx?: ReturnType<typeof resolveEffectiveRole>,
  submittedByUser?: any
) {
  const parsed = parseBangladeshiBankingSms(rawMessage, senderHint, Boolean(workspace.smsRecordCashOut));
  const matchedAccount = findMatchingSmsAccount(workspace.accounts, parsed);

  if (parsed.action !== 'record' || !parsed.amount || !parsed.type) {
    const logEntry = {
      id: `sms_${Date.now()}_${Math.random().toString(36).substring(2, 6)}`,
      receivedAt: new Date().toISOString(),
      sender: senderHint,
      rawMessage: rawMessage.slice(0, 300),
      status: 'ignored' as const,
      detectedProvider: parsed.providerLabel,
      note: parsed.reason || 'উপেক্ষিত SMS'
    };
    if (!isTest) {
      if (!Array.isArray(workspace.smsAutoEntryLogs)) workspace.smsAutoEntryLogs = [];
      workspace.smsAutoEntryLogs = [logEntry, ...workspace.smsAutoEntryLogs].slice(0, 50);
      workspace.lastUpdated = new Date().toISOString();
      const saved = writeStore(store, false);
      await persistCriticalToFirestore(saved);
    }
    return { status: 'ignored', parsed, matchedAccountName: matchedAccount?.name || '', logEntry };
  }

  // Duplicate check:
  // 1) Exact TrxID/RRN/Ref match
  // 2) Canonical SMS fingerprint match within 15 minutes (ignores sender prefix, whitespace & Bengali/ASCII digit diffs)
  // 3) Semantic match within 2 minutes for auto-SMS entries without distinct TrxID (e.g. bank app push + SMS alert)
  let canonicalBody = bnToAsciiDigits(rawMessage).replace(/\s+/g, ' ').trim().toLowerCase();
  const cleanSenderLower = bnToAsciiDigits(senderHint || '').replace(/\s+/g, ' ').trim().toLowerCase();
  if (cleanSenderLower) {
    const escapedSender = cleanSenderLower.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
    canonicalBody = canonicalBody.replace(new RegExp(`^${escapedSender}\\s*[:\\-|•]?\\s*`), '').trim();
  }
  canonicalBody = canonicalBody
    .replace(/^(?:bkash|nagad|rocket|upay|cellfin|nexuspay|sonalibank|sonali bank|dbbl|dutch[- ]bangla|ebl|eastern bank|pubali|islami bank|brac bank|city bank|citybank|ucb|prime bank|trust bank|mtb|bank asia)\s*[:\-|•]\s*/i, '')
    .trim();

  const targetAccountId = matchedAccount?.id || `cash_${ownerId}`;
  const normalizedFingerprint = crypto
    .createHash('sha256')
    .update(`${parsed.provider}|${parsed.type}|${parsed.amount}|${canonicalBody}`)
    .digest('hex')
    .slice(0, 16);

  const existingByTrx = parsed.trxId
    ? (workspace.transactions || []).find((t: any) => t.trxId && t.trxId.toLowerCase() === parsed.trxId!.toLowerCase())
    : null;

  const nowMs = Date.now();
  const fifteenMinAgoMs = nowMs - 15 * 60 * 1000;
  const twoMinAgoMs = nowMs - 2 * 60 * 1000;
  const parsedPartyLower = String(parsed.partyPhone || '').trim().toLowerCase();

  const existingRecentDup = (workspace.transactions || []).find((t: any) => {
    if (!t) return false;
    const tCreatedMs = new Date(t.createdAt || 0).getTime();
    if (isNaN(tCreatedMs) || tCreatedMs < fifteenMinAgoMs) return false;

    const tTrx = String(t.trxId || '').trim().toLowerCase();
    const pTrx = String(parsed.trxId || '').trim().toLowerCase();
    // If both transactions carry distinct non-empty TrxIDs, they are separate real transactions
    if (tTrx && pTrx && tTrx !== pTrx) return false;

    if (t.smsFingerprint === normalizedFingerprint) {
      return true;
    }

    if (
      tCreatedMs >= twoMinAgoMs &&
      Boolean(t.smsFingerprint) &&
      (!tTrx || !pTrx) &&
      t.type === parsed.type &&
      Number(t.amount) === Number(parsed.amount) &&
      t.accountId === targetAccountId &&
      String(t.partyPhone || '').trim().toLowerCase() === parsedPartyLower
    ) {
      return true;
    }

    return false;
  });

  if (existingByTrx || existingRecentDup) {
    const logEntry = {
      id: `sms_${Date.now()}_${Math.random().toString(36).substring(2, 6)}`,
      receivedAt: new Date().toISOString(),
      sender: senderHint,
      rawMessage: rawMessage.slice(0, 300),
      status: 'duplicate' as const,
      detectedProvider: parsed.providerLabel,
      detectedType: parsed.type,
      amount: parsed.amount,
      trxId: parsed.trxId,
      accountName: matchedAccount?.name || '',
      note: 'ডুপ্লিকেট TrxID/SMS প্রতিরোধ করা হয়েছে'
    };
    if (!isTest) {
      if (!Array.isArray(workspace.smsAutoEntryLogs)) workspace.smsAutoEntryLogs = [];
      workspace.smsAutoEntryLogs = [logEntry, ...workspace.smsAutoEntryLogs].slice(0, 50);
      workspace.lastUpdated = new Date().toISOString();
      const saved = writeStore(store, false);
      await persistCriticalToFirestore(saved);
    }
    return { status: 'duplicate', parsed, matchedAccountName: matchedAccount?.name || '', logEntry };
  }

  if (isTest) {
    return {
      status: 'preview',
      parsed,
      matchedAccountName: matchedAccount?.name || '',
      created: false
    };
  }

  const wsOwner = (store.users || []).find((u: any) => u && u.id === ownerId);
  const effectiveSubmitter = submittedByUser
    ? ((auditRoleCtx?.isAuditOrPreview && auditRoleCtx.auditorUser) ? auditRoleCtx.auditorUser : submittedByUser)
    : null;
  const nowIso = new Date().toISOString();
  const newTxn = {
    id: `trx_${Date.now()}_${Math.random().toString(36).substring(2, 6)}`,
    ownerId,
    type: parsed.type,
    amount: parsed.amount,
    accountId: matchedAccount?.id || `cash_${ownerId}`,
    partyName: parsed.partyPhone ? `${parsed.providerLabel} (${parsed.partyPhone})` : `${parsed.providerLabel} অটো পেমেন্ট`,
    partyPhone: parsed.partyPhone || '',
    trxId: parsed.trxId || '',
    category: parsed.type === 'cash_in' ? 'অটো SMS পেমেন্ট' : 'অটো SMS খরচ',
    note: `অটো SMS: ${rawMessage.slice(0, 140)}`,
    date: getDhakaTodayYMD(),
    time: getDhakaNowHHmm(),
    smsFingerprint: normalizedFingerprint,
    createdAt: nowIso,
    createdBy: submittedByUser
      ? {
          id: submittedByUser.id,
          name: `${submittedByUser.name} (অটো SMS)`,
          role: auditRoleCtx?.effectiveRole || submittedByUser.role || 'owner'
        }
      : {
          id: 'system_sms',
          name: wsOwner ? `অটো SMS (${wsOwner.name})` : 'অটো SMS সিস্টেম',
          role: 'owner'
        }
  };

  if (matchedAccount) {
    if (parsed.type === 'cash_in') {
      matchedAccount.currentBalance += parsed.amount;
    } else {
      matchedAccount.currentBalance -= parsed.amount;
    }
    matchedAccount.updatedAt = nowIso;
  }

  workspace.transactions = sortTransactionsChronologicalDesc([newTxn, ...(workspace.transactions || [])]);
  const logEntry: any = {
    id: `sms_${Date.now()}_${Math.random().toString(36).substring(2, 6)}`,
    receivedAt: nowIso,
    sender: senderHint,
    rawMessage: rawMessage.slice(0, 300),
    status: 'success' as const,
    detectedProvider: parsed.providerLabel,
    detectedType: parsed.type,
    amount: parsed.amount,
    trxId: parsed.trxId,
    accountName: matchedAccount?.name || '',
    note: submittedByUser ? `হিসাবে যুক্ত হয়েছে (${submittedByUser.name})` : 'হিসাবে অটো যুক্ত হয়েছে'
  };
  if (submittedByUser) {
    logEntry.submittedByName = submittedByUser.name;
    logEntry.submittedByUsername = submittedByUser.username;
  }
  if (!Array.isArray(workspace.smsAutoEntryLogs)) workspace.smsAutoEntryLogs = [];
  workspace.smsAutoEntryLogs = [logEntry, ...workspace.smsAutoEntryLogs].slice(0, 50);
  workspace.lastUpdated = nowIso;

  if (submittedByUser) {
    const actorForSummary = effectiveSubmitter || submittedByUser;
    recordActivityLog(store, {
      ownerId,
      category: 'sms',
      action: `অটো SMS সাবমিট (${parsed.providerLabel})`,
      summary: `${actorForSummary.name} (@${actorForSummary.username}) অটো SMS সাবমিট করে ${matchedAccount?.name || 'অ্যাকাউন্ট'}-এ ৳${parsed.amount} (${parsed.type === 'cash_in' ? 'জমা' : 'খরচ'}) যুক্ত করেছেন।`,
      actor: submittedByUser,
      targetName: matchedAccount?.name || parsed.providerLabel,
      roleCtx: auditRoleCtx,
      changes: [
        { field: 'পরিমাণ', to: `৳${parsed.amount}` },
        ...(parsed.trxId ? [{ field: 'TrxID', to: parsed.trxId }] : [])
      ]
    });
  } else {
    recordActivityLog(store, {
      ownerId,
      category: 'sms',
      action: `অটো SMS লেনদেন (${parsed.providerLabel})`,
      summary: `${wsOwner ? `${wsOwner.name} (@${wsOwner.username})-এর ` : ''}${matchedAccount?.name || 'অ্যাকাউন্ট'}-এ স্বয়ংক্রিয় SMS থেকে ৳${parsed.amount} (${parsed.type === 'cash_in' ? 'জমা' : 'খরচ'}) যুক্ত হয়েছে।`,
      actorName: wsOwner ? `অটো SMS (${wsOwner.name})` : 'অটো SMS সিস্টেম',
      actorUsername: wsOwner?.username || 'auto_sms',
      actorRoleLabel: 'সিস্টেম অটো SMS',
      targetName: matchedAccount?.name || parsed.providerLabel,
      roleCtx: auditRoleCtx,
      changes: [
        { field: 'পরিমাণ', to: `৳${parsed.amount}` },
        ...(parsed.trxId ? [{ field: 'TrxID', to: parsed.trxId }] : [])
      ]
    });
  }

  markDirtyTransactionIds([newTxn.id]);
  const saved = writeStore(store, false);
  await persistCriticalToFirestore(saved);

  return {
    status: 'success',
    created: true,
    transaction: newTxn,
    parsed,
    matchedAccountName: matchedAccount?.name || '',
    logEntry
  };
}

app.post('/api/sms-webhook/test', async (req, res) => {
  try {
    const store = readStore();
    const userId = (req.body.userId as string) || (req.headers['x-user-id'] as string);
    const resolved = resolveUserAndWorkspace(store, userId);
    if (!resolved) return res.status(401).json({ error: 'অননুমোদিত ইউজার' });

    const { user, ownerId, workspace } = resolved;
    const roleCtx = resolveEffectiveRole(user, req, store);
    if (roleCtx.effectiveRoleLevel < 2) {
      return res.status(403).json({ error: 'শুধুমাত্র অ্যাডমিন SMS টেস্ট করতে পারবেন।' });
    }

    ensureSmsWebhookConfig(workspace);
    const { message, sender, commit } = req.body;
    if (!message || !String(message).trim()) {
      return res.status(400).json({ error: 'টেস্ট SMS টেক্সট প্রদান করুন।' });
    }

    const result = commit
      ? await withWorkspaceSmsLock(ownerId, async () => {
          const freshStore = readStore();
          const freshResolved = resolveUserAndWorkspace(freshStore, userId);
          if (!freshResolved) throw new Error('অননুমোদিত ইউজার');
          const freshRoleCtx = resolveEffectiveRole(freshResolved.user, req, freshStore);
          ensureSmsWebhookConfig(freshResolved.workspace);
          const innerRes = await processIncomingSmsForWorkspace(
            freshStore,
            freshResolved.ownerId,
            freshResolved.workspace,
            String(message),
            String(sender || ''),
            false,
            freshRoleCtx,
            freshResolved.user
          );
          return {
            ...innerRes,
            data: getWorkspacePayload(freshStore, freshResolved.ownerId, freshResolved.user.id, req)
          };
        })
      : await processIncomingSmsForWorkspace(
          store,
          ownerId,
          workspace,
          String(message),
          String(sender || ''),
          true,
          roleCtx,
          user
        );

    return res.json({
      success: true,
      ...result
    });
  } catch {
    return res.status(500).json({ error: 'SMS টেস্ট করতে সমস্যা হয়েছে' });
  }
});

const handleIncomingSmsWebhook = async (req: express.Request, res: express.Response) => {
  try {
    const store = readStore();
    const token =
      (req.query.token as string) ||
      (req.headers['x-webhook-token'] as string) ||
      (req.body?.token as string) ||
      (req.body?.secret as string) ||
      '';

    if (!token.trim()) {
      return res.status(401).json({ error: 'Webhook token missing' });
    }

    const matchedEntry = Object.entries(store.workspaces || {}).find(
      ([, ws]: [string, any]) => ws && ws.smsWebhookSecret && ws.smsWebhookSecret === token.trim()
    );

    if (!matchedEntry) {
      return res.status(401).json({ error: 'Invalid webhook token' });
    }

    const [ownerId] = matchedEntry as [string, any];

    const rawMessage = String(
      req.body?.message ??
      req.body?.text ??
      req.body?.body ??
      req.body?.sms ??
      req.body?.msg ??
      req.query?.message ??
      req.query?.text ??
      ''
    ).trim();

    const senderHint = String(
      req.body?.sender ??
      req.body?.from ??
      req.body?.address ??
      req.query?.sender ??
      req.query?.from ??
      ''
    ).trim();

    if (!rawMessage) {
      return res.status(400).json({ error: 'SMS message body is required' });
    }

    const lockedOutcome = await withWorkspaceSmsLock(ownerId, async () => {
      const freshStore = readStore();
      const freshWs = freshStore.workspaces?.[ownerId];
      if (!freshWs || freshWs.smsWebhookSecret !== token.trim()) {
        return { unauthorized: true as const };
      }
      if (freshWs.smsWebhookEnabled === false) {
        return { disabled: true as const };
      }
      const resData = await processIncomingSmsForWorkspace(freshStore, ownerId, freshWs, rawMessage, senderHint, false);
      return { resData };
    });

    if ('unauthorized' in lockedOutcome) {
      return res.status(401).json({ error: 'Invalid webhook token' });
    }
    if ('disabled' in lockedOutcome) {
      return res.status(200).json({ success: true, ignored: true, reason: 'অটো SMS রিসিভার বন্ধ রয়েছে' });
    }
    const result = lockedOutcome.resData;

    return res.json({
      success: true,
      status: result.status,
      created: Boolean(result.created),
      duplicate: result.status === 'duplicate',
      ignored: result.status === 'ignored',
      amount: result.parsed?.amount,
      provider: result.parsed?.providerLabel,
      trxId: result.parsed?.trxId,
      accountName: result.matchedAccountName
    });
  } catch {
    return res.status(500).json({ error: 'Failed to process SMS webhook' });
  }
};

app.post('/api/sms-webhook/receive', handleIncomingSmsWebhook);
app.get('/api/sms-webhook/receive', handleIncomingSmsWebhook);

// ----------------- Vite Integration -----------------

async function startServer() {
  // Hydrate from Cloud Firestore BEFORE accepting requests (with 12s safety timeout) so deleted/reset states never race
  await Promise.race([
    syncFromFirestoreOnBoot().catch(err => {
      console.error('[Cloud Firestore] Initial boot sync warning:', err);
      hasBootHydrated = true;
    }),
    new Promise<void>((resolve) => setTimeout(resolve, 12000))
  ]);

  // Periodic background cloud sync: retry failed writes after cooldown + pull remote multi-instance changes (~20s)
  let isCheckingRemoteSync = false;
  setInterval(async () => {
    if (!firestoreDb) return;
    if (pendingCloudSync) {
      if (Date.now() >= cloudWriteCooldownUntilMs) {
        pushToFirestore(getStoreFast()).catch(() => {});
      }
      return;
    }
    if (isCheckingRemoteSync || activeCloudPushPromise || activeCloudPullPromise) return;
    isCheckingRemoteSync = true;
    try {
      const sysSnap = await withFirestoreTimeout(
        getDoc(doc(firestoreDb, 'system', 'cashbook_store')),
        'periodic_peek',
        FIRESTORE_READ_TIMEOUT_MS
      );
      if (sysSnap.exists()) {
        const remoteUpdated = String(sysSnap.data()?.lastUpdated || '');
        if (remoteUpdated && remoteUpdated !== lastRemoteSystemUpdated) {
          await syncFromFirestoreNow(false);
        }
      }
    } catch {
      // ignore transient network check failures
    } finally {
      isCheckingRemoteSync = false;
    }
  }, 20000);

  // Attach Cloud SMS Inbox Bridge pollers
  syncSmsInboxListeners();

  if (!isProd) {
    const vite = await createViteServer({
      server: { middlewareMode: true },
      appType: 'spa'
    });
    app.use(vite.middlewares);
  } else {
    app.use('/assets', express.static(path.join(__dirname, 'dist', 'assets'), {
      maxAge: '365d',
      immutable: true
    }));
    app.use(express.static(path.join(__dirname, 'dist'), {
      maxAge: '1h',
      setHeaders: (res, filePath) => {
        if (filePath.endsWith('.html')) {
          res.setHeader('Cache-Control', 'no-cache');
        }
      }
    }));
    app.get('*', (_req, res) => {
      res.setHeader('Cache-Control', 'no-cache');
      res.sendFile(path.join(__dirname, 'dist', 'index.html'));
    });
  }

  const server = app.listen(PORT, '0.0.0.0', () => {
    console.log(`Financial Server running at http://0.0.0.0:${PORT}`);
  });

  const gracefulFlush = () => {
    server.close(() => {});
    if (activeCloudPushPromise) {
      Promise.race([activeCloudPushPromise, new Promise<void>(r => setTimeout(r, 3000))])
        .finally(() => process.exit(0));
    } else {
      process.exit(0);
    }
  };
  process.once('SIGTERM', gracefulFlush);
  process.once('SIGINT', gracefulFlush);
}

startServer();
