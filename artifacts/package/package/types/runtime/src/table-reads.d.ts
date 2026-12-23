import type { ContentAddressedStore } from '@chronolog/peer-session/kernel';
import { type LedgerStateJson } from '../../ledger-program/src/index.js';
/** A `cas:sha256-` reference's hash. */
export declare const bareHash: (ref: string) => string;
/**
 * Entries of a ledger state by their keys (`tableKey`): each of `wanted` is one key, or a whole table
 * when it ends in `/`. Reads through the content store to what is only on disk, as after an app was
 * opened again. (`prollyTablesBackend`, which the kernel needs, sees only what is in memory.)
 */
export declare function readEntries(cas: ContentAddressedStore, state: LedgerStateJson, wanted: readonly string[]): Promise<Record<string, string>>;
