import { ContentAddressedStore } from '@chronolog/peer-session/kernel';
import { LedgerState, type LedgerTablesBackend } from './state.js';
import type { WitnessNode } from './witness-tables.js';
/**
 * The ledger tables over Chronolog's prolly (`@chronolog/peer-session`, the code the
 * `chronolog:prolly` builtin runs) and a CAS: Node's backing for the kernel, witnesses and tests.
 * A node the store lacks throws `MissingTableNode`, never a host fault of the kernel's.
 */
export declare function prollyTablesBackend(cas?: ContentAddressedStore): LedgerTablesBackend & {
    readonly cas: ContentAddressedStore;
};
/** The nodes `read` reads from `state`'s tables, by hash: with them alone it can be repeated (`witnessTables`). */
export declare function recordReads(state: LedgerState, read: (tables: LedgerState) => void): WitnessNode[];
