import { type IntentBody, type ResourceDescriptor, type ResourceEntry, type SupplyRecord, type VersionedObject } from '../../core/src/index.js';
import type { LedgerState } from './state.js';
/** The rules a definition meets wherever it comes from, a transition or the genesis. */
export declare function checkDescriptor(d: ResourceDescriptor): void;
export type Definitions = (id: string) => ResourceDescriptor | undefined;
/** Entries are sorted by resource, one each, of the defined kind, and hold something. */
export declare function checkEntries(entries: readonly ResourceEntry[], definitions: Definitions): void;
export interface Conserved {
    supply: Map<string, SupplyRecord>;
    mintedUnits: string[];
}
export declare const unitKey: (resource: Uint8Array, unit: Uint8Array) => string;
/**
 * Stage 4, independent of every predicate: for each fungible resource, consumed plus withdrawn plus
 * minted equals created (payments into accounts included) plus burned; for each unit, the same with every side at most one. Supply follows the
 * deltas and stays within the definition. No unit is ever minted twice.
 */
export declare function checkConservation(state: LedgerState, b: IntentBody, inputs: readonly VersionedObject[], definitions: Definitions): Conserved;
