import type { ContentAddressedStore } from '@chronolog/peer-session/kernel';
import { type CasRef, type VersionedObject } from '../../core/src/index.js';
import { type LedgerStateJson } from '../../ledger-program/src/index.js';
/** Which live objects to find. An object must match all that is given; nothing given is all of them. */
export interface ObjectFilter {
    /** Owned by this principal's key. What a contract holds for them is under `guard`. */
    readonly owner?: Uint8Array;
    /** Held by this contract, such as `HOLD_REF`; its terms (`readHold`) say for whom. */
    readonly guard?: CasRef;
    /** Capabilities over what this principal, or this object's account, owns: allowances and powers to act. */
    readonly grantor?: Uint8Array;
}
/**
 * This device's index of the ledger's live objects. It is not part of the ledger's state: it is made
 * from the tables and can be made again at any time. To follow a new state, whether the next one or
 * one that a late fact changed, it reads only what differs between the two trees.
 */
export declare class ObjectIndex {
    private readonly cas;
    private at;
    private objects;
    private by;
    private turn;
    constructor(cas: ContentAddressedStore);
    /** The objects of `state` that match, by id. */
    find(state: LedgerStateJson, filter?: ObjectFilter): Promise<VersionedObject[]>;
    private match;
    private follow;
    /** What differs between two trees, or null when this device no longer holds the older one. */
    private changes;
    private put;
}
