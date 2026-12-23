import { type AccountRecord, type IntentBody, type ProposedObject, type VersionedObject } from '../../core/src/index.js';
import type { LedgerState } from './state.js';
/** The key of a principal's account of a resource. All accounts of one principal share its first half. */
export declare const accountKey: (principal: Uint8Array, resource: Uint8Array) => string;
export declare const isPayment: (o: ProposedObject) => boolean;
/** Whether a predicate decides about an object: when it is consumed, and what leaves its accounts. */
export declare const isGuarded: (o: Pick<VersionedObject, "ownership">) => boolean;
/**
 * An account the transition touches: its balance before, what leaves and enters, and the guarded
 * object it belongs to if the transition reads or consumes that.
 */
export interface Touched {
    owner: Uint8Array;
    resourceId: Uint8Array;
    object: VersionedObject | null;
    balance: bigint;
    takenOut: bigint;
    paidIn: bigint;
}
/** The guarded object that has accounts under a principal, among those the transition reads or consumes. Its predicate answers for that principal. */
export type ObjectOf = (principal: Uint8Array) => VersionedObject | null;
export declare function objectsByPrincipal(loaded: readonly VersionedObject[]): ObjectOf;
/** Every account the transition touches: first each withdrawal's, in order, then the others in the order outputs first pay into them. */
export declare function touchedAccounts(state: LedgerState, b: IntentBody, objectOf: ObjectOf): Touched[];
/** Stage 1: payments carry amounts to a principal and nothing else; withdrawals are sorted, one for each account. */
export declare function checkAccountShapes(b: IntentBody): void;
/**
 * Stage 4: the balances the transition leaves, by account key. Withdrawals come first, from what the
 * accounts held before: a transition cannot spend what it pays in.
 */
export declare function settleAccounts(accounts: readonly Touched[]): Map<string, AccountRecord>;
