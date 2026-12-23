import { type ObjectRef, type ResourceEntry, type VersionedObject } from '../../core/src/index.js';
import { type Guarding } from './codec.js';
import type { IntentPlan, NewOutput } from './intent.js';
/**
 * A guarded object that something is done in the name of: its accounts pay, or it grants or revokes.
 * It is only read; its predicate judges by `redeemer`. The module that guards it makes this:
 * `asPerson`, `asTreasury`.
 */
export interface OnBehalf {
    object: ObjectRef;
    redeemer: Uint8Array;
    signers: readonly Uint8Array[];
}
/** Whose accounts pay and who grants: a principal, who signs, or a guarded object. */
export type Party = Uint8Array | OnBehalf;
/** What a plan needs to act for `p`: the principal, who signs, what is read, and what its predicate is given. */
export declare const actFor: (p: Party) => {
    who: Uint8Array<ArrayBufferLike>;
    signers: readonly Uint8Array<ArrayBufferLike>[];
    refs: ObjectRef[];
    judged: {
        redeemer: Uint8Array<ArrayBufferLike>;
    };
} | {
    who: Uint8Array<ArrayBufferLike>;
    signers: Uint8Array<ArrayBufferLike>[];
    refs: never[];
    judged: {
        redeemer?: undefined;
    };
};
/**
 * Money in accounts: balances by principal and resource, kept by the kernel. Payments from one
 * account do not conflict with each other, and nobody picks coins or makes change. Every plan here
 * has a command id of its own, so two equal payments are two payments; pass `commandId` to make a
 * retry the same one.
 */
export interface Payment {
    from: Party;
    to: Uint8Array;
    resourceId: Uint8Array;
    amount: bigint;
    /** Pay by an allowance (a `SpendCap` `from` granted), which `by` holds. */
    allowance?: {
        capability: ObjectRef;
        by: Uint8Array;
    };
    commandId?: Uint8Array;
}
export declare const newCommandId: () => Uint8Array<ArrayBuffer>;
/** An output that adds to an account. Any module can settle into one by it: `{ ...output, toAccount: true }`. */
export declare const credit: (to: Uint8Array, ...resources: ResourceEntry[]) => NewOutput;
/**
 * Whose accounts those of a guarded object are: pay it by `{ to: accountOf(object) }`, without
 * touching the object. Taking money out needs its predicate to accept the withdrawal; the object is
 * only read for that (`Party`). A successor keeps the accounts. When the object ends without one, what is left
 * stays there for good.
 */
export declare const accountOf: (object: Pick<ObjectRef, "objectId">) => Uint8Array<ArrayBufferLike>;
/** From one account to another. */
export declare const pay: (p: Payment) => IntentPlan;
/** Several payments out of one account, all or none. */
export declare function payAll(from: Party, payments: readonly {
    to: Uint8Array;
    resourceId: Uint8Array;
    amount: bigint;
}[], commandId?: Uint8Array<ArrayBuffer>): IntentPlan;
/** From an account into an object `to` owns. */
export declare const payOut: (p: Payment) => IntentPlan;
/** All an object of `from`'s holds, into the account of `to`. */
export declare const deposit: (object: VersionedObject, from: Uint8Array, to?: Uint8Array<ArrayBufferLike>) => IntentPlan;
/**
 * A hold sets an amount aside for `payee` until `expiresMs`. Until then only the payee decides what
 * becomes of it, all or part: `capture` keeps an amount and returns the rest. After that anyone may
 * return all of it to the payer, and nothing else can happen to it. A payee accepts a hold by
 * reading it (`readHold`), not by signing.
 *
 * `reference` (32 bytes) says what the amount is for, such as the digest of an order. No rule reads it
 * and anyone may write any: whoever relies on a hold compares it with what they are owed for, so that
 * one hold does not count for two things.
 */
export interface HoldTerms {
    payer: Uint8Array;
    payee: Uint8Array;
    expiresMs: bigint;
    reference: Uint8Array | null;
}
export declare const HOLD_ERRORS: Readonly<Record<number, string>>;
export declare const HoldDatumTy: import("../../crl-ref/src/index.js").Ty;
export declare const hold: import("../../crl-ref/src/index.js").Program, HOLD_REF: import("../../core/src/index.js").CasRef;
/** The terms of an object that is a hold, or null. The amount is what the object holds. */
export declare function readHold(object: Guarding): HoldTerms | null;
/** Set `amount` of `from`'s account aside for `to`. */
export declare const placeHold: (p: Payment & {
    expiresMs: bigint;
    reference?: Uint8Array;
}) => IntentPlan;
/** The payee keeps `amount` of a hold; the rest returns to the payer. All returns with an amount of 0. */
export declare function capture(object: VersionedObject, t: Omit<HoldTerms, 'reference'>, amount: bigint): IntentPlan;
/** Return an expired hold to its payer. Anyone may. */
export declare const releaseExpired: (object: VersionedObject, t: Omit<HoldTerms, "reference">, by: Uint8Array) => IntentPlan;
