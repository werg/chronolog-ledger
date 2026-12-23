import { asRecord, type IntentBody, type ObjectRef, type ResourceEntry, type SignedStatement, type VersionedObject } from '../../core/src/index.js';
import type { OnBehalf } from './accounts.js';
import { type Guarding } from './codec.js';
import { type Term } from './dsl.js';
import { type IntentPlan, type LedgerRef, type NewOutput, type Signer } from './intent.js';
/**
 * Shared money and shared powers. A treasury is spent when members of enough weight sign the
 * transition or approved it beforehand: a joint account, a multi-signature wallet, a board. Its
 * money is best kept in its account (`accountOf`): anyone pays in without moving the treasury. An
 * approval names one exact transition, whatever it does: pay, grant an allowance, mint, change the members.
 * It works once, and is void once the treasury has moved. A motion asks a group to pay someone: the money waits
 * in it, members sign their consent whenever they like, each on their own device, and once enough
 * have, anyone may carry it out. After `closesMs` it can only go back.
 *
 * Up to 16 members, each with a weight. `readTreasury` and `readMotion` refuse a group that lists
 * someone twice or cannot reach its threshold.
 */
export interface Member {
    who: Uint8Array;
    weight: bigint;
}
export interface Group {
    members: readonly Member[];
    threshold: bigint;
}
export declare const MAX_MEMBERS = 16;
export declare const MembersTy: import("../../crl-ref/src/index.js").Ty;
/** The weight of the members `test` holds for. */
export declare const weigh: (members: Term, test: (who: Term) => Term) => Term;
/** Sorted, unique, every weight positive, and a threshold the members can reach. */
export declare function checkGroup(g: Group): Group;
export declare const wireMembers: (g: Group) => {
    weight: bigint;
    who: Uint8Array<ArrayBufferLike>;
}[];
type Fields = ReturnType<typeof asRecord>;
export declare const readGroup: (d: Fields) => Group;
export declare const TREASURY_ERRORS: Readonly<Record<number, string>>;
export declare const TREASURY_APPROVAL: Uint8Array<ArrayBufferLike>;
export declare const ApprovalTy: import("../../crl-ref/src/index.js").Ty;
/** Whether `who` approved this very plan apart (`approve`). */
export declare const approvedBy: (who: Term) => Term;
export declare const TreasuryDatumTy: import("../../crl-ref/src/index.js").Ty;
export declare const treasury: import("../../crl-ref/src/index.js").Program, TREASURY_REF: import("../../core/src/index.js").CasRef;
/** An output only the group can spend. It may hold a capability: then the group is its holder. */
export declare const treasuryOf: (g: Group, holds: Pick<NewOutput, "resources" | "capability">) => NewOutput;
export declare const readTreasury: (object: Guarding) => Group | null;
/**
 * A member's approval of `body`, whoever else signs or approves it. Show them `reviewIntent` of the
 * same body first. The final intent is that body with the approvals among its statements.
 */
export declare const approve: (body: IntentBody, member: Signer) => SignedStatement;
/** The input that spends a treasury; members of enough weight must sign the plan or have approved it. */
export declare const spendTreasury: (object: ObjectRef) => {
    object: ObjectRef;
    redeemer: Uint8Array<ArrayBufferLike>;
};
/**
 * What a treasury does without being spent: `pay` or `payAll` out of its account, `allow` someone to,
 * `revoke` that. It is only read, so payouts do not wait for each other and approvals of other plans
 * stay good. `signers` are members, or whoever carries it out once members of enough weight approved
 * it (`approve`).
 */
export declare const asTreasury: (object: ObjectRef, signers: readonly Uint8Array[]) => OnBehalf;
export interface MotionTerms extends Group {
    payee: Uint8Array;
    returnTo: Uint8Array;
    closesMs: bigint;
}
export declare const MOTION_CONSENT: Uint8Array<ArrayBufferLike>;
export declare const MOTION_ERRORS: Readonly<Record<number, string>>;
export declare const MotionDatumTy: import("../../crl-ref/src/index.js").Ty;
export declare const MotionRedeemerTy: import("../../crl-ref/src/index.js").Ty;
export declare const ConsentTy: import("../../crl-ref/src/index.js").Ty;
export declare const motion: import("../../crl-ref/src/index.js").Program, MOTION_REF: import("../../core/src/index.js").CasRef;
/** The output that puts money to a motion. */
export declare const moveThat: (t: MotionTerms, resources: ResourceEntry[]) => NewOutput;
export declare const readMotion: (object: Guarding) => MotionTerms | null;
/** A member's consent, for this motion only. It cannot be taken back. */
export declare const consent: (ledger: LedgerRef, object: ObjectRef, member: Signer) => SignedStatement;
/** Pay the payee, with consents of enough weight. Anyone may. */
export declare const carryMotion: (object: VersionedObject, t: MotionTerms, consents: readonly SignedStatement[], by: Uint8Array) => IntentPlan;
/** Return the money of a motion that closed, or that its payee declines. */
export declare const returnMotion: (object: VersionedObject, t: MotionTerms, by: Uint8Array) => IntentPlan;
export {};
