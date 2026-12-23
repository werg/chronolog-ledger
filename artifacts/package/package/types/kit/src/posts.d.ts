import { type CborVal, type Claim, type LedgerImport, type ObjectRef, type VersionedObject } from '../../core/src/index.js';
import { type Guarding } from './codec.js';
import type { IntentPlan, NewOutput, Shown } from './intent.js';
/**
 * What a checked vault (`checked.ts`) goes by, and what may be asked about it, all at home (Spec 07).
 * - A *post* claims that steps of the away ledger lead from one state to a later one, which its
 *   committee signed. It stands when its time is up and nobody struck it.
 * - A *question* asks a post to show one step, all steps, or what became of a request. Whoever can
 *   answers with a finding of this ledger (`Finding`). One not answered in time strikes the post.
 * Questions only read the post they are about, so nobody can win a race against one.
 */
/** `CheckedTerms`: times and prices, which never change. */
export declare const TermsTy: import("../../crl-ref/src/index.js").Ty;
/** What a vault knows of the away ledger. `trust` is the hash of its committee, `era` how many came before it, `rules` the hash of its `LedgerRules`. */
export declare const AwayTy: import("../../crl-ref/src/index.js").Ty;
/** The last state that stood: by which post (an object id), and the latest time any step had by then. */
export declare const TipTy: import("../../crl-ref/src/index.js").Ty;
export declare const DepositTy: import("../../crl-ref/src/index.js").Ty;
export declare const PayeeTy: import("../../crl-ref/src/index.js").Ty;
export declare const ExitTy: import("../../crl-ref/src/index.js").Ty;
export declare const CheckedVaultTy: import("../../crl-ref/src/index.js").Ty;
export declare const CheckedDatumTy: import("../../crl-ref/src/index.js").Ty;
/** `atMs` is when its time began to run: when it was made, or when all its steps were shown. */
export declare const PostTy: import("../../crl-ref/src/index.js").Ty;
export declare const PostsDatumTy: import("../../crl-ref/src/index.js").Ty;
/** Guards posts and questions, for every checked vault there is. */
export declare const posts: import("../../crl-ref/src/index.js").Program, POSTS_REF: import("../../core/src/index.js").CasRef;
/** What a checked vault never changes. Times are in milliseconds. */
export interface CheckedTerms {
    readonly asset: Uint8Array;
    /** How long a post may be asked about, and how long there is to answer. */
    readonly askMs: bigint;
    readonly answerMs: bigint;
    /** When a post stands that nobody struck: at least `askMs` and twice `answerMs`. */
    readonly finalMs: bigint;
    /** How old the last state that stood must be before someone can start closing the vault, and how long that then takes: at least twice `finalMs`. */
    readonly closeMs: bigint;
    /** How long after a request posts must have dealt with it, and how old a state may be when it is posted. */
    readonly includeMs: bigint;
    /** Half of what a post puts up. A struck one leaves this to whoever asked, and as much in the vault. */
    readonly bond: bigint;
    /** Half of what a question puts up. An answered one leaves this to who made the post, and as much in the vault. */
    readonly fee: bigint;
    /** Who must sign every question, or null when anyone may ask. For a private ledger, a key its members share. */
    readonly gate: Uint8Array | null;
}
/** What a checked vault knows of the other ledger. */
export interface CheckedAway {
    readonly logId: Uint8Array;
    readonly domainIdHash: Uint8Array;
    /** The hash of its committee, and how many handovers led to it. */
    readonly trust: Uint8Array;
    readonly era: bigint;
    /** The hash of its `LedgerRules`. */
    readonly rules: Uint8Array;
}
export interface Post {
    readonly vault: Uint8Array;
    readonly claim: Claim;
    /** The post it starts from, by object id: the vault's tip, or one that is still to stand. */
    readonly base: Uint8Array;
    readonly by: Uint8Array;
    readonly away: CheckedAway;
    readonly terms: CheckedTerms;
    readonly madeMs: bigint;
    /** When its time began to run: when it was made, or when all its steps were shown. */
    readonly atMs: bigint;
    /** Whether all its steps were shown here. */
    readonly shown: boolean;
}
/** What a question asks for: all steps, one of them, or what became of a requested transaction (its `transactionHash`). */
export type Asks = {
    readonly data: true;
} | {
    readonly step: bigint;
} | {
    readonly omitted: Uint8Array;
};
export interface Question {
    readonly post: Uint8Array;
    readonly asks: Asks;
    readonly by: Uint8Array;
    readonly atMs: bigint;
    readonly backMs: bigint;
}
export declare const wireAway: (a: CheckedAway) => {
    domain: Uint8Array<ArrayBufferLike>;
    era: bigint;
    log: Uint8Array<ArrayBufferLike>;
    rules: Uint8Array<ArrayBufferLike>;
    trust: Uint8Array<ArrayBufferLike>;
};
export declare const wireTerms: (t: CheckedTerms) => {
    bond: Uint8Array<ArrayBufferLike>;
    fee: Uint8Array<ArrayBufferLike>;
    gate: ({} | undefined)[] | null;
    asset: Uint8Array;
    askMs: bigint;
    answerMs: bigint;
    finalMs: bigint;
    closeMs: bigint;
    includeMs: bigint;
};
export declare function readAway(x: CborVal): CheckedAway;
export declare function readCheckedTerms(x: CborVal): CheckedTerms;
export declare function readPost(o: Guarding): Post | null;
export declare function readQuestion(o: Guarding): Question | null;
/** What a post gets back when it ends. */
export declare const postBond: (object: ObjectRef, p: Post) => NewOutput[];
/**
 * At home: claim that a state `signed` by the away ledger's committee follows from the last one that
 * stood, or from what another post claims (`after`), as `claim` says. `by` puts up twice `bond`. Output 0
 * is the post. What a claim must say comes from the ledger's history (`History.claim`).
 */
export declare function post(vault: {
    object: VersionedObject;
    terms: CheckedTerms;
    away: CheckedAway;
    tip: {
        readonly post: Uint8Array;
    } | null;
}, claim: Claim, signed: Pick<LedgerImport, 'attestation' | 'certificate' | 'committee'>, by: Uint8Array, nowMs: bigint, after?: VersionedObject): IntentPlan;
/** Ask a post something, for twice `fee`. `requested` is the request an `omitted` transaction was put in. Output 0 is the question. */
export declare function ask(object: VersionedObject, asks: Asks, by: Uint8Array, nowMs: bigint, requested?: ObjectRef): IntentPlan;
/** Answer a question with what the history shows (`showStep`, `showData`, `showRefused`). Showing all steps gives everyone another round to ask: output 0 is the post as it goes on. Anyone may; the fee is the poster's. */
export declare function answer(question: VersionedObject, object: VersionedObject, shown: Shown | null, by: Uint8Array, nowMs: bigint): IntentPlan;
/** Strike a post by a question nobody answered in time. Anyone may; half of the bond is for who asked. */
export declare function strike(object: VersionedObject, question: VersionedObject, by: Uint8Array): IntentPlan;
/** Take back a post that did not stand, or a question whose post is over. Only who made it can. */
export declare function takeBack(object: VersionedObject): IntentPlan;
