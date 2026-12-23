import { type LedgerImport, type LedgerRules, type ObjectRef, type SignedStatement, type VersionedObject } from '../../core/src/index.js';
import { Bridge, type AwaySide, type BridgeTerms } from './bridge.js';
import { type Guarding } from './codec.js';
import type { IntentPlan } from './intent.js';
import { type CheckedAway, type CheckedTerms } from './posts.js';
/** The least a vault may give people to ask, and to answer: with none, it would be a signed vault that calls itself checked. */
export declare const LEAST_MS = 3600000n;
/**
 * Guards a vault at home that takes nobody's word for what happened away: it goes by a state only once
 * a post of it stood (`posts.ts`). Also the messages of its deposits, at home, and of exits, away.
 */
export declare const checkedVault: import("../../crl-ref/src/index.js").Program, CHECKED_VAULT_REF: import("../../core/src/index.js").CasRef;
/** The last state of the other ledger that stood, and by which post. */
export interface Tip {
    readonly clockMs: bigint;
    readonly root: Uint8Array;
    readonly throughMs: bigint;
    readonly post: Uint8Array;
}
export interface CheckedVaultTerms {
    readonly terms: CheckedTerms;
    readonly claim: Uint8Array;
    readonly limit: bigint;
    /** Who says once from which state the other ledger starts (`begin`). */
    readonly founder: Uint8Array;
    readonly away: CheckedAway;
    /** Null until `begin`; until then nothing can be deposited. */
    readonly tip: Tip | null;
    /** When closing began; null while open. */
    readonly closing: bigint | null;
}
/** Times that leave people days to look and to answer. */
export declare const CHECKED_TIMES: {
    askMs: bigint;
    answerMs: bigint;
    finalMs: bigint;
    closeMs: bigint;
    includeMs: bigint;
};
/** The terms of a vault that checks the other ledger; null for any other object, one that trusts its committee (`readVault`) included. */
export declare function readCheckedVault(o: Guarding): CheckedVaultTerms | null;
/** What `post` needs of a vault. */
export declare const postable: (object: VersionedObject) => {
    terms: CheckedTerms;
    claim: Uint8Array;
    limit: bigint;
    founder: Uint8Array;
    away: CheckedAway;
    tip: Tip | null;
    closing: bigint | null;
    object: VersionedObject;
};
/**
 * Open a checked vault at home, for claims on a ledger with these `rules` that need not exist yet, as its
 * genesis names the vault. Output 0 is the vault. Its founder then says where that ledger starts (`begin`).
 * Not for real money yet: Spec 07 §7.2 is open, and nobody outside this project has reviewed it.
 */
export declare function openCheckedVault(t: {
    resourceId: Uint8Array;
    away: AwaySide;
    trust: Uint8Array;
    rules: LedgerRules;
    limit: bigint;
    terms: Omit<CheckedTerms, 'asset'>;
}, by: Uint8Array, commandId?: Uint8Array<ArrayBuffer>): IntentPlan;
/** Once, by the founder: the state (tables root) the other ledger's genesis is. Whoever deposits compares it with the genesis they know. */
export declare function begin(object: VersionedObject, root: Uint8Array, nowMs: bigint): IntentPlan;
/** Let a post stand whose time is up: the vault goes by its state from then on. Anyone may. */
export declare function stand(object: VersionedObject, posted: VersionedObject, by: Uint8Array): IntentPlan;
/** Have a checked vault believe the committee that the one it believes hands over to (`signHandover`). `by` only carries it. Posts of states the old one signed stand no more. */
export declare function followCheckedHandover(object: VersionedObject, statements: readonly SignedStatement[], by: Uint8Array): IntentPlan;
/** When the last state that stood is `closeMs` old: start closing, as someone with a claim in it (`shows`) or by a deposit one made. */
export declare function closeChecked(object: VersionedObject, shows: LedgerImport | {
    deposit: ObjectRef;
}, by: Uint8Array, nowMs: bigint): IntentPlan;
/** Pay an exit that the last state that stood holds, to whom it names. For one made out to a ticket, `ticket` is that, and its holder is paid. `by` only carries it. */
export declare function payCheckedExit(object: VersionedObject, x: LedgerImport, by: Uint8Array, ticket?: VersionedObject): IntentPlan;
/** From a closed vault: take what `owner` holds of the claim in its last state, in an account or an object. */
export declare function takeCheckedClaim(object: VersionedObject, x: LedgerImport, owner: Uint8Array): IntentPlan;
/** From a closed vault: return a deposit that its last state had not minted, as `proof` shows (`Bridge.unminted`). */
export declare function returnCheckedDeposit(object: VersionedObject, deposit: VersionedObject, proof: LedgerImport, by: Uint8Array): IntentPlan;
/** A bridge whose vault checks the away ledger. Everyone who knows its terms gets the same claim. */
export declare class CheckedBridge extends Bridge {
    constructor(terms: BridgeTerms & {
        readonly trust: Uint8Array;
    });
    /**
     * Whether a vault is this bridge's, for a ledger with these rules that started from this genesis (its
     * tables root), both as whoever asks knows them. After the first post the vault goes by a later state;
     * give the root the vault began with then, from the ledger's history.
     */
    matchesFrom(object: VersionedObject, rules: LedgerRules, root: Uint8Array): boolean;
    matches(object: VersionedObject): boolean;
}
