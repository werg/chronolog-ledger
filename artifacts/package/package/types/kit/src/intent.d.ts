import { type Capability, type Evidence, type Finding, type IntentBody, type LedgerImport, type ObjectRef, type OwnershipGuard, type ResourceDescriptor, type ResourceEntry, type SignedStatement, type TransitionIntent, type Withdrawal } from '../../core/src/index.js';
import { type Program } from '../../crl-ref/src/index.js';
/** The ledger an intent is for, and the authority cut it names. */
export interface LedgerRef {
    logId: Uint8Array;
    domainId: string;
    authorityCutMs: bigint;
}
/** What a predicate is given to judge one thing by. */
export interface Judged {
    redeemer?: Uint8Array;
    fuel?: bigint;
}
export interface Guarded {
    object: ObjectRef;
    redeemer?: Uint8Array;
    fuel?: bigint;
}
export interface NewOutput {
    ownership: OwnershipGuard;
    resources?: ResourceEntry[];
    datum?: Uint8Array;
    capability?: Capability | null;
    /** The consumed object this output continues; a fresh object otherwise. */
    successorOf?: ObjectRef;
    /** Pay into the owner's accounts instead of making an object. */
    toAccount?: boolean;
    /** The guarded input this output settles. */
    allocatedTo?: ObjectRef;
    /** For an output whose predicate runs when it is created. */
    redeemer?: Uint8Array;
    fuel?: bigint;
    /** For a capability granted in the name of a guarded object (its `accountOf`), which the plan reads or consumes. */
    grant?: Judged;
}
export interface Delta {
    entry: ResourceEntry;
    direction: 'mint' | 'burn';
    capability: ObjectRef | null;
    redeemer?: Uint8Array;
    fuel?: bigint;
}
/** The withdrawal of `resourceId` from the account of `withdraw`. */
export interface From {
    withdraw: Uint8Array;
    resourceId: Uint8Array;
}
/** A withdrawal; one from the account of a guarded object needs a redeemer, and the object as an input or a ref. */
export interface Drawn extends Withdrawal {
    redeemer?: Uint8Array;
    fuel?: bigint;
}
/** An import and whose predicate acts on it: a consumed object's, that of the object whose account pays, or that of a mint's or burn's resource (by its place in `deltas`). */
export interface Imported {
    from: LedgerImport;
    to: ObjectRef | From | {
        delta: number;
    };
}
/** A finding and what convinces a ledger of it. */
export interface Shown {
    finding: Finding;
    evidence: Evidence;
}
export type NamedUse = {
    capability: ObjectRef;
    spend: ObjectRef;
    resourceId: Uint8Array;
}
/** Act on an object that is consumed, or on a withdrawal from its account. */
 | {
    capability: ObjectRef;
    act: ObjectRef | From;
    amount: bigint;
}
/** Take `resourceId` out of `withdraw`'s account. */
 | {
    capability: ObjectRef;
    withdraw: Uint8Array;
    resourceId: Uint8Array;
};
export interface IntentPlan {
    signers: readonly Uint8Array[];
    inputs?: readonly Guarded[];
    withdrawals?: readonly Drawn[];
    refs?: readonly ObjectRef[];
    statements?: readonly SignedStatement[];
    /** What the ledger is to find itself, with what shows it (Spec 07). */
    findings?: readonly Shown[];
    /** What other ledgers' states show; whoever acts on one can do so once. */
    imports?: readonly Imported[];
    uses?: readonly NamedUse[];
    /** Capabilities to revoke, with everything delegated under them; one that a guarded object granted needs a redeemer, and that object. */
    revoke?: readonly (ObjectRef & Judged)[];
    programs?: readonly Program[];
    definitions?: readonly ResourceDescriptor[];
    outputs?: readonly NewOutput[];
    deltas?: readonly Delta[];
    commandId?: Uint8Array | null;
    validFromMs?: bigint | null;
    validUntilMs?: bigint | null;
}
/** CBOR null: the datum of an object that has none. */
export declare const NO_DATUM: Uint8Array<ArrayBuffer>;
export declare const DEFAULT_PREDICATE_FUEL = 200000n;
/** What a transition made of `plan` brings with it, besides keys. */
export declare const carriedBy: (ledger: LedgerRef, plan: IntentPlan) => {
    statements: readonly SignedStatement[];
    imports: LedgerImport[];
    evidence: Uint8Array<ArrayBufferLike>[];
};
/**
 * The canonical intent of a plan: inputs and signers sorted, objects named by index, a redeemer in
 * its place for every predicate the kernel will require. The kernel decides; this only arranges.
 */
export declare function buildIntent(ledger: LedgerRef, plan: IntentPlan): IntentBody;
/** Who signs, by the key their principal id is the hash of. */
export interface Principal {
    principalId: Uint8Array;
    publicKey: Uint8Array;
}
/** Signs a 32-byte digest for one principal. */
export interface Signer extends Principal {
    sign(digest: Uint8Array): Uint8Array;
}
/** The signer of an ML-DSA-65 key pair, such as a page-log identity: one key signs facts and intents. */
export declare const keySigner: (key: {
    publicKey: Uint8Array;
    signingSeed: Uint8Array;
}) => Signer;
/** The object a transition creates as its output `index`, when that output is a fresh one. */
export declare const freshOutput: (body: IntentBody, index: number) => ObjectRef;
export declare function signIntent(body: IntentBody, signers: readonly Signer[]): TransitionIntent;
/** A signed transition ready to submit: the intent, its statements and every key a replica needs to check them. */
export declare function signTransition(ledger: LedgerRef, plan: IntentPlan, signers: readonly Signer[], others?: readonly Principal[]): {
    statements: readonly SignedStatement[];
    imports: LedgerImport[];
    evidence: Uint8Array<ArrayBufferLike>[];
    intent: TransitionIntent;
    keys: Uint8Array<ArrayBufferLike>[];
};
export declare function signStatement(ledger: LedgerRef, typeId: Uint8Array, payload: Uint8Array, signers: readonly Signer[]): SignedStatement;
