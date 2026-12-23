import { HostFaultError, type Bytes32, type ImportSource, type IntentBody, type LedgerImport, type ObjectRef, type PredicateTarget, type SignedStatement, type TransitionIntent, type VersionedObject } from '../../core/src/index.js';
import { runProgram, type Program, type TransitionContext } from '../../crl-ref/src/index.js';
import { type EffectIntention, type LedgerState } from './state.js';
/**
 * The ledger's transition kernel, run by the page-log reducer (`reducer.ts`) on every replica.
 * Chronolog orders facts, authenticates their authors, keeps heads, finality and checkpoints; this
 * decides one ledger transition against the ledger topic's state. It knows no module: escrow, votes
 * and every other feature are predicates over the mechanisms here (`docs/specs/03`).
 */
/**
 * What the ledger's authority supplies a transition. On a page log it is the ledger binding's signed
 * config (`LedgerProgramConfig`): rebinding (a Chronolog authority act) is how it changes. Keys are
 * the transition's own: a principal id is the hash of its ML-DSA-65 key, so a key proves itself.
 */
export interface LedgerAuthority {
    authorityCutMs: bigint;
    keys: readonly Uint8Array[];
    revokedPrincipals?: ReadonlySet<string>;
    /** Roles predicates see (`ctxHasCap`). */
    caps?: TransitionContext['caps'];
    /** Whether transitions may add programs, or the ledger runs only those of its genesis. */
    programs: 'open' | 'genesis';
    /** The ledgers and committees whose imports count as `configured`; none when absent. */
    sources?: readonly ImportSource[];
}
/**
 * Verify an ML-DSA-65 signature over `message`, always a 32-byte domain-separated digest: a required
 * signer signs `sigPayload(logId, domainId, txId)`, a statement's signer its `statementDigest`.
 */
export type LedgerSignatureVerifier = (publicKey: Uint8Array, message: Uint8Array, signature: Uint8Array) => boolean;
export interface PredicateRunner {
    runProgram(p: Program, ctx: TransitionContext, redeemer: Uint8Array, limit: bigint): ReturnType<typeof runProgram>;
}
export interface BatchContext {
    /** The fact's author time (Chronolog's effective time for the fact); every time bound is inclusive against it. */
    effectiveTimeMs: bigint;
    factId: Bytes32;
    authority: LedgerAuthority;
    remainingStatementFuel: bigint;
    verifySignature: LedgerSignatureVerifier;
    /** Chronolog's effect id for a slot of this request (`ctx.effectId`), hex. */
    effectId(slot: string): string;
    /** The pinned CRL interpreter; the reference evaluator when absent. */
    wasmInterpreter?: PredicateRunner;
    /** Signed statements the fact carries; the intent names each by digest. */
    statements?: readonly SignedStatement[];
    /** What the fact carries of other ledgers; the intent names each by `importId`, in order. */
    imports?: readonly LedgerImport[];
    /** Checks findings (`Finding`, Spec 07 §3) on the evidence the fact carries, in the order of the statements that say them. Without it, none stands. */
    findings?: {
        readonly evidence: readonly Uint8Array[];
        readonly holds: (finding: Uint8Array, evidence: Uint8Array, state: LedgerState) => boolean;
    };
    /** Another word on what an import shows, for a ledger that can tell by itself. */
    vouches?: (x: LedgerImport) => boolean;
}
/** State no kernel wrote: a fault on a replica's own tables, and no evidence when a witness brings it. */
export declare class StateFault extends HostFaultError {
}
/** What one object may hold: as many entries as a predicate can be shown. */
export declare const MAX_OBJECT_RESOURCES = 16;
/** Read a live object; a consuming read refuses one already consumed. */
export declare function readObject(state: LedgerState, ref: ObjectRef, consuming: boolean): VersionedObject;
/** The outputs as objects. A payment into accounts is shown to predicates like a fresh object, but no object is kept of it. */
export declare function materializeOutputs(body: IntentBody, id?: Uint8Array<ArrayBufferLike>): VersionedObject[];
export interface RequiredPredicate {
    target: PredicateTarget;
    predicate: Uint8Array;
}
/** The slot of the effect a guarded consumption writes. */
export declare const consumptionSlot: (r: ObjectRef) => string;
/** The topic of the effect every consumption of a predicate-guarded object writes. */
export declare const CONSUMED_TOPIC = "ledger.consumed";
export type TransitionResult = {
    ok: false;
    code: string;
    stage: number;
    state: LedgerState;
    fuelUsed: bigint;
}
/** `outputs` follow the intent's; those paid into accounts are not objects of the ledger. */
 | {
    ok: true;
    state: LedgerState;
    txId: Bytes32;
    outputs: VersionedObject[];
    effects: EffectIntention[];
    fuelUsed: bigint;
};
/** Pure six-stage transition. Host faults always escape the rejection path. */
export declare function executeTransition(state: LedgerState, intent: TransitionIntent, ctx: BatchContext): TransitionResult;
