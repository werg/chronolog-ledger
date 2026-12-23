import { type Bytes32, type TransitionIntent } from '../../core/src/index.js';
import { LedgerState, type BatchContext, type EffectIntention, type WitnessNode } from '../../ledger-program/src/index.js';
declare const format = "chronolog-ledger-witness/v4";
/** What some reads of the tables need, for a reader who trusts only the root. */
export interface LedgerWitness {
    format: typeof format;
    /** The tables root (32 bytes). */
    root: Bytes32;
    /** Every tables-tree CAS node the reads touch, sorted by hash. */
    nodes: WitnessNode[];
}
/** The pre-state a verifier trusts: the ledger's identity (not committed by the tables) and its tables root. */
export interface LedgerPreState {
    readonly logId: Bytes32;
    readonly domainId: string;
    readonly stateDigest: Bytes32;
}
export type VerifyStepResult = {
    ok: false;
    code: string;
    stage: number;
} | {
    ok: true;
    postStateDigest: Bytes32;
    txId: Bytes32;
    effects: EffectIntention[];
    fuelUsed: bigint;
    witnessBytes: number;
};
/** The pre-state root a witness claims to open. */
export declare const witnessStateDigest: (w: LedgerWitness) => Bytes32;
/**
 * The Chronolog request a fact's effects are named under (`CommandRequestIdentity`, @chronolog/protocol):
 * the page log, the fact's partition, its author (hex) and its `commandId`. The reducer's
 * `ctx.effectId(slot)` is `applicationEffectId(request, slot, 0)`.
 */
export interface EffectRequest {
    readonly logId: string;
    readonly topic: 'application';
    /** `public` or `encrypted/<key group>`. */
    readonly partition: 'public' | `encrypted/${string}`;
    readonly author: string;
    readonly commandId: string;
}
/** The request's commitment (`commandRequestKey`, 32 bytes). Throws on a malformed request. */
export declare const effectRequestKey: (request: EffectRequest) => Bytes32;
/**
 * Digest of the effect intentions a transition wrote, in kernel order (`chronolog-ledger/effects/v3`),
 * each with the Chronolog effect id it is released under.
 */
export declare const effectsDigest: (effects: readonly EffectIntention[]) => Bytes32;
export declare function encodeLedgerWitness(witness: LedgerWitness): Uint8Array;
/** Structural decoding only: `verifyStep` authenticates every node. The bytes must be canonical. */
export declare function decodeLedgerWitness(raw: Uint8Array): LedgerWitness;
/** The nodes `read` reads from `state`'s tables: enough to repeat it from the root alone (`openWitness`). */
export declare function witnessReads(state: LedgerState, read: (tables: LedgerState) => void): LedgerWitness;
/** The witness of a transition: the nodes it reads, those its commit reads included. */
export declare const generateTransitionWitness: (state: LedgerState, intent: TransitionIntent, ctx: BatchContext) => LedgerWitness;
/**
 * The tables under the trusted root `pre.stateDigest`, holding only the witness's nodes. A node enters
 * under the hash of its own bytes and links, so a forged one names nothing the tree reaches; a read
 * the witness does not cover throws `MissingTableNode`. Throws `Rejection` for a witness of another root.
 */
export declare function openWitness(pre: LedgerPreState, w: LedgerWitness): LedgerState;
/**
 * Verify one transition against a trusted pre-state root. The fact's context (author time, fact
 * id, authority, attachments) comes from the caller, as every replica derives it from the Chronolog
 * fact. No ambient store, network, or clock is consulted. Stage 0 is proof failure.
 */
export declare function verifyStep(pre: LedgerPreState, witness: LedgerWitness, intent: TransitionIntent, ctx: BatchContext & {
    maxWitnessBytes?: number;
}): VerifyStepResult;
export {};
