import { type Bytes32, type ComputationBinding, type ComputationFact, type ProofBackendDescriptor, type ProofReceipt, type ProofSoundnessModel, type TransitionIntent } from '../../core/src/index.js';
import { type BatchContext } from '../../ledger-program/src/index.js';
import { type EffectRequest, type LedgerWitness } from './witness.js';
type Failure = {
    readonly ok: false;
    readonly code: string;
};
type Verification = Failure | {
    readonly ok: true;
    readonly publicJournalDigest: Bytes32;
    readonly fuelUsed: bigint;
};
/** Synchronous ledger boundary for CR-8. Digests remain binary and fuel is exact. */
export interface LedgerProofBackend {
    readonly descriptor: ProofBackendDescriptor;
    verify(receipt: ProofReceipt, expectedRelationId: Bytes32, publicInputs: Uint8Array, fuelBudget: bigint): Verification;
}
/** A Chronolog final cut: the domain's facts authored through `throughMs` are final. */
export interface ChronologCut {
    readonly logId: Bytes32;
    readonly domain: string;
    readonly throughMs: bigint;
}
/**
 * What a one-step validity proof proves: the ledger transition of Chronolog fact `factId` (ledger
 * transaction `txId`) took the ledger tables from `preStateDigest` to `postStateDigest`
 * (`ledgerStateRoot`, the tables root), spent `statementFuelUsed` statement fuel and intended the effects digested
 * by `effectsDigest` under the Chronolog effect ids of request `effectRequestKey` (the fact's
 * `commandRequestKey`), with its predicates run by the CRL interpreter `interpreterDigest`. Which programs
 * those are, the pre-state decides: they are entries of its tables.
 * `cut` names the Chronolog final cut the fact is in, when the verifier needs one.
 */
export interface LedgerStepStatement {
    readonly logId: Bytes32;
    readonly domainId: string;
    readonly factId: Bytes32;
    readonly txId: Bytes32;
    readonly preStateDigest: Bytes32;
    readonly postStateDigest: Bytes32;
    readonly statementFuelUsed: bigint;
    readonly interpreterDigest: Bytes32;
    /** The fact's Chronolog request (`commandRequestKey`): its effect ids derive from it and the slots. */
    readonly effectRequestKey: Bytes32;
    /** `effectsDigest(effects)`: each effect intention with the effect id it is released under. */
    readonly effectsDigest: Bytes32;
    readonly cut: ChronologCut | null;
}
export interface ValidityProofPins {
    /** From verifier configuration, independently of the portable claim. */
    readonly expected: ProofBackendDescriptor;
    /** The pre-state the verifier trusts (from its own replica or an earlier verified step). */
    readonly preStateDigest: Bytes32;
    readonly fuelBudget: bigint;
}
export type ValidityProofResult = Failure | {
    readonly ok: true;
    readonly fact: Extract<ComputationFact, {
        kind: 'validity-proven';
    }>;
    readonly fuelUsed: bigint;
};
/**
 * The evidence framework's `ComputationBinding` for a ledger step. A page log has no settlement
 * contract (`contractHash: null`) and no settlement input frontier: the input
 * hash commits to the step's input instead (cut, fact, transaction, pre-state and request), and the
 * execution frontier to the post-state and statement fuel. The program hash commits to the
 * interpreter; no dependency is required.
 */
export declare function ledgerStepBinding(statement: LedgerStepStatement): ComputationBinding;
/** Ledger journal = SHA-256 of these strict CBOR bytes: the descriptor, the statement and its binding. */
export declare function ledgerProofPublicInputs(descriptor: ProofBackendDescriptor, statement: LedgerStepStatement): Uint8Array;
export declare class LedgerProofBackendRegistry {
    #private;
    register(backend: LedgerProofBackend): void;
    get(backendId: string): LedgerProofBackend | undefined;
    qualifiedDescriptors(): ReadonlyMap<string, ProofBackendDescriptor>;
    /** Verifies computation only. The caller separately verifies ordering, authority,
     * availability and the provenance of the pre-state. */
    verifyValidityProofExecution(statement: LedgerStepStatement, receipt: ProofReceipt, pins: ValidityProofPins): ValidityProofResult;
}
export interface ReferenceStepOptions {
    /** The CRL interpreter; it must be the pinned build (`CRL_INTERPRETER_SHA256`). */
    readonly wasmBytes: Uint8Array;
    readonly logId: Bytes32;
    readonly domainId: string;
    /** The Chronolog fact's transition and the context every replica derives for it. */
    readonly intent: TransitionIntent;
    readonly context: Omit<BatchContext, 'wasmInterpreter' | 'effectId'>;
    /** The fact's Chronolog request (log, partition, author, `commandId`), as every replica reads it from the fact. */
    readonly request: EffectRequest;
    readonly cut?: ChronologCut | null;
    /** Explicit policy simulation only. No security level is inferred from WASM execution. */
    readonly simulatedSoundness: ProofSoundnessModel;
}
/** TEST ONLY. A transparent witness and one WASM re-execution of the transition.
 * This is neither a STARK nor a qualified PQ backend. Never register for value movement.
 * Prover and verifier supply the same Chronolog fact (intent and context) independently. */
export declare function createReferenceStepProofBackend(options: ReferenceStepOptions): LedgerProofBackend & {
    prove(witness: LedgerWitness): {
        statement: LedgerStepStatement;
        receipt: ProofReceipt;
    };
};
export {};
