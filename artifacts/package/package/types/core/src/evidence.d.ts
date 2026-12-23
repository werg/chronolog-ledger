export { isVerifiedClaim } from './local-claim.js';
import { type CborVal } from './cbor.js';
import { type VerifiedFinalCuts } from './final-cut.js';
import { type AcceptancePolicy, type AvailabilityClaim, type Bytes32, type CertifiedExport, type ClaimBundle, type ClosedAcceptancePolicy, type ClosedPolicyContext, type ClosedVerifiedClaim, type CommitteeConfig, type ComputationBinding, type ComputationFact, type ExecutionFrontier, type LocalObservations, type LocalPolicyContext, type PolicyVerdict, type ProofReceipt, type FinalCutInput, type SettlementQC, type SettlementSignable, type SignatureVerifier, type VerifiedClaim } from './types.js';
export { installMLDSA65Module, mldsa65PublicKeyFromSeedSync, signMLDSA65Sync } from '@chronolog/peer-session';
/** ML-DSA-65.Verify (FIPS 204) with Chronolog's `chronolog/ML-DSA-65/v1` context, via the wasm module. */
export declare const verifyMLDSA65Sync: SignatureVerifier;
export interface QCContext {
    logId: Bytes32;
    domainId: string;
    contractHash: Bytes32;
    /** The final cut a commit QC certifies, or the executed cut an execution QC attests. */
    throughMs: bigint;
    verifySignature?: SignatureVerifier;
}
type Failure = {
    ok: false;
    code: string;
};
export type QCResult = Failure | {
    ok: true;
    signedWeight: bigint;
    totalWeight: bigint;
    indices: number[];
};
export declare function validateCommitteeConfig(committee: CommitteeConfig): Failure | {
    ok: true;
    totalWeight: bigint;
};
export declare function verifySettlementQC(s: SettlementSignable, qc: SettlementQC, committee: CommitteeConfig, ctx: QCContext): QCResult;
/** A certificate of the members `sign` answers for, one ML-DSA-65 signature per bit of the bitmap over `committee.members`. */
export declare function settlementQC(committee: CommitteeConfig, qcKind: SettlementQC['qcKind'], sign: (member: CommitteeConfig['members'][number]) => Uint8Array | undefined): SettlementQC;
/** A committee of `members`, in the order certificates index them. */
export declare function committeeOf(members: readonly {
    readonly publicKey: Uint8Array;
    readonly weight?: bigint;
}[]): CommitteeConfig;
type Claim = ClosedVerifiedClaim | VerifiedClaim;
export declare function computationBinding(b: ClaimBundle): ComputationBinding;
export declare function evaluateLocalAcceptancePolicy(p: AcceptancePolicy, claim: VerifiedClaim, ctx: LocalPolicyContext): PolicyVerdict;
export declare function evaluateClosedAdmissionPolicy(p: ClosedAcceptancePolicy, claim: ClosedVerifiedClaim, ctx: ClosedPolicyContext): PolicyVerdict;
export declare const POLICY_DRAFT_LOCAL: AcceptancePolicy;
export declare const POLICY_COLLAB_CONVERGED: AcceptancePolicy;
export declare const POLICY_FINAL_CHECKPOINT_TRUSTED: AcceptancePolicy;
export declare const POLICY_FINAL_PREFIX: ClosedAcceptancePolicy;
export declare const POLICY_COMMITTEE_ATTESTED: ClosedAcceptancePolicy;
export declare const POLICY_FOREIGN_EXPORT: ClosedAcceptancePolicy;
export declare const POLICY_PARANOID_REPLAY: AcceptancePolicy;
export declare const POLICY_SETTLED_EFFECT: AcceptancePolicy;
export declare function decodeSettlementQC(raw: Uint8Array): SettlementQC;
/**
 * A commit QC over a final cut: the signable's cut, statement hash and predecessor are the
 * certificate's (`finalCutOf`). A bft-qc domain has a contract; an input without one has nothing to sign.
 */
export declare function verifyInputQC(f: FinalCutInput, raw: Uint8Array, committee: CommitteeConfig, verifySignature?: SignatureVerifier): QCResult;
export interface ReplayResult {
    executionFrontier: ExecutionFrontier;
    computation: 'local-replay';
    genesisRoot: Bytes32;
}
interface SourceVerifier {
    /** Pinned by the verifier, never obtained from the supplied bundle. */
    committee: CommitteeConfig;
    /**
     * The bundle's finality certificates as Chronolog's verifier accepted them (`verifyFinalCuts`,
     * async over the CAS holding them). A final-cut input whose certificate is missing here, or names
     * another log, domain or authority cut, is refused.
     */
    finalCuts: VerifiedFinalCuts;
    contractHash: Bytes32;
    programHash: Bytes32;
    configHash: Bytes32;
    genesisRoot?: Bytes32;
    verifySignature?: SignatureVerifier;
    /** Run an independent, QC-checked replay from the pinned genesis. */
    replay?: (bundle: ClaimBundle) => ReplayResult | null;
    /** Verify against independently pinned backend, pre-state and fuel limits. */
    verifyValidityProof?: (bundle: ClaimBundle, receipt: ProofReceipt) => Failure | {
        ok: true;
        fact: Extract<ComputationFact, {
            kind: 'validity-proven';
        }>;
    };
    /** A proof does not establish retention. Verify the separate DA evidence. */
    verifyRetention?: (bundle: ClaimBundle) => Extract<AvailabilityClaim, {
        kind: 'externally-retained';
    }> | null;
    verifyAncestry?: (bundle: ClaimBundle) => boolean;
    verifiedDependencies?: ClosedVerifiedClaim['verifiedDependencies'];
    /** Optional additional checks on a source-specific export record. */
    checkRecord?: (record: CborVal, obj: CertifiedExport) => boolean;
}
export type ExportEnvironment = SourceVerifier & {
    targetLogId: Bytes32;
    targetDomainId: string;
} & ({
    closedEnvironment: true;
    policyContext: ClosedPolicyContext;
} | {
    closedEnvironment: false;
    policyContext: LocalPolicyContext;
    observations?: LocalObservations;
    localDependencies?: VerifiedClaim['verifiedDependencies'];
});
export type ExportResult = Failure | {
    ok: true;
    claim: Claim;
    computation: ComputationFact['kind'];
    record: CborVal;
};
export declare function verifyCertifiedExport(obj: CertifiedExport, policy: AcceptancePolicy, env: ExportEnvironment): ExportResult;
export declare function encodeClaimBundle(b: ClaimBundle, depth?: number): CborVal;
