import type { U256 } from './u256.js'
import type { FinalityCertificate, ProllyProof } from '@chronolog/peer-session'
import { toCbor, encodeLedgerCbor, type CborVal } from './cbor.js'
import { checkedUint } from './u256.js'
import { fixedBytes, hashDomain, prefixedHash, sha256 } from './ids.js'
import { certificateRefBytes } from './final-cut.js'

export type Bytes = Uint8Array
export type CanonicalCborBytes = Bytes

// Spec 02. A verified input is distinct from the commitment to that input.
export type Digest32 = Uint8Array

export type PrincipalId = Digest32

export type U64 = bigint

export interface CommittedDependencyLinks {
  readonly localViews?: Readonly<Record<string, { readonly throughMs: U64; readonly viewRoot: Digest32 }>>
  readonly foreignImports?: Readonly<Record<string, {
    readonly logId: Digest32
    readonly domainId: string
    readonly finalThroughMs: U64
    readonly statementHash: Digest32
    readonly domainStateRoot: Digest32
  }>>
}

export interface CommittedAuthorityLink {
  readonly authorityCutMs: U64
  readonly authorityStatementHash: Digest32
  readonly authorityRoot: Digest32
}

export interface ProvisionalOverlayInput {
  readonly kind: 'provisional-overlay'
  readonly logId: Digest32
  readonly domainId: string
  readonly orderingMode: 'authored-crdt' | 'settled-sequence'
  readonly baseFrontierHash: Digest32 | null
  readonly inputCommitment: Digest32
  readonly factCount: U64
  readonly authorityLink: CommittedAuthorityLink
  readonly dependencies: CommittedDependencyLinks
  readonly closedEnvironment: boolean
}

/** The authority domain's final cut an input is authorized against, and the authority state there. */
export interface FinalCutAuthorityLink {
  readonly authorityCutMs: U64
  readonly authorityRoot: Digest32
}

/**
 * A domain's final cut, as Chronolog's finality certificate (`chronolog-finality-certificate/v2`)
 * states it. The input has no cut or decided set of its own; everything is derived, never stored
 * twice (see `finalCutOf`): the cut is `certificate.cut.finalThroughMs`,
 * the input commitment the accepted set's root, the fact count its count, the statement hash the
 * certificate's ref, the predecessor its `start`, and the authority statement its `authority` ref.
 * On the `settled-sequence` lane a certificate's cut is a height, so the input says that batch's time.
 */
export interface FinalCutInput {
  readonly kind: 'final-cut'
  readonly logId: Digest32
  readonly domainId: string
  readonly orderingMode: 'authored-crdt' | 'settled-sequence'
  readonly contractHash: Digest32 | null
  readonly certificate: FinalityCertificate
  /**
   * `settled-sequence` only: the last settled batch's `atMs`, which is the cut's time. The certificate
   * holds it in its evidence and not in its cut; `verifyFinalCuts` reads it there and an input that
   * says another is refused.
   */
  readonly settledAtMs?: U64
  readonly authorityLink: FinalCutAuthorityLink
  readonly dependencies: CommittedDependencyLinks
  readonly closedEnvironment: boolean
}

export type InputFrontier =
  | ProvisionalOverlayInput
  | FinalCutInput

export interface ExecutionFrontier {
  readonly inputFrontierHash: Digest32
  readonly domainStateRoot: Digest32
  readonly statementFuelUsed: U64
}
export type InputCertification =
  | { readonly kind: 'none' }
  | {
      readonly kind: 'committee-quorum'
      readonly statementCbor: Uint8Array
      readonly quorumCertCbor: Uint8Array
    }

export type ExecutionCertification =
  | { readonly kind: 'none' }
  | { readonly kind: 'local-replay'; readonly verifiedAtMs: U64 }
  | {
      readonly kind: 'committee-exec-cert'
      readonly executedThroughMs: U64
      readonly quorumCertCbor: Uint8Array
    }
  | {
      readonly kind: 'validity-proof'
      readonly backendId: string
      readonly relationId: Digest32
      readonly verifierDigest: Digest32
      readonly imageDigest: Digest32
      readonly receiptCbor: Uint8Array
    }

export interface InputAncestryProof {
  readonly fromInputFrontierHash: Digest32
  readonly toInputFrontierHash: Digest32
  readonly headerChainCbor: readonly Uint8Array[]
}

export interface CertifiedFrontier {
  readonly inputFrontier: InputFrontier
  readonly inputCert: InputCertification
  readonly execution?: {
    readonly executedInputFrontier: InputFrontier
    readonly executedInputCert: InputCertification
    readonly executionFrontier: ExecutionFrontier
    readonly executionCert: ExecutionCertification
    readonly tipAncestry?: InputAncestryProof
  }
}
export type DomainOrderingMode =
  | 'authored-crdt'
  | 'settled-sequence'

export class HostFaultError extends Error {
  constructor(message: string, options?: ErrorOptions) {
    super(message, options)
    this.name = 'HostFaultError'
  }
}

// Spec 06. Participation is carried separately from the signed transcript.
export type Bytes32 = Uint8Array
export type CasRef = readonly ['cas', Bytes32]
export interface ExportAudience {
  readonly targetLogId: Bytes32 | null
  readonly targetDomainId: string | null
}

export interface CertifiedExportCore {
  readonly format: 'chronolog-certified-export/v1'
  readonly sourceLogId: Bytes32
  readonly sourceDomainId: string
  readonly sourceTopic: string
  readonly sourceTable: 'objects'
  readonly claimType:
    | 'escrow-funded'
    | 'escrow-released'
    | 'escrow-refunded'
    | 'resource-locked'
    | 'transition-accepted'
    | (string & {})
  readonly documentDigest: Bytes32 | null
  readonly documentRef: CasRef | null
  readonly payloadDigest: Bytes32
  readonly targetAudience: ExportAudience | null
  readonly expiresAtMs: U64 | null
  readonly stateKey: Uint8Array
  readonly singleUse: boolean
}

/**
 * How an export's record is bound to the source's state commitment: a Chronolog prolly proof
 * (`chronolog-prolly-proof/v1`) of the entry `objects/<hex objectId>` under the tables root the
 * execution frontier names. `checkpointHeader`, when present, is the JSON of the Chronolog
 * checkpoint header whose source-topic state names that tables root (else `export:bad_opening_chain`).
 */
export interface ExportCommitmentOpening {
  readonly stateProof: ProllyProof
  readonly checkpointHeader?: string
}

export interface CertifiedExport {
  readonly core: CertifiedExportCore
  readonly exportId: Bytes32
  readonly payload: Uint8Array | null
  readonly opening: ExportCommitmentOpening
  readonly claimBundle: ClaimBundle
}
export interface CommitteeMember {
  readonly principalId: Bytes32
  readonly pubKey: Uint8Array
  readonly weight: U64
}

export interface CommitteeConfig {
  readonly members: readonly CommitteeMember[]
}
export interface SettlementQC {
  readonly format: 'chronolog-settlement-qc/v1'
  readonly qcKind: 'commit' | 'execution'
  readonly committeeConfigHash: Bytes32
  readonly signerBitmap: Uint8Array
  readonly signatures: readonly Uint8Array[]
}
export interface CommitSignable {
  readonly logId: Bytes32
  readonly domainId: string
  readonly contractHash: Bytes32
  readonly committeeConfigHash: Bytes32
  readonly finalThroughMs: U64
  readonly statementHash: Bytes32
  readonly inputFrontierHash: Bytes32
  readonly predecessorHash: Bytes32 | null
}

export interface ExecutionSignable {
  readonly logId: Bytes32
  readonly domainId: string
  readonly contractHash: Bytes32
  readonly committeeConfigHash: Bytes32
  readonly executedThroughMs: U64
  readonly executedInputFrontierHash: Bytes32
  readonly executionFrontierHash: Bytes32
  readonly domainStateRoot: Bytes32
}

export type SettlementSignable = CommitSignable | ExecutionSignable
export type ExecutionQC = SettlementQC & { readonly qcKind: 'execution' }
export type SignatureVerifier = (publicKey: Bytes, message: Bytes, signature: Bytes) => boolean

// Spec 01. Only ClaimBundle and its artifacts are portable.
export type StabilityLevel = 'provisional' | 'membership' | 'prefix'

/**
 * What a final ordering relies on: the finality verifier the domain declared in the authority domain.
 * `anchor-quorum` is Chronolog anchor finality under a notary, owners or (weighted) committee policy;
 * `bft-qc` is a weighted BFT committee's quorum certificate. `quorumWeight` is the weight that
 * decided; either is sound while faulty weight stays below `2 * quorumWeight - totalWeight`.
 */
export type FinalityFaultModel =
  | { readonly kind: 'none'; readonly revisable: true }
  | {
      readonly kind: 'anchor-quorum'
      readonly policyHash: Digest32
      readonly quorumWeight: U64
      readonly totalWeight: U64
    }
  | {
      readonly kind: 'bft-qc'
      readonly committeeConfigHash: Digest32
      readonly quorumWeight: U64
      readonly totalWeight: U64
    }

export type StateOrValueRef =
  | {
      readonly kind: 'domain-state'
      readonly domainStateRoot: Digest32
      readonly claimedOutputDigest: Digest32
    }
  | {
      readonly kind: 'topic-query'
      readonly topic: string
      readonly queryInputDigest: Digest32
      readonly claimedOutputDigest: Digest32
      readonly domainStateRoot: Digest32
    }
  | {
      readonly kind: 'object-version'
      readonly objectId: Digest32
      readonly version: U64
      readonly claimedOutputDigest: Digest32
      readonly domainStateRoot: Digest32
    }
  | {
      readonly kind: 'certified-export'
      readonly exportId: Digest32
      readonly claimedOutputDigest: Digest32
      readonly domainStateRoot: Digest32
    }

export interface ClaimSubject {
  readonly logId: Digest32
  readonly domainId: string
  readonly contractHash: Digest32 | null
  readonly programHash: Digest32
  readonly configHash: Digest32
  readonly bindingSealed: boolean
  readonly authorityCutMs: U64
  readonly authorityRoot: Digest32
  readonly stateOrValueRef: StateOrValueRef
}

export type DependencyRelation =
  | 'authority'
  | 'foreign-observation'
  | 'certified-export'
  | 'escrow-parent'
  | 'recovery-anchor'

export interface DependencySlot {
  readonly slotId: string
  readonly relation: DependencyRelation
  readonly required: boolean
  readonly expectedLogId: Digest32
  readonly expectedDomainId: string
  readonly commitment: Digest32
}

export type ProofSoundnessModel =
  | 'transparent-pq-128'
  | 'transparent-pq-conjectured'
  | 'transparent-classical-96'
  | 'custom-qualified'

export interface ProofBackendDescriptor {
  readonly backendId: string
  readonly securityProfile: string
  readonly soundnessModel: ProofSoundnessModel
  readonly relationId: Digest32
  readonly verifierDigest: Digest32
  readonly imageDigest: Digest32
}

export interface ProofReceipt {
  readonly backendId: string
  readonly relationId: Digest32
  readonly publicJournalDigest: Digest32
  readonly receiptDigest: Digest32
  readonly receiptCbor: Uint8Array
}

export interface VerificationArtifacts {
  readonly certifiedFrontier: CertifiedFrontier
  readonly stateWitnessCbor?: Uint8Array
  readonly proofReceipts?: readonly ProofReceipt[]
  readonly retentionAttestationsCbor?: readonly Uint8Array[]
  readonly daAnchorsCbor?: readonly Uint8Array[]
  readonly conflictEvidenceCbor?: readonly Uint8Array[]
  readonly dependencyBundles?: readonly ClaimBundle[]
}

export interface ClaimBundle {
  readonly schema: 'chronolog-claim-bundle/v1-draft'
  readonly subject: ClaimSubject
  readonly coverage: InputFrontier
  readonly execution?: ExecutionFrontier
  readonly artifacts: VerificationArtifacts
  readonly requiredDependencies: readonly DependencySlot[]
  readonly dependencyCommitments: readonly Digest32[]
}

export type AvailabilityClaim =
  | {
      readonly kind: 'history-complete'
      readonly verifiedCasClosure: true
    }
  | {
      readonly kind: 'continuation-complete'
      readonly checkpointRoot: Digest32
      readonly checkpointThroughMs: U64
      readonly verifiedTailCasClosure: true
    }
  | {
      readonly kind: 'claim-witness-complete'
      readonly witnessDigest: Digest32
    }
  | {
      readonly kind: 'externally-retained'
      readonly mechanism:
        | {
            readonly subtype: 'committee-retained'
            readonly custodianSetId: Digest32
            readonly retainedWeight: U64
            readonly requiredWeight: U64
            readonly retentionExpiresAtMs: U64 | null
          }
        | {
            readonly subtype: 'publicly-reconstructible'
            readonly publicationLogId: Digest32
            readonly publicationMs: U64
            readonly dataAvailabilityRoot: Digest32
          }
    }

export type LocalAvailabilityDiagnostic =
  | { readonly kind: 'complete' }
  | { readonly kind: 'incomplete'; readonly missingFactCount: U64; readonly missingCasCount: U64 }

export interface ComputationBinding {
  readonly logId: Digest32
  readonly domainId: string
  readonly contractHash: Digest32 | null
  readonly programHash: Digest32
  readonly configHash: Digest32
  readonly inputFrontierHash: Digest32
  readonly executionFrontierHash: Digest32
  readonly claimedOutputDigest: Digest32
  readonly dependencyCommitmentsDigest: Digest32
}

export type ComputationFact =
  | {
      readonly kind: 'local-replay'
      readonly binding: ComputationBinding
      readonly replayBasis: 'genesis' | 'verified-prefix'
      readonly runtimeProfile: 'quickjs-ng' | 'wasm-pure' | 'wasm-strict' | 'sqlite-cas' | 'datalog-jet'
      readonly fuelConsumed: U64
    }
  | {
      readonly kind: 'checkpoint-trusted'
      readonly binding: ComputationBinding
      readonly checkpointFormat: 'chronolog-checkpoint/v4'
      readonly checkpointRoot: Digest32
      readonly checkpointThroughMs: U64
      readonly claimerPrincipalId: PrincipalId
      readonly claimerRole: 'owner' | 'admin'
      readonly tailFactsReplayed: U64
    }
  | {
      readonly kind: 'committee-attested'
      readonly binding: ComputationBinding
      readonly committeeId: Digest32
      readonly attestedWeight: U64
      readonly totalWeight: U64
      readonly executedThroughMs: U64
      readonly statementHash: Digest32
    }
  | {
      readonly kind: 'challenged'
      readonly binding: ComputationBinding
      readonly status: 'challenge-window-open' | 'disputed' | 'uncontested-expired' | 'slashed'
      readonly challengeWindowEndsMs: U64
      readonly disputeRef?: Digest32
    }
  | {
      readonly kind: 'validity-proven'
      readonly binding: ComputationBinding
      readonly backendId: string
      readonly securityProfile: string
      readonly soundnessModel: ProofSoundnessModel
      readonly relationId: Digest32
      readonly verifierDigest: Digest32
      readonly imageDigest: Digest32
      readonly publicJournalDigest: Digest32
      readonly receiptDigest: Digest32
    }

export interface ContradictionFact {
  readonly contradictedKind: ComputationFact['kind']
  readonly expectedExecutionFrontierHash: Digest32
  readonly observedExecutionFrontierHash: Digest32
  readonly reason: string
}

export interface OrderingEvidence {
  readonly mode: DomainOrderingMode
  readonly faultModel: FinalityFaultModel
  readonly contractHash: Digest32 | null
  /** The final cut (author time) the ordering covers, when the input has one. */
  readonly throughMs: U64 | null
  readonly authorityCutMs: U64
  readonly authorityRoot: Digest32
  readonly statementHash: Digest32 | null
  readonly closedEnvironment: boolean
  readonly stability: StabilityLevel
  readonly halted: boolean
  readonly haltReason?: 'equivocation'
}

export type DisclosureEvidence =
  | { readonly kind: 'public' }
  | { readonly kind: 'group-encrypted'; readonly groupId: string; readonly epoch: U64 }
  | {
      readonly kind: 'selective-prolly'
      readonly prollyRoot: Digest32
      readonly keyMode: 'hash-keyed' | 'order-keyed'
      readonly disclosedKeyCount: number
    }
  | { readonly kind: 'zero-knowledge'; readonly backendId: string; readonly publicJournalDigest: Digest32 }

export type FreshnessSource =
  | 'observed-frontier-sync'
  | 'read-barrier-proof'
  | 'committee-ping'
  | 'local-verification-only'

export interface ReadBarrierObservation {
  readonly kind: 'sync-round' | 'committee-ping' | 'authority-cut'
  readonly barrierId: Digest32
  readonly barrierIssuedAtMs: U64
  readonly observedFrontierHash: Digest32
  readonly observedThroughMs: U64 | null
  readonly satisfiedAtMs: U64
}

export interface LocalFreshnessObservation {
  readonly freshnessSource: FreshnessSource
  readonly verifiedAtClockMs: U64
  readonly frontierObservedAtMs: U64 | null
  readonly observedFrontierHash: Digest32 | null
  /** The final cut (author time) observed at the frontier. */
  readonly observedThroughMs: U64 | null
  readonly readBarrier?: ReadBarrierObservation
}

export interface LocalObservations {
  readonly availabilityFacts: ReadonlySet<AvailabilityClaim>
  readonly availabilityDiagnostic: LocalAvailabilityDiagnostic
  readonly freshness: LocalFreshnessObservation
  readonly localHalt: {
    readonly reason: 'equivocation'
    readonly detectedAtMs: U64
  } | null
}

export interface VerifiedDependency {
  readonly slot: DependencySlot
  readonly status: 'verified' | 'pending' | 'reconciling' | 'missing'
  readonly claim: VerifiedClaim | null
}

export interface VerifiedClaim {
  readonly bundle: ClaimBundle
  readonly bundleDigest: Digest32
  readonly inputFrontierHash: Digest32
  readonly executionFrontierHash: Digest32 | null
  readonly verifiedComputation: ComputationFact | null
  readonly computationFacts: ReadonlySet<ComputationFact>
  readonly contradicted: ContradictionFact | null
  readonly verifiedOrdering: OrderingEvidence
  readonly verifiedDisclosure: DisclosureEvidence
  readonly verifiedDependencies: ReadonlyMap<string, VerifiedDependency>
  readonly localObservations: LocalObservations
}

export interface ClosedVerifiedClaim {
  readonly bundle: ClaimBundle
  readonly bundleDigest: Digest32
  readonly inputFrontierHash: Digest32
  readonly executionFrontierHash: Digest32 | null
  readonly verifiedComputation: ComputationFact | null
  readonly computationFacts: ReadonlySet<ComputationFact>
  readonly contradicted: ContradictionFact | null
  readonly verifiedOrdering: OrderingEvidence
  readonly verifiedDisclosure: DisclosureEvidence
  readonly portableAvailabilityFacts: ReadonlySet<
    Extract<AvailabilityClaim, { readonly kind: 'claim-witness-complete' | 'externally-retained' }>
  >
  readonly verifiedDependencies: ReadonlyMap<string, {
    readonly slot: DependencySlot
    readonly status: 'verified' | 'pending' | 'reconciling' | 'missing'
    readonly claim: ClosedVerifiedClaim | null
  }>
}
export interface ExpectedSubject {
  readonly logId?: Digest32
  readonly domainId?: string
  readonly contractHash?: Digest32
  readonly programHash?: Digest32
  readonly configHash?: Digest32
}

export interface PinnedTrustAnchors {
  readonly recognizedLogs: ReadonlyMap<string, {
    readonly logId: Digest32
    readonly pinnedCommitteeKeys?: readonly Uint8Array[]
    readonly pinnedAuthorityRoot?: Digest32
  }>
  readonly qualifiedProofBackends: ReadonlyMap<string, ProofBackendDescriptor>
}

export interface ClosedPolicyContext {
  readonly expectedSubject: ExpectedSubject
  readonly trustAnchors: PinnedTrustAnchors
  readonly committedTimeMs: U64
  readonly maxDependencyDepth: number
}

export interface ActiveReadBarrier {
  readonly kind: 'sync-round' | 'committee-ping' | 'authority-cut'
  readonly barrierId: Digest32
  readonly issuedAtMs: U64
  readonly minRequiredThroughMs?: U64
}

export interface LocalPolicyContext {
  readonly expectedSubject: ExpectedSubject
  readonly trustAnchors: PinnedTrustAnchors
  readonly verifierClockMs: U64
  readonly activeReadBarrier?: ActiveReadBarrier
  readonly maxDependencyDepth: number
}
export type PolicyObligationSeverity = 'pending' | 'rejected'

export interface PolicyObligation {
  readonly code: string
  readonly severity: PolicyObligationSeverity
  readonly path: string
  readonly detail: string
}

export type PolicyVerdict =
  | { readonly status: 'accepted'; readonly unmetObligations: readonly [] }
  | { readonly status: 'pending'; readonly unmetObligations: readonly PolicyObligation[] }
  | { readonly status: 'rejected'; readonly unmetObligations: readonly PolicyObligation[] }

export type DependencyPolicyTarget<P> =
  | { readonly kind: 'policy'; readonly policy: P }
  | { readonly kind: 'self'; readonly maxDepth: number }

export type ClosedAcceptancePolicy =
  | { readonly kind: 'allOf'; readonly policies: readonly ClosedAcceptancePolicy[] }
  | { readonly kind: 'anyOf'; readonly policies: readonly ClosedAcceptancePolicy[] }
  | {
      readonly kind: 'requireSubject'
      readonly logIds?: readonly Digest32[]
      readonly domainIds?: readonly string[]
      readonly contractHashes?: readonly Digest32[]
      readonly programHashes?: readonly Digest32[]
      readonly configHashes?: readonly Digest32[]
      readonly requireBindingSealed?: boolean
    }
  | {
      readonly kind: 'requireComputation'
      readonly allowed: readonly ComputationFact['kind'][]
      readonly requireGenesisReplay?: boolean
      readonly allowedSoundness?: readonly ProofSoundnessModel[]
      readonly allowedBackends?: readonly string[]
      readonly minCommitteeFraction?: readonly [U64, U64]
      readonly requireUncontestedChallenge?: boolean
    }
  | {
      readonly kind: 'requireOrdering'
      readonly allowedModes?: readonly DomainOrderingMode[]
      readonly allowedFaultModels?: readonly FinalityFaultModel['kind'][]
      /** With `anchor-quorum`: least accepting anchor signers (a notary decides alone with 1). */
      readonly minAnchorQuorum?: U64
      readonly minStability?: StabilityLevel
      readonly requireClosedEnvironment?: boolean
      readonly allowHalted?: boolean
    }
  | {
      readonly kind: 'requirePortableAvailability'
      readonly allowed: readonly ('claim-witness-complete' | 'externally-retained')[]
      readonly minRetentionLeadMs?: U64
    }
  | {
      readonly kind: 'requireDisclosure'
      readonly allowed: readonly DisclosureEvidence['kind'][]
    }
  | {
      readonly kind: 'requireDependenciesSatisfy'
      readonly relations?: readonly DependencyRelation[]
      readonly target: DependencyPolicyTarget<ClosedAcceptancePolicy>
      readonly includeOptional?: boolean
      readonly requireAuthoritySlot?: boolean
    }

export type AcceptancePolicy =
  | ClosedAcceptancePolicy
  | { readonly kind: 'allOf'; readonly policies: readonly AcceptancePolicy[] }
  | { readonly kind: 'anyOf'; readonly policies: readonly AcceptancePolicy[] }
  | {
      readonly kind: 'requireAvailability'
      readonly allowed: readonly AvailabilityClaim['kind'][]
      readonly minRetentionLeadMs?: U64
    }
  | {
      readonly kind: 'requireFreshWithin'
      readonly maxAgeMs: U64
      readonly allowedFreshnessSources?: readonly Exclude<FreshnessSource, 'local-verification-only'>[]
      readonly requireReadBarrier?: boolean
      readonly maxCutLagMs?: U64
    }
  | {
      readonly kind: 'requireDependenciesSatisfy'
      readonly relations?: readonly DependencyRelation[]
      readonly target: DependencyPolicyTarget<AcceptancePolicy>
      readonly includeOptional?: boolean
      readonly requireAuthoritySlot?: boolean
    }

export type PolicyContext = LocalPolicyContext | ClosedPolicyContext

// Phase 0 uses text-keyed maps except where a spec explicitly assigns a tuple.
export function encodeExecutionFrontier(e: ExecutionFrontier): CborVal {
  return toCbor([fixedBytes(e.inputFrontierHash), fixedBytes(e.domainStateRoot), checkedUint(e.statementFuelUsed)])
}
/**
 * The `inputFrontierHash` preimage. A final cut enters through its certificate's ref only:
 * `['final-cut', logId, domainId, orderingMode, contractHash, certificateRef, authorityLink,
 * dependencies, closedEnvironment]`, so Lean treats the ref as an opaque 32-byte input.
 */
export function encodeInputFrontier(f: InputFrontier): CborVal {
  fixedBytes(f.logId)
  checkedUint(f.authorityLink.authorityCutMs)
  fixedBytes(f.authorityLink.authorityRoot)
  if (f.kind === 'final-cut') {
    if (f.contractHash !== null) fixedBytes(f.contractHash)
    return toCbor(['final-cut', f.logId, f.domainId, f.orderingMode, f.contractHash, certificateRefBytes(f.certificate),
      { authorityCutMs: f.authorityLink.authorityCutMs, authorityRoot: f.authorityLink.authorityRoot },
      f.dependencies, f.closedEnvironment])
  }
  fixedBytes(f.inputCommitment)
  checkedUint(f.factCount)
  fixedBytes(f.authorityLink.authorityStatementHash)
  return toCbor(f)
}

export const executionFrontierHash = (e: ExecutionFrontier) => hashDomain('executionFrontier', encodeLedgerCbor(encodeExecutionFrontier(e)))
export const inputFrontierHash = (f: InputFrontier) => hashDomain('inputFrontier', encodeLedgerCbor(encodeInputFrontier(f)))
export const exportPayloadDigest = (p: CborVal) => prefixedHash('chronolog-ledger/export-payload/v1', encodeLedgerCbor(p))
export const exportId = (c: CertifiedExportCore) => prefixedHash('chronolog-ledger/export-core/v1', encodeLedgerCbor(toCbor(c)))
export const COMMITTEE = 'chronolog-ledger/committee/v2'
/** The most members a committee may have: as many as fit in the statement by which it hands over (Spec 06 §1.4). A larger one would find out only when it wants to. */
export const MAX_COMMITTEE = 58
/** Names a committee by the ids and weights of its members. An id is the hash of a key, so the keys need not be in it, and a contract can compute it too. */
export const committeeConfigHash = (c: CommitteeConfig) => sha256(encodeLedgerCbor(toCbor({ [COMMITTEE]: c.members.map(m => ({ id: m.principalId, weight: m.weight })) })))
export const settlementCommitPreimage = (s: CommitSignable) => prefixedHash('chronolog-ledger/qc-commit/v2', encodeLedgerCbor(toCbor(s)))
export const executionAttestationPreimage = (s: ExecutionSignable) => prefixedHash('chronolog-ledger/qc-exec/v2', encodeLedgerCbor(toCbor(s)))
