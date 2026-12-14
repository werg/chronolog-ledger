import type { U256 } from './u256.js'
import type { ProllyProof } from './state-tree.js'
import { array, asRecord, bytes, decodeLedgerCbor, expectTag, record, toCbor, encodeLedgerCbor, type CborVal } from './cbor.js'
import { bytesToU256, checkedUint, u256ToBytes } from './u256.js'
import { fixedBytes, hashDomain, prefixedHash, encodeUtf8LenPrefixed } from './sha256.js'

export type Bytes = Uint8Array
export type CanonicalCborBytes = Bytes
export type ResourceId = Bytes32
export type ObjectId = Bytes32
export interface ObjectRef { objectId: ObjectId; version: U64 }

export interface VerifiedFact {
  readonly factId: Digest32
  readonly principalId: PrincipalId
  readonly authorTime: U64 | null
  readonly intent?: TransitionIntent
  readonly agreements?: readonly SignedBilateralAgreement[]
  readonly exports?: readonly CertifiedExport[]
  readonly payload?: Uint8Array
}
export interface SettlementTrackerSnapshot {
  readonly height: U64
  readonly epoch: U64
  readonly statementHash: Digest32
  readonly recoveryFence: U64
  readonly halted: boolean
  readonly prefixProtection: PrefixProtectionMode
}

// Spec 02. A verified input is distinct from the commitment to that input.
export type Digest32 = Uint8Array

export type PrincipalId = Digest32

export type U64 = bigint

export interface VerifiedAuthorityCut {
  readonly authorityHeight: U64
  readonly authorityStatementHash: Digest32
  readonly authorityRoot: Digest32
  readonly authorityTimeMs: U64
  readonly authorityAssurance:
    | 'local-replay'
    | 'checkpoint-trusted'
    | 'committee-exec-cert'
    | 'validity-proof'
}

export interface CommittedDependencyLinks {
  readonly localViews?: Readonly<Record<string, { readonly height: U64; readonly viewRoot: Digest32 }>>
  readonly foreignImports?: Readonly<Record<string, {
    readonly logId: Digest32
    readonly domainId: string
    readonly height: U64
    readonly statementHash: Digest32
    readonly domainStateRoot: Digest32
  }>>
}

/**
 * An advance of a domain's anchor-final prefix. The runtime builds it only after checking the
 * signers' anchor chains against the domain's genesis policy and deciding the cut
 * (`decideFinalPrefix`); nothing here is taken from a single notary or service.
 */
export interface VerifiedFinalPrefix {
  readonly kind: 'final-prefix'
  readonly logId: Digest32
  readonly domainId: string
  /** `anchorPolicyHash` of the domain's genesis settlement policy. */
  readonly policyHash: Digest32
  /** The domain is final through this author time. It never moves backwards. */
  readonly finalThroughMs: U64
  /** Commitment to this advance: predecessor, policy, cut, signer tips and newly final fact ids. */
  readonly statementHash: Digest32
  readonly predecessorHash: Digest32 | null
  /** Facts accepted since the predecessor, with author time at or before the cut, in authored order. */
  readonly orderedFacts: readonly VerifiedFact[]
  readonly authorityCut: VerifiedAuthorityCut
  readonly dependencies: CommittedDependencyLinks
}

export interface VerifiedSettlementBatch {
  readonly kind: 'settlement-batch'
  readonly logId: Digest32
  readonly domainId: string
  readonly contractHash: Digest32
  readonly epoch: U64
  readonly height: U64
  readonly statementHash: Digest32
  readonly predecessorHash: Digest32 | null
  readonly orderedFacts: readonly VerifiedFact[]
  readonly inputCommitment?: Digest32
  readonly effectiveTimeMs: U64
  readonly authoredThroughMs: U64 | null
  readonly authorityCut: VerifiedAuthorityCut
  readonly dependencies: CommittedDependencyLinks
}

export interface ProvisionalOverlay {
  readonly kind: 'provisional-overlay'
  readonly logId: Digest32
  readonly domainId: string
  readonly baseFrontierHash: Digest32 | null
  readonly overlayFacts: readonly VerifiedFact[]
  readonly provisionalObservedAtMs: U64
  readonly authorityCut: VerifiedAuthorityCut
  readonly dependencies: CommittedDependencyLinks
}

export type VerifiedDomainInput =
  | VerifiedFinalPrefix
  | VerifiedSettlementBatch
  | ProvisionalOverlay

export interface CommittedAuthorityLink {
  readonly authorityHeight: U64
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

export interface FinalPrefixInput {
  readonly kind: 'final-prefix'
  readonly logId: Digest32
  readonly domainId: string
  readonly orderingMode: 'authored-crdt' | 'settled-sequence'
  readonly policyHash: Digest32
  readonly finalThroughMs: U64
  readonly statementHash: Digest32
  readonly predecessorHash: Digest32 | null
  readonly inputCommitment: Digest32
  readonly factCount: U64
  readonly authorityLink: CommittedAuthorityLink
  readonly dependencies: CommittedDependencyLinks
  readonly closedEnvironment: boolean
}

export interface SettlementBatchInput {
  readonly kind: 'settlement-batch'
  readonly logId: Digest32
  readonly domainId: string
  readonly orderingMode: 'authored-crdt' | 'settled-sequence'
  readonly contractHash: Digest32
  readonly epoch: U64
  readonly height: U64
  readonly statementHash: Digest32
  readonly predecessorHash: Digest32 | null
  readonly inputCommitment: Digest32
  readonly factCount: U64
  readonly effectiveTimeMs: U64
  readonly throughMs: U64 | null
  readonly authorityLink: CommittedAuthorityLink
  readonly dependencies: CommittedDependencyLinks
  readonly closedEnvironment: boolean
}

export interface CausalObjectCutInput {
  readonly kind: 'causal-object-cut'
  readonly status: 'reserved-inactive'
  readonly logId: Digest32
  readonly domainId: string
  readonly orderingMode: 'causal-object'
  readonly epoch: U64
  readonly sharedHeight: U64 | null
  readonly causalFrontierRoot: Digest32
  readonly factCount: U64
  readonly authorityLink: CommittedAuthorityLink
  readonly dependencies: CommittedDependencyLinks
  readonly closedEnvironment: boolean
}

export type InputFrontier =
  | ProvisionalOverlayInput
  | FinalPrefixInput
  | SettlementBatchInput
  | CausalObjectCutInput

export interface DomainHeader {
  readonly logId: Digest32
  readonly domainId: string
  readonly paramsRoot: Digest32 | null
  readonly topicsRoot: Digest32 | null
  readonly prefixBindingsRoot: Digest32 | null
  readonly headsRoot: Digest32 | null
  readonly sealsRoot: Digest32 | null
  readonly requestRoot: Digest32 | null
  readonly receiptsRoot: Digest32 | null
}

export interface ExecutionFrontier {
  readonly inputFrontierHash: Digest32
  readonly domainStateRoot: Digest32
  readonly statementFuelUsed: U64
}
export type InputCertification =
  | { readonly kind: 'none' }
  /** The policy signers' anchor chains that decide the cut (`encodeAnchorChains`). */
  | { readonly kind: 'anchor-final'; readonly policyHash: Digest32; readonly anchorsCbor: Uint8Array }
  | {
      readonly kind: 'committee-quorum'
      readonly statementCbor: Uint8Array
      readonly quorumCertCbor: Uint8Array
    }
  | {
      readonly kind: 'ownership-cert-reserved'
      readonly status: 'reserved-inactive'
    }

export type ExecutionCertification =
  | { readonly kind: 'none' }
  | { readonly kind: 'local-replay'; readonly verifiedAtMs: U64 }
  | {
      readonly kind: 'checkpoint-claim'
      readonly checkpointFormat: 'chronolog-checkpoint/v3'
      readonly claimCbor: Uint8Array
    }
  | {
      readonly kind: 'committee-exec-cert'
      readonly atInputHeight: U64
      readonly signedAtHeight: U64
      readonly quorumCertCbor: Uint8Array
    }
  | {
      readonly kind: 'derivation-challengeable'
      readonly derivationHash: Digest32
      readonly challengeWindowClosedAtHeight?: U64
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
  | 'causal-object'
export type PrefixProtectionMode =
  | 'none'
  | 'all-certified-prefixes'

export interface TakeoverClause {
  readonly prefixProtection: PrefixProtectionMode
  readonly governedSigners: ReadonlyMap<string, U64>
  readonly governedThreshold: U64
  readonly timedStandbys?: ReadonlySet<string>
  readonly timedDelayMs?: U64
}
export interface CheckpointHeadsDetail {
  readonly topicLastOpsRoot: Digest32 | null
  readonly authorLastOpsRoot: Digest32 | null
}

export interface CheckpointHeaderV3 {
  readonly format: 'chronolog-checkpoint/v3'
  readonly logId: Digest32
  readonly domainId: string
  readonly orderingMode: 'authored-crdt' | 'settled-sequence'
  readonly inputFrontier: InputFrontier
  readonly executionFrontier: ExecutionFrontier
  readonly domainHeader: DomainHeader
  readonly headsDetail: CheckpointHeadsDetail
  readonly entryCount: U64
  readonly lastAuthorKey?: {
    readonly effectiveTimeMs: U64
    readonly factId: Digest32
  }
  readonly withdrawnCount: U64
  readonly withdrawnRoot: Digest32 | null
  readonly trackerSnapshot: SettlementTrackerSnapshot
  readonly nodes: readonly Digest32[]
}
export interface BatchInterruptionCursor {
  readonly logId: Digest32
  readonly domainId: string
  readonly statementHash: Digest32
  readonly epoch: U64
  readonly height: U64
  readonly batchOffset: number
  readonly remainingStatementFuel: U64
  readonly statementFuelUsed: U64
  readonly authorityCut: VerifiedAuthorityCut
  readonly preFactExecutionFrontier: ExecutionFrontier
}

export interface FoldInterruption {
  reason: 'missing-content'
  missing: readonly string[]
  cursor?: BatchInterruptionCursor
}
export class FoldInterruptedError extends Error {
  readonly reason: FoldInterruption['reason']
  readonly missing: readonly string[]
  readonly cursor?: BatchInterruptionCursor
  constructor(details: FoldInterruption) {
    super(details.reason)
    this.name = 'FoldInterruptedError'
    this.reason = details.reason
    this.missing = [...details.missing]
    this.cursor = details.cursor
  }
}
export class HostFaultError extends Error {
  constructor(message: string, options?: ErrorOptions) {
    super(message, options)
    this.name = 'HostFaultError'
  }
}

// Spec 03. All quantities are bigint in memory and bstr(32) on the wire.
export interface ResourceDescriptor {
  resourceId: Bytes32
  kind: 'fungible' | 'non-fungible'
  originLogId: Bytes32
  originDomainId: string
  issuerPrincipalId: Bytes32
  salt: Bytes32
  displayDecimals: number
  supplyPolicy: 'fixed-genesis' | 'capability-controlled' | 'capped'
  maxSupply: U256 | null
  policyPredicateRef: CasRef | null
  metadataDigest: Bytes32
}
export type ProllyRoot = Bytes32 | null
export type LedgerTopicState = readonly [
  objectsRoot: ProllyRoot,
  consumedRoot: ProllyRoot,
  resourceDefinitionsRoot: ProllyRoot,
  supplyRoot: ProllyRoot,
  allowancesRoot: ProllyRoot,
  mintedNftsRoot: ProllyRoot,
  outboxRoot: ProllyRoot,
]
export interface OutboxRecord {
  effectId: Bytes32
  txId: Bytes32
  logId: Bytes32
  domainId: string
  settledHeight: U64
  batchIndex: number
  effectiveTimeMs: U64
  effectKind: string
  payload: CanonicalCborBytes
  payloadDigest: Bytes32
}
export type OwnershipGuard =
  | { kind: 'immutable' }
  | { kind: 'ownedByPrincipal'; principalId: Bytes32 }
  | {
      kind: 'ownedByPredicate'
      predicateRef: CasRef
      paramsDigest: Bytes32
      checkOnInit: boolean
    }
  | {
      kind: 'sharedByPredicate'
      domainId: string
      predicateRef: CasRef
      paramsDigest: Bytes32
    }
export interface ResourceEntry {
  resourceId: Bytes32
  fungibleAmount: U256
}

export interface VersionedObject {
  objectId: Bytes32
  version: U64
  domainId: string
  ownership: OwnershipGuard
  resources: ResourceEntry[]
  datum: CanonicalCborBytes
  capability: CapabilityPayload | null
  provenance: {
    originLogId: Bytes32
    originDomainId: string
    createdTxId: Bytes32
  }
}
export type CapabilityKind =
  | { kind: 'MintCap'; resourceIds: Bytes32[] }
  | { kind: 'BurnCap'; resourceIds: Bytes32[] }
  | { kind: 'SpendCap'; grantorPrincipalId: Bytes32; resourceIds: Bytes32[]; allowedRecipients: Bytes32[] | null }
  | { kind: 'ReleaseCap'; targetObjectId: Bytes32 | null; boundAgreementDigest: Bytes32 | null }
export interface TemporalBound {
  validFromHeight: U64 | null
  expiresAtHeight: U64 | null
  expiresAtAuthorityHeight: U64 | null
}

export interface RevocationAnchor {
  authorityLogId: Bytes32
  revocationKey: Bytes32
  minAuthorityHeight: U64
}

export interface CapabilityPayload {
  capId: Bytes32
  spec: CapabilityKind
  quantitativeCap: {
    remaining: U256
    maxPerTx: U256
  } | null
  temporalBound: TemporalBound
  revocationAnchor: RevocationAnchor
  delegationDepth: number
}
export type ProposedIdentity =
  | { kind: 'fresh' }
  | { kind: 'successor'; inputIndex: number }
export type OutputObjectRef =
  | { kind: 'existing'; objectRef: ObjectRef }
  | { kind: 'outputOrdinal'; index: number }
export interface ProposedObject {
  identity: ProposedIdentity
  ownership: OwnershipGuard
  resources: ResourceEntry[]
  datum: CanonicalCborBytes
  capability: CapabilityPayload | null
}

export type ReadOnlyRef =
  | { kind: 'object'; objectRef: ObjectRef }
  | { kind: 'certified-export'; certifiedExportId: Bytes32 }

export interface ResourceDelta {
  resourceId: Bytes32
  direction: 'mint' | 'burn'
  fungibleAmount: U256
  authorizingCapRef: ObjectRef
}

export type PredicateTarget =
  | { kind: 'input'; index: number }
  | { kind: 'output'; index: number }
  | { kind: 'resourceDelta'; index: number }
export interface TargetedRedeemer {
  target: PredicateTarget
  redeemer: CanonicalCborBytes
  fuelLimit: U64
}

export interface IntentBody {
  logId: Bytes32
  domainId: string
  authorityHeight: U64
  requiredSigners: Bytes32[]
  consumedInputs: ObjectRef[]
  readOnlyRefs: ReadOnlyRef[]
  proposedOutputs: ProposedObject[]
  resourceDeltas: ResourceDelta[]
  redeemersByTarget: TargetedRedeemer[]
  declaredBounds: {
    maxFuel: U64
    maxOutputs: number
    maxDatumBytes: number
    validFromHeight: U64 | null
    validUntilHeight: U64 | null
  }
  commandId: Bytes32 | null
}

export interface TransitionIntent {
  body: IntentBody
  signatures: Bytes[]
}
export interface EscrowDatum {
  agreementDigest: Bytes32
  buyer: Bytes32
  seller: Bytes32
  arbiter: Bytes32 | null
  resourceId: Bytes32
  amount: U256
  deadlineMs: U64
}

export type EscrowRedeemer =
  | { kind: 'Init' }
  | { kind: 'Release'; agreementSignedByBoth: boolean }
  | { kind: 'Refund' }
export interface SettledAllowanceState {
  allowanceId: Bytes32
  parentLogId: Bytes32
  parentDomainId: string
  targetScope: {
    logId: Bytes32
    domainId: string
  }
  grantorPrincipalId: Bytes32
  delegate: Bytes32
  resourceId: Bytes32
  grantEpoch: U64
  originalBudget: U256
  remaining: U256
  nextSequence: U64
  acceptedSpendHash: Bytes32
  expiryHeight: U64
  graceWindowHeights: U64
  closed: boolean
}

export interface AllowanceSpendBody {
  allowanceId: Bytes32
  parentLogId: Bytes32
  parentDomainId: string
  grantEpoch: U64
  sequence: U64
  prevSpendHash: Bytes32
  recipientPrincipalId: Bytes32
  amount: U256
  remainingAfter: U256
  memoDigest: Bytes32 | null
}

export interface LocalAllowanceSpend {
  body: AllowanceSpendBody
  delegateSig: Bytes
}

export interface ConsumedMarker { txId: Bytes32; factId: Bytes32; settledHeight: U64; batchIndex: number }
export interface SupplyRecord { resourceId: ResourceId; totalMinted: U256; totalBurned: U256; circulating: U256 }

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
  readonly sourceTable: 'objects' | 'outbox'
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

export interface ExportCommitmentOpening {
  readonly domainHeader: DomainHeader
  readonly topicProof: ProllyProof
  readonly ledgerTopicState: LedgerTopicState
  readonly stateProof: ProllyProof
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
  readonly qcKind: 'commit' | 'readiness' | 'execution'
  readonly committeeConfigHash: Bytes32
  readonly signerBitmap: Uint8Array
  readonly signatures: readonly Uint8Array[]
}
export interface BilateralAgreementCore {
  readonly documentDigest: Bytes32
  readonly documentRef: CasRef | null
  readonly buyer: Bytes32
  readonly seller: Bytes32
  readonly arbiter: Bytes32 | null
  readonly targetLogId: Bytes32
  readonly targetDomainId: string
  readonly authorityHeight: U64
  readonly resourceId: Bytes32
  readonly amount: U256
  readonly deadlineMs: U64
}

export interface SignedBilateralAgreement {
  readonly core: BilateralAgreementCore
  readonly agreementDigest: Bytes32
  readonly buyerSig: Uint8Array
  readonly sellerSig: Uint8Array
}

export interface CommitSignable {
  readonly logId: Bytes32
  readonly domainId: string
  readonly contractHash: Bytes32
  readonly committeeConfigHash: Bytes32
  readonly epoch: U64
  readonly height: U64
  readonly statementHash: Bytes32
  readonly inputFrontierHash: Bytes32
  readonly predecessorHash: Bytes32 | null
}

export interface ReadinessSignable {
  readonly logId: Bytes32
  readonly domainId: string
  readonly predecessorContractHash: Bytes32
  readonly successorContractHash: Bytes32
  readonly successorCommitteeConfigHash: Bytes32
  readonly successorEpoch: U64
  readonly activationHeight: U64
  readonly transitionStatementHash: Bytes32
}

export interface ExecutionSignable {
  readonly logId: Bytes32
  readonly domainId: string
  readonly contractHash: Bytes32
  readonly committeeConfigHash: Bytes32
  readonly epoch: U64
  readonly atInputHeight: U64
  readonly signedAtHeight: U64
  readonly executedInputFrontierHash: Bytes32
  readonly executionFrontierHash: Bytes32
  readonly domainStateRoot: Bytes32
}

export type SettlementSignable = CommitSignable | ReadinessSignable | ExecutionSignable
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
      readonly policy: 'notary' | 'owners' | 'committee'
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
  readonly epoch: U64
  readonly programHash: Digest32
  readonly configHash: Digest32
  readonly bindingSealed: boolean
  readonly authorityHeight: U64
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
      readonly checkpointHeight: U64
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
            readonly publicationHeight: U64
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
  readonly epoch: U64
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
      readonly checkpointFormat: 'chronolog-checkpoint/v3'
      readonly checkpointRoot: Digest32
      readonly checkpointHeight: U64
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
      readonly signedAtHeight: U64
      readonly statementHash: Digest32
    }
  | {
      readonly kind: 'challenged'
      readonly binding: ComputationBinding
      readonly status: 'challenge-window-open' | 'disputed' | 'uncontested-expired' | 'slashed'
      readonly challengeWindowEndsHeight: U64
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
  readonly epoch: U64
  readonly height: U64 | null
  readonly authorityHeight: U64
  readonly authorityRoot: Digest32
  readonly statementHash: Digest32 | null
  readonly recoveryFence: U64
  readonly protectCertifiedPrefix: boolean
  readonly closedEnvironment: boolean
  readonly stability: StabilityLevel
  readonly halted: boolean
  readonly haltReason?: 'equivocation' | 'takeover-conflict'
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
  readonly kind: 'sync-round' | 'committee-ping' | 'authority-height'
  readonly barrierId: Digest32
  readonly barrierIssuedAtMs: U64
  readonly observedFrontierHash: Digest32
  readonly observedHeight: U64 | null
  readonly satisfiedAtMs: U64
}

export interface LocalFreshnessObservation {
  readonly freshnessSource: FreshnessSource
  readonly verifiedAtClockMs: U64
  readonly frontierObservedAtMs: U64 | null
  readonly observedFrontierHash: Digest32 | null
  readonly observedHeight: U64 | null
  readonly readBarrier?: ReadBarrierObservation
}

export interface LocalObservations {
  readonly availabilityFacts: ReadonlySet<AvailabilityClaim>
  readonly availabilityDiagnostic: LocalAvailabilityDiagnostic
  readonly freshness: LocalFreshnessObservation
  readonly localTrackerHalt: {
    readonly reason: 'equivocation' | 'takeover-conflict'
    readonly detectedAtHeight: U64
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
  readonly committedHeight: U64
  readonly maxDependencyDepth: number
}

export interface ActiveReadBarrier {
  readonly kind: 'sync-round' | 'committee-ping' | 'authority-height'
  readonly barrierId: Digest32
  readonly issuedAtMs: U64
  readonly minRequiredHeight?: U64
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
      /** With `anchor-quorum`, the settlement policies accepted (default: any). */
      readonly allowedAnchorPolicies?: readonly ('notary' | 'owners' | 'committee')[]
      readonly minStability?: StabilityLevel
      readonly requireClosedEnvironment?: boolean
      readonly requireProtectCertifiedPrefix?: boolean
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
      readonly maxHeightLag?: U64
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
function checkRef(r: ObjectRef) {
  fixedBytes(r.objectId)
  checkedUint(r.version)
}
function checkCas(ref: CasRef | null) {
  if (ref === null) return
  if (ref.length !== 2 || ref[0] !== 'cas') throw new TypeError('CasRef')
  fixedBytes(ref[1])
}
function checkIndex(index: number, max = 0xffffffff) {
  if (!Number.isInteger(index) || index < 0 || index > max) throw new RangeError('invalid index')
}
function wireCapability(c: CapabilityPayload | null) {
  if (c === null) return null
  fixedBytes(c.capId)
  fixedBytes(c.revocationAnchor.authorityLogId)
  fixedBytes(c.revocationAnchor.revocationKey)
  checkedUint(c.revocationAnchor.minAuthorityHeight)
  checkIndex(c.delegationDepth, 255)
  for (const n of Object.values(c.temporalBound)) if (n !== null) checkedUint(n)
  if ('resourceIds' in c.spec) c.spec.resourceIds.forEach(id => fixedBytes(id))
  if (c.spec.kind === 'SpendCap') {
    fixedBytes(c.spec.grantorPrincipalId)
    c.spec.allowedRecipients?.forEach(id => fixedBytes(id))
  }
  if (c.spec.kind === 'ReleaseCap') {
    if (c.spec.targetObjectId !== null) fixedBytes(c.spec.targetObjectId)
    if (c.spec.boundAgreementDigest !== null) fixedBytes(c.spec.boundAgreementDigest)
  }
  const q = c.quantitativeCap
  return { ...c, quantitativeCap: q && { remaining: u256ToBytes(q.remaining), maxPerTx: u256ToBytes(q.maxPerTx) } }
}
function wireObject(obj: VersionedObject | ProposedObject) {
  const g = obj.ownership
  if (g.kind === 'ownedByPrincipal') fixedBytes(g.principalId)
  if (g.kind === 'sharedByPredicate' || g.kind === 'ownedByPredicate') {
    checkCas(g.predicateRef)
    fixedBytes(g.paramsDigest)
  }
  if ('identity' in obj && obj.identity.kind === 'successor') checkIndex(obj.identity.inputIndex)
  const resources = obj.resources.map(r => ({
    ...r, resourceId: fixedBytes(r.resourceId), fungibleAmount: u256ToBytes(r.fungibleAmount),
  }))
  return { ...obj, resources, capability: wireCapability(obj.capability) }
}
export function encodeVersionedObject(obj: VersionedObject): CborVal {
  checkRef(obj)
  fixedBytes(obj.provenance.originLogId)
  fixedBytes(obj.provenance.createdTxId)
  return toCbor(wireObject(obj))
}
export function encodeIntentBody(body: IntentBody): CborVal {
  fixedBytes(body.logId)
  checkedUint(body.authorityHeight)
  if (body.commandId !== null) fixedBytes(body.commandId)
  body.requiredSigners.forEach(id => fixedBytes(id))
  body.consumedInputs.forEach(checkRef)
  for (const r of body.readOnlyRefs) {
    if (r.kind === 'object') checkRef(r.objectRef)
    else fixedBytes(r.certifiedExportId)
  }
  for (const r of body.redeemersByTarget) {
    checkIndex(r.target.index)
    checkedUint(r.fuelLimit)
  }
  const b = body.declaredBounds
  checkIndex(b.maxOutputs, 65535)
  checkIndex(b.maxDatumBytes)
  checkedUint(b.maxFuel)
  if (b.validFromHeight !== null) checkedUint(b.validFromHeight)
  if (b.validUntilHeight !== null) checkedUint(b.validUntilHeight)
  return toCbor({
    ...body,
    proposedOutputs: body.proposedOutputs.map(wireObject),
    resourceDeltas: body.resourceDeltas.map(d => {
      checkRef(d.authorizingCapRef)
      return { ...d, resourceId: fixedBytes(d.resourceId), fungibleAmount: u256ToBytes(d.fungibleAmount) }
    }),
  })
}
export function encodeAgreementCore(core: BilateralAgreementCore): CborVal {
  for (const id of [core.documentDigest, core.targetLogId, core.buyer, core.seller, core.resourceId]) fixedBytes(id)
  if (core.arbiter !== null) fixedBytes(core.arbiter)
  checkCas(core.documentRef)
  checkedUint(core.authorityHeight)
  checkedUint(core.deadlineMs)
  return toCbor({ ...core, amount: u256ToBytes(core.amount) })
}
export function encodeEscrowDatum(d: EscrowDatum): CborVal {
  for (const id of [d.agreementDigest, d.buyer, d.seller, d.resourceId]) fixedBytes(id)
  return toCbor({ ...d, amount: u256ToBytes(d.amount), deadlineMs: checkedUint(d.deadlineMs),
    arbiter: d.arbiter === null ? null : [1, fixedBytes(d.arbiter)] })
}
export function encodeEscrowRedeemer(r: EscrowRedeemer): CborVal {
  return toCbor([r.kind, r.kind === 'Release' ? { agreementSignedByBoth: r.agreementSignedByBoth } : { _unit: true }])
}
export function encodeOutboxRecord(r: OutboxRecord): CborVal {
  for (const id of [r.effectId, r.txId, r.logId, r.payloadDigest]) fixedBytes(id)
  checkIndex(r.batchIndex)
  checkedUint(r.settledHeight)
  checkedUint(r.effectiveTimeMs)
  return toCbor(r)
}
export function encodeDomainHeader(h: DomainHeader): CborVal {
  return toCbor([fixedBytes(h.logId), h.domainId, ...[h.paramsRoot, h.topicsRoot, h.prefixBindingsRoot,
    h.headsRoot, h.sealsRoot, h.requestRoot, h.receiptsRoot].map(r => r === null ? null : fixedBytes(r))])
}
export function encodeLedgerTopicState(state: LedgerTopicState): CborVal {
  if (state.length !== 7) throw new RangeError('LedgerTopicState')
  return toCbor(state.map(r => r === null ? null : fixedBytes(r)))
}
export function encodeExecutionFrontier(e: ExecutionFrontier): CborVal {
  return toCbor([fixedBytes(e.inputFrontierHash), fixedBytes(e.domainStateRoot), checkedUint(e.statementFuelUsed)])
}
export function encodeInputFrontier(f: InputFrontier): CborVal {
  if (f.kind === 'causal-object-cut') throw new TypeError('ordering:reserved')
  fixedBytes(f.logId)
  fixedBytes(f.inputCommitment)
  checkedUint(f.factCount)
  checkedUint(f.authorityLink.authorityHeight)
  fixedBytes(f.authorityLink.authorityRoot)
  fixedBytes(f.authorityLink.authorityStatementHash)
  if (f.kind !== 'provisional-overlay') {
    fixedBytes(f.statementHash)
    if (f.predecessorHash !== null) fixedBytes(f.predecessorHash)
  }
  if (f.kind === 'settlement-batch') {
    fixedBytes(f.contractHash)
    checkedUint(f.height)
    checkedUint(f.epoch)
    checkedUint(f.effectiveTimeMs)
    if (f.orderingMode === 'settled-sequence' && f.throughMs !== null) throw new TypeError('SETTLED_SEQUENCE_FORBIDS_THROUGH_MS')
  }
  return toCbor(f)
}
export function encodeCheckpointHeaderV3(h: CheckpointHeaderV3): CborVal {
  const { executionFrontier, domainHeader, ...fields } = h
  return { tag: 'map', entries: [
    ...Object.entries(fields).map(([k, v]): [CborVal, CborVal] => [toCbor(k), toCbor(v)]),
    [toCbor('executionFrontier'), encodeExecutionFrontier(executionFrontier)],
    [toCbor('domainHeader'), encodeDomainHeader(domainHeader)],
  ] }
}

export const domainStateRoot = (h: DomainHeader) => hashDomain('domainHeader', encodeLedgerCbor(encodeDomainHeader(h)))
export const ledgerTopicDigest = (s: LedgerTopicState) => hashDomain('ledgerTopic', encodeLedgerCbor(encodeLedgerTopicState(s)))
export const executionFrontierHash = (e: ExecutionFrontier) => hashDomain('executionFrontier', encodeLedgerCbor(encodeExecutionFrontier(e)))
export const inputFrontierHash = (f: InputFrontier) => hashDomain('inputFrontier', encodeLedgerCbor(encodeInputFrontier(f)))
export const txId = (body: IntentBody) => prefixedHash('chronolog-ledger/tx/v1', encodeLedgerCbor(encodeIntentBody(body)))
export const agreementDigest = (a: BilateralAgreementCore) =>
  prefixedHash('chronolog-ledger/agreement/v1', encodeLedgerCbor(encodeAgreementCore(a)))
export const exportPayloadDigest = (p: CborVal) => prefixedHash('chronolog-ledger/export-payload/v1', encodeLedgerCbor(p))
export const exportId = (c: CertifiedExportCore) => prefixedHash('chronolog-ledger/export-core/v1', encodeLedgerCbor(toCbor(c)))
export const committeeConfigHash = (c: CommitteeConfig) => prefixedHash('chronolog-ledger/committee/v1', encodeLedgerCbor(toCbor(c)))
export const settlementCommitPreimage = (s: CommitSignable) => prefixedHash('chronolog-ledger/qc-commit/v1', encodeLedgerCbor(toCbor(s)))
export const settlementReadinessPreimage = (s: ReadinessSignable) => prefixedHash('chronolog-ledger/qc-readiness/v1', encodeLedgerCbor(toCbor(s)))
export const executionAttestationPreimage = (s: ExecutionSignable) => prefixedHash('chronolog-ledger/qc-exec/v1', encodeLedgerCbor(toCbor(s)))
export function requestKey(body: IntentBody): Bytes32 | null {
  return body.commandId === null ? null : prefixedHash('chronolog-ledger/request/v1', fixedBytes(body.logId),
    encodeUtf8LenPrefixed(body.domainId), encodeLedgerCbor(array(body.requiredSigners.map(bytes))), fixedBytes(body.commandId))
}

export function encodeTransitionIntent(intent: TransitionIntent): CborVal {
  return record({ body: encodeIntentBody(intent.body), signatures: array(intent.signatures.map(s => bytes(fixedBytes(s, 3309)))) })
}
export function encodeSignedBilateralAgreement(a: SignedBilateralAgreement): CborVal {
  return record({ core: encodeAgreementCore(a.core), agreementDigest: bytes(fixedBytes(a.agreementDigest)),
    buyerSig: bytes(fixedBytes(a.buyerSig, 3309)), sellerSig: bytes(fixedBytes(a.sellerSig, 3309)) })
}

// Schema readers reject extra fields as well as missing fields. In particular,
// a principal guard carrying an additional predicate cannot be projected away.
type Reader<T> = (v: CborVal) => T
function fields<T extends object>(schema: { [K in keyof T]-?: Reader<T[K]> }): Reader<T> {
  const keys = Object.keys(schema) as (keyof T & string)[]
  return value => {
    const r = asRecord(value)
    if (Object.keys(r).length !== keys.length) throw new TypeError('unexpected field count')
    const result = {} as T
    for (const k of keys) {
      if (!Object.hasOwn(r, k)) throw new TypeError('missing field ' + k)
      result[k] = schema[k](r[k]!)
    }
    return result
  }
}
function oneOf<const T extends readonly string[]>(...choices: T): Reader<T[number]> {
  return v => {
    const name = expectTag(v, 'text').value
    if (!choices.includes(name)) throw new TypeError('unexpected tag')
    return name
  }
}
function nullable<T>(read: Reader<T>): Reader<T | null> {
  return v => v.tag === 'null' ? null : read(v)
}
function list<T>(read: Reader<T>): Reader<T[]> {
  return v => expectTag(v, 'array').items.map(read)
}
const raw: Reader<Bytes> = v => expectTag(v, 'bytes').value
const digest: Reader<Bytes32> = v => fixedBytes(raw(v))
const signature: Reader<Bytes> = v => fixedBytes(raw(v), 3309)
const amount: Reader<U256> = v => bytesToU256(raw(v))
const str: Reader<string> = v => expectTag(v, 'text').value
const u64: Reader<U64> = v => checkedUint(expectTag(v, 'uint').value)
const indexReader = (max: number): Reader<number> => v => {
  const n = Number(u64(v))
  checkIndex(n, max)
  return n
}
const u32 = indexReader(0xffffffff)
const canonical: Reader<Bytes> = v => {
  const data = raw(v)
  decodeLedgerCbor(data)
  return data
}
const cas: Reader<CasRef> = v => {
  const entries = expectTag(v, 'array').items
  if (entries.length !== 2 || str(entries[0]!) !== 'cas') throw new TypeError('invalid CasRef')
  return ['cas', digest(entries[1]!)]
}
const readRef = fields<ObjectRef>({ objectId: digest, version: u64 })
const readOwnership: Reader<OwnershipGuard> = v => {
  switch (str(asRecord(v).kind!)) {
    case 'immutable': return fields({ kind: oneOf('immutable') })(v)
    case 'ownedByPrincipal': return fields({ kind: oneOf('ownedByPrincipal'), principalId: digest })(v)
    case 'ownedByPredicate': return fields({ kind: oneOf('ownedByPredicate'), predicateRef: cas, paramsDigest: digest,
      checkOnInit: x => expectTag(x, 'bool').value })(v)
    case 'sharedByPredicate': return fields({ kind: oneOf('sharedByPredicate'), predicateRef: cas, paramsDigest: digest, domainId: str })(v)
    default: throw new TypeError('invalid ownership')
  }
}
const readCapSpec: Reader<CapabilityKind> = v => {
  switch (str(asRecord(v).kind!)) {
    case 'MintCap': return fields({ kind: oneOf('MintCap'), resourceIds: list(digest) })(v)
    case 'BurnCap': return fields({ kind: oneOf('BurnCap'), resourceIds: list(digest) })(v)
    case 'SpendCap': return fields({ kind: oneOf('SpendCap'), grantorPrincipalId: digest, resourceIds: list(digest),
      allowedRecipients: nullable(list(digest)) })(v)
    case 'ReleaseCap': return fields({ kind: oneOf('ReleaseCap'), targetObjectId: nullable(digest),
      boundAgreementDigest: nullable(digest) })(v)
    default: throw new TypeError('unsupported capability')
  }
}
const readCapability = fields<CapabilityPayload>({
  capId: digest, spec: readCapSpec, delegationDepth: indexReader(255),
  revocationAnchor: fields<RevocationAnchor>({ authorityLogId: digest, revocationKey: digest, minAuthorityHeight: u64 }),
  temporalBound: fields<TemporalBound>({ validFromHeight: nullable(u64), expiresAtHeight: nullable(u64), expiresAtAuthorityHeight: nullable(u64) }),
  quantitativeCap: nullable(fields<{ remaining: U256; maxPerTx: U256 }>({ remaining: amount, maxPerTx: amount })),
})
const commonObject = {
  ownership: readOwnership, resources: list(fields<ResourceEntry>({ resourceId: digest, fungibleAmount: amount })),
  datum: canonical, capability: nullable(readCapability),
}
const readObject = fields<VersionedObject>({
  ...commonObject, objectId: digest, version: u64, domainId: str,
  provenance: fields<VersionedObject['provenance']>({ originLogId: digest, originDomainId: str, createdTxId: digest }),
})
const readOutput = fields<ProposedObject>({
  ...commonObject, identity: v => str(asRecord(v).kind!) === 'fresh'
    ? fields({ kind: oneOf('fresh') })(v) : fields({ kind: oneOf('successor'), inputIndex: u32 })(v),
})
const readReadonlyRef: Reader<ReadOnlyRef> = v => str(asRecord(v).kind!) === 'object'
  ? fields({ kind: oneOf('object'), objectRef: readRef })(v)
  : fields({ kind: oneOf('certified-export'), certifiedExportId: digest })(v)
const readBody = fields<IntentBody>({
  logId: digest, domainId: str, authorityHeight: u64, commandId: nullable(digest),
  requiredSigners: list(digest), consumedInputs: list(readRef), readOnlyRefs: list(readReadonlyRef),
  proposedOutputs: list(readOutput),
  resourceDeltas: list(fields<ResourceDelta>({
    resourceId: digest, direction: oneOf('mint', 'burn'), fungibleAmount: amount, authorizingCapRef: readRef,
  })),
  redeemersByTarget: list(fields<TargetedRedeemer>({
    target: fields<{ kind: PredicateTarget['kind']; index: number }>({ kind: oneOf('input', 'output', 'resourceDelta'), index: u32 }),
    redeemer: canonical, fuelLimit: u64,
  })),
  declaredBounds: fields<IntentBody['declaredBounds']>({
    maxFuel: u64, maxDatumBytes: u32, maxOutputs: indexReader(65535), validFromHeight: nullable(u64), validUntilHeight: nullable(u64),
  }),
})
const readAgreement = fields<BilateralAgreementCore>({
  documentDigest: digest, documentRef: nullable(cas), buyer: digest, seller: digest, arbiter: nullable(digest),
  targetLogId: digest, targetDomainId: str, authorityHeight: u64, resourceId: digest, amount, deadlineMs: u64,
})
function readValue<T>(v: CborVal | Bytes, read: Reader<T>): T {
  return read(v instanceof Uint8Array ? decodeLedgerCbor(v) : v)
}
export const decodeIntentBody = (v: CborVal | Bytes) => readValue(v, readBody)
export const decodeVersionedObject = (v: CborVal | Bytes) => readValue(v, readObject)
export const decodeTransitionIntent = (v: CborVal | Bytes) =>
  readValue(v, fields<TransitionIntent>({ body: readBody, signatures: list(signature) }))
export const decodeAgreementCore = (v: CborVal | Bytes) => readValue(v, readAgreement)
export const decodeSignedBilateralAgreement = (v: CborVal | Bytes) =>
  readValue(v, fields<SignedBilateralAgreement>({ core: readAgreement, agreementDigest: digest, buyerSig: signature, sellerSig: signature }))
export const decodeOutboxRecord = (v: CborVal | Bytes) => readValue(v, fields<OutboxRecord>({
  effectId: digest, txId: digest, logId: digest, domainId: str, settledHeight: u64, batchIndex: u32,
  effectiveTimeMs: u64, effectKind: str, payload: canonical, payloadDigest: digest,
}))

export const decodeResourceDescriptor = (v: CborVal | Bytes) => readValue(v, fields<ResourceDescriptor>({
  resourceId: digest, kind: oneOf('fungible', 'non-fungible'), originLogId: digest, originDomainId: str,
  issuerPrincipalId: digest, salt: digest, displayDecimals: u32,
  supplyPolicy: oneOf('fixed-genesis', 'capability-controlled', 'capped'),
  maxSupply: nullable(amount), policyPredicateRef: nullable(cas), metadataDigest: digest,
}))
export const decodeSupplyRecord = (v: CborVal | Bytes) => readValue(v, fields<SupplyRecord>({
  resourceId: digest, totalMinted: amount, totalBurned: amount, circulating: amount,
}))
export const decodeConsumedMarker = (v: CborVal | Bytes) => readValue(v, fields<ConsumedMarker>({
  txId: digest, factId: digest, settledHeight: u64, batchIndex: u32,
}))
