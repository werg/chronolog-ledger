import {
  computationBinding, encodeClaimBundle, encodeLedgerCbor, inputFrontierHash, sha256,
  type AvailabilityClaim, type Bytes32, type CertifiedFrontier, type ClaimBundle,
  type ClosedVerifiedClaim, type ComputationFact, type DependencySlot, type ExecutionFrontier,
  type FinalityFaultModel, type InputCertification, type FinalPrefixInput, type SettlementBatchInput,
  type VerifiedClaim, type VerifiedDependency,
} from '@chronolog-ledger/core'
import { localHandle } from '../../core/src/local-claim.js'
import { digest, encode, requireRule } from './certificates.js'

export interface DomainBinding {
  programHash: Bytes32
  configHash: Bytes32
  bindingSealed: boolean
}

export interface CheckpointBasis {
  checkpointRoot: Bytes32
  checkpointHeight: bigint
  entryCount: bigint
  claimerPrincipalId: Bytes32
  signature: Uint8Array
}

interface ClaimInput extends DomainBinding {
  coverage: SettlementBatchInput | FinalPrefixInput
  execution: ExecutionFrontier
  inputCert: InputCertification
  faultModel: FinalityFaultModel
  authority?: VerifiedClaim
  witness?: Uint8Array
  checkpoint?: CheckpointBasis
  halted?: boolean
  verifiedAtMs: bigint
  pendingInput?: { frontier: SettlementBatchInput; cert: InputCertification }
}

function authoritySlot(authority: VerifiedClaim): DependencySlot {
  const { subject, coverage } = authority.bundle
  return { slotId: 'authority', relation: 'authority', required: true,
    expectedLogId: subject.logId, expectedDomainId: 'authority', commitment: digest(coverage.authorityLink) }
}

/** Only called after independently replaying the authority registry and checking its input QC. */
export function closedAuthorityDependencies(authority: VerifiedClaim): ClosedVerifiedClaim['verifiedDependencies'] {
  const { localObservations, verifiedDependencies, ...common } = authority
  const witness = common.bundle.artifacts.stateWitnessCbor
  requireRule(witness && common.bundle.subject.domainId === 'authority', 'AUTHORITY_EXECUTION_UNVERIFIED')
  const claim: ClosedVerifiedClaim = { ...common, verifiedDependencies: new Map(),
    portableAvailabilityFacts: new Set([{ kind: 'claim-witness-complete', witnessDigest: sha256(witness) }]) }
  const slot = authoritySlot(authority)
  return new Map([[slot.slotId, { slot, status: 'verified', claim }]])
}

export function domainClaim(input: ClaimInput): VerifiedClaim {
  const { coverage: f, execution, inputCert, authority, verifiedAtMs, checkpoint, pendingInput } = input
  const { logId, domainId, authorityLink: { authorityHeight, authorityRoot } } = f
  const settled = f.kind === 'settlement-batch'
  const contractHash = settled ? f.contractHash : null
  const epoch = settled ? f.epoch : 0n
  const slot = authority && authoritySlot(authority)
  const verifiedDependencies = new Map<string, VerifiedDependency>()
  if (authority && slot) verifiedDependencies.set(slot.slotId, { slot, status: 'verified', claim: authority })
  const certifiedFrontier: CertifiedFrontier = {
    inputFrontier: pendingInput?.frontier ?? f, inputCert: pendingInput?.cert ?? inputCert,
    execution: {
      executedInputFrontier: f, executedInputCert: inputCert, executionFrontier: execution,
      executionCert: checkpoint
        ? { kind: 'checkpoint-claim', checkpointFormat: 'chronolog-checkpoint/v3', claimCbor: encode(checkpoint) }
        : { kind: 'none' }, // Local replay and its clock belong only to the process-local handle.
      ...(pendingInput && { tipAncestry: {
        fromInputFrontierHash: execution.inputFrontierHash, toInputFrontierHash: inputFrontierHash(pendingInput.frontier),
        headerChainCbor: [encode(pendingInput.frontier)],
      } }),
    },
  }
  const bundle: ClaimBundle = {
    schema: 'chronolog-claim-bundle/v1-draft', coverage: f, execution,
    subject: { logId, domainId, contractHash, epoch, authorityHeight, authorityRoot,
      programHash: input.programHash, configHash: input.configHash, bindingSealed: input.bindingSealed,
      stateOrValueRef: { kind: 'domain-state', domainStateRoot: execution.domainStateRoot,
        claimedOutputDigest: execution.domainStateRoot } },
    artifacts: { certifiedFrontier, ...(input.witness && { stateWitnessCbor: input.witness }),
      ...(authority && { dependencyBundles: [authority.bundle] }) },
    requiredDependencies: slot ? [slot] : [], dependencyCommitments: slot ? [slot.commitment] : [],
  }
  const binding = computationBinding(bundle)
  const fact: ComputationFact = checkpoint ? {
    kind: 'checkpoint-trusted', binding, checkpointFormat: 'chronolog-checkpoint/v3',
    checkpointRoot: checkpoint.checkpointRoot, checkpointHeight: checkpoint.checkpointHeight,
    claimerPrincipalId: checkpoint.claimerPrincipalId, claimerRole: 'owner', tailFactsReplayed: f.factCount - checkpoint.entryCount,
  } : { kind: 'local-replay', binding, replayBasis: 'genesis', runtimeProfile: 'wasm-pure', fuelConsumed: execution.statementFuelUsed }
  const availability: AvailabilityClaim = checkpoint
    ? { kind: 'continuation-complete', checkpointRoot: checkpoint.checkpointRoot,
        checkpointHeight: checkpoint.checkpointHeight, verifiedTailCasClosure: true }
    : { kind: 'history-complete', verifiedCasClosure: true }
  return localHandle({
    bundle, bundleDigest: sha256(encodeLedgerCbor(encodeClaimBundle(bundle))),
    inputFrontierHash: binding.inputFrontierHash, executionFrontierHash: binding.executionFrontierHash,
    verifiedComputation: fact, computationFacts: new Set([fact]), contradicted: null, verifiedDependencies,
    verifiedDisclosure: { kind: 'public' },
    verifiedOrdering: {
      mode: f.orderingMode, faultModel: input.faultModel, contractHash, epoch, height: settled ? f.height : null,
      authorityHeight, authorityRoot, statementHash: f.statementHash, recoveryFence: 0n,
      // Both a settled batch and an anchor-final prefix are final: their prefix never moves back.
      protectCertifiedPrefix: true, closedEnvironment: f.closedEnvironment,
      stability: 'prefix', halted: !!input.halted,
      ...(input.halted && { haltReason: 'equivocation' as const }),
    },
    localObservations: {
      availabilityFacts: new Set([availability]), availabilityDiagnostic: { kind: 'complete' }, localTrackerHalt: null,
      freshness: { freshnessSource: 'local-verification-only', verifiedAtClockMs: verifiedAtMs,
        frontierObservedAtMs: null, observedFrontierHash: null, observedHeight: null },
    },
  })
}
