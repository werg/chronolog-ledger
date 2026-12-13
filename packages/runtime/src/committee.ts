import {
  asRecord, bytesToU256, checkedUint, committeeConfigHash, decodeLedgerCbor, decodeOutboxRecord,
  decodeSettlementQC, encodeClaimBundle, encodeLedgerCbor, encodeOutboxRecord, equalBytes,
  executionAttestationPreimage, executionFrontierHash, expectTag, fixedBytes, freshObjectId, inputFrontierHash,
  settlementCommitPreimage, settlementReadinessPreimage, toHex, validateCommitteeConfig,
  verifyCertifiedExport, verifyMLDSA65Sync, verifySettlementQC,
  type Bytes32, type CertifiedExport, type ClosedAcceptancePolicy, type CommitteeConfig,
  type ExportEnvironment, type ExportResult, type ReplayResult, type SettlementBatchInput, type SettlementQC,
  type SettlementSignable, type SignatureVerifier, type VerifiedAuthorityCut, type VerifiedFact,
  type VerifiedSettlementBatch,
} from '@chronolog-ledger/core'
import {
  consumedKey, programRef, Rejection, settlementInputFrontier, type BatchContext, type FoldResult,
} from '@chronolog-ledger/crl-ref'
import { cutOf, type AuthorityUpdate } from './authority.js'
import {
  certifyExecution, certifyInput, commitSignable, digest, encode, encodeQuorumCertificate, executionSignable,
  readinessSignable, requireRule, successorContract, verifyLedgerFact, verifyReadiness, type EpochRollover,
} from './certificates.js'
import { generateTransitionWitness, verifyStep, type TransitionWitness } from './witness.js'
import type { LedgerProofBackendRegistry, ValidityProofPins } from './proof-backend.js'
import {
  ledgerProgramSeal, LedgerWorkspaceSession, type LedgerOptions, type LedgerReplayBatch,
} from './workspace.js'

export * from './settlement-cbor.js'
export type { EpochRollover } from './certificates.js'

/** Independently provisioned initial state, economic parameters and authority registry. */
export interface CommitteeGenesis {
  ledger: Omit<LedgerOptions, 'checkpointOwner' | 'beforeFact' | 'wasmInterpreter'>
  authority: { committee: CommitteeConfig; update: AuthorityUpdate }
}

export interface CommitteeRuntime {
  verifySignature?: SignatureVerifier
  wasmInterpreter?: LedgerOptions['wasmInterpreter']
}

export interface CommitteeProposal {
  batch: VerifiedSettlementBatch
  successor?: CommitteeConfig
}

function openReplica(pins: CommitteeGenesis, authorityQC: Uint8Array, runtime: CommitteeRuntime,
    batches: readonly LedgerReplayBatch[] = []) {
  const { ledger, authority } = pins
  const workspace = new LedgerWorkspaceSession({ logId: ledger.genesis.logId, authorityCommittee: authority.committee,
    verifySignature: runtime.verifySignature, clock: () => 0n })
  const cut = workspace.advanceAuthority(authority.update, authorityQC)
  workspace.addLedgerDomain({ ...ledger, wasmInterpreter: runtime.wasmInterpreter }, { pruned: false, batches })
  return { workspace, cut }
}

/** Each vote is authenticated before insertion. A failed attempt to finish a
 * partial quorum leaves the valid votes available for later arrivals. */
function collect<S extends SettlementSignable>(statement: S, committee: CommitteeConfig,
    verifySignature: SignatureVerifier, lock?: (id: string, message: Bytes32) => void) {
  const signable = structuredClone(statement)
  const votes = new Map<string, Uint8Array>()
  const members = new Map(committee.members.map(m => [toHex(m.principalId), m]))
  const ready = 'successorEpoch' in signable, execution = 'atInputHeight' in signable
  const kind = ready ? 'readiness' : execution ? 'execution' : 'commit'
  const message = ready ? settlementReadinessPreimage(signable) : execution
    ? executionAttestationPreimage(signable) : settlementCommitPreimage(signable)
  const context = {
    logId: signable.logId, domainId: signable.domainId, verifySignature,
    contractHash: ready ? signable.successorContractHash : signable.contractHash,
    epoch: ready ? signable.successorEpoch : signable.epoch,
    height: ready ? signable.activationHeight : execution ? signable.atInputHeight : signable.height,
  }
  let weight = 0n
  return {
    get signable() { return structuredClone(signable) },
    get preimage() { return new Uint8Array(message) },
    get signedWeight() { return weight },
    add(principal: Bytes32, signature: Uint8Array) {
      const id = toHex(principal), member = members.get(id)
      requireRule(member, 'qc:non_member')
      requireRule(!votes.has(id), 'qc:duplicate_signer')
      requireRule(signature instanceof Uint8Array && signature.length === 3309, 'qc:invalid_sig_length')
      requireRule(verifySignature(member.pubKey, message, signature), 'qc:invalid_signature')
      lock?.(id, message)
      votes.set(id, new Uint8Array(signature))
      weight += member.weight
    },
    certificate(): SettlementQC {
      const qc = decodeSettlementQC(encodeQuorumCertificate(committee, kind, id => votes.get(toHex(id))))
      const verified = verifySettlementQC(signable, qc, committee, context)
      if (!verified.ok) throw new Rejection(verified.code)
      return qc
    },
  }
}

function singleStep(workspace: LedgerWorkspaceSession, batch: VerifiedSettlementBatch,
    pins: CommitteeGenesis, runtime: CommitteeRuntime) {
  const fact = batch.orderedFacts[0]
  requireRule(batch.orderedFacts.length === 1 && fact?.intent, 'WITNESS_SINGLE_INTENT_REQUIRED')
  const authority = workspace.authorityAt(batch.authorityCut.authorityHeight)
  requireRule(authority && pins.ledger.perStatementMaxFuel > 0n, 'WITNESS_CONTEXT_MISMATCH')
  const ctx: BatchContext = {
    verifySignature: runtime.verifySignature, wasmInterpreter: runtime.wasmInterpreter,
    programs: new Map(pins.ledger.programs?.map(p => [toHex(programRef(p)[1]), p] as const)),
    authority, authorityCut: batch.authorityCut, height: batch.height, batchIndex: 0,
    effectiveTimeMs: batch.effectiveTimeMs, orderingMode: 'settled-sequence',
    factId: fact.factId, principalId: fact.principalId, agreements: fact.agreements, exports: fact.exports,
    remainingStatementFuel: pins.ledger.perStatementMaxFuel - 1n,
  }
  return { intent: fact.intent, ctx }
}

/** Post-decision simulator. Each member has an independent workspace and
 * authenticates and folds the ordered input, including non-voting replicas. */
export class WeightedBftCommittee {
  private readonly pins: CommitteeGenesis
  private readonly runtime: CommitteeRuntime
  private readonly authorityQC: Uint8Array
  private readonly cut: VerifiedAuthorityCut
  private readonly domain: string
  private readonly verify: SignatureVerifier
  private replicas: LedgerWorkspaceSession[]
  private readonly locks = new Map<string, Bytes32>()
  private tip?: SettlementBatchInput
  private pendingTransition?: Bytes32
  private halted = false

  constructor(genesis: CommitteeGenesis, authorityQC: Uint8Array, runtime: CommitteeRuntime = {}) {
    this.pins = structuredClone(genesis)
    this.runtime = { ...runtime }
    this.verify = runtime.verifySignature ?? verifyMLDSA65Sync
    this.authorityQC = new Uint8Array(authorityQC)
    this.domain = genesis.ledger.genesis.domainId
    const config = this.pins.ledger.committee
    const validation = validateCommitteeConfig(config)
    if (!validation.ok) throw new Rejection(validation.code)
    this.replicas = config.members.map(() => openReplica(this.pins, this.authorityQC, this.runtime).workspace)
    this.cut = cutOf(this.primary.authorityAt(genesis.authority.update.height)!)
  }

  private get primary() { return this.replicas[0]! }
  get active() { return this.primary.ledgerBinding(this.domain) }
  get committeeConfigHash() { return committeeConfigHash(this.active.committee) }
  get history() { return this.primary.exportHistory(this.domain).batches }
  get height() { return this.tip?.height ?? 0n }

  readView(index = 0) {
    requireRule(!this.halted, 'ORDERING_HALTED')
    const replica = this.replicas[index]
    requireRule(replica, 'qc:non_member')
    return replica.readView()
  }

  propose(facts: readonly VerifiedFact[], effectiveTimeMs: bigint, successor?: CommitteeConfig): CommitteeProposal {
    requireRule(!this.halted, 'ORDERING_HALTED')
    const batch = this.primary.prepareBatch(this.domain, facts, effectiveTimeMs, this.cut, successor)
    return { batch, ...(successor && { successor: structuredClone(successor) }) }
  }

  private frontier({ batch, successor }: CommitteeProposal) {
    requireRule(!this.halted, 'ORDERING_HALTED')
    requireRule(!('signerBitmap' in batch), 'STATEMENT_CONTEXT_MISMATCH')
    const previous = this.tip
    const expected = this.primary.prepareBatch(this.domain, batch.orderedFacts, batch.effectiveTimeMs, this.cut, successor)
    const f = settlementInputFrontier(batch, previous?.factCount)
    requireRule(batch.orderedFacts.every(verifyLedgerFact), 'FACT_ID_MISMATCH')
    requireRule(equalBytes(inputFrontierHash(f), inputFrontierHash(settlementInputFrontier(expected, previous?.factCount))) &&
      equalBytes(encode(batch.authorityCut), encode(this.cut)), 'STATEMENT_CONTEXT_MISMATCH')
    const lag = f.effectiveTimeMs - this.cut.authorityTimeMs
    requireRule(lag >= 0n && lag <= this.pins.ledger.maxLinkLagMs, 'STATEMENT_LINK_STALE')
    requireRule(f.effectiveTimeMs >= (previous?.effectiveTimeMs ?? 0n), 'STATEMENT_TIME_REGRESSION')
    requireRule(!this.pendingTransition || equalBytes(this.pendingTransition, f.statementHash), 'ROLLOVER_PENDING')
    return f
  }

  commitVotes(proposal: CommitteeProposal) {
    const f = this.frontier(proposal), { committee } = this.active
    return collect(commitSignable(f, committee), committee, this.verify, (id, message) => {
      requireRule(!this.halted && f.height === this.height + 1n &&
        (!this.pendingTransition || equalBytes(f.statementHash, this.pendingTransition)), 'STALE_VOTE')
      const previous = this.locks.get(id)
      requireRule(!previous || equalBytes(previous, message), 'qc:equivocation')
      this.locks.set(id, message)
    })
  }

  private authenticate(proposal: CommitteeProposal, commitQC: SettlementQC) {
    // Let the workspace verify a conflicting certificate against the historical
    // committee before halting. An invalid or merely repeated QC cannot halt it.
    const { batch } = proposal
    if (!this.halted && batch.domainId === this.domain && batch.height <= this.height) {
      try {
        this.primary.foldBatch(batch, encode(commitQC))
      } catch (error) {
        if (error instanceof Rejection && error.code === 'ORDERING_HALTED') this.halted = true
        throw error
      }
    }
    const f = this.frontier(proposal)
    certifyInput(f, encode(commitQC), { committee: this.active.committee, verifySignature: this.verify })
    if (proposal.successor) this.pendingTransition = new Uint8Array(f.statementHash)
    return f
  }

  readinessVotes(proposal: CommitteeProposal, commitQC: SettlementQC) {
    requireRule(proposal.successor, 'ROLLOVER_NOT_SCHEDULED')
    const f = this.authenticate(proposal, commitQC)
    const successor = structuredClone(proposal.successor)
    return collect(readinessSignable(f, successor), successor, this.verify)
  }

  /** For the Minimal Core's one-intent batches. No state is committed by this dry run. */
  witness(proposal: CommitteeProposal): TransitionWitness {
    this.frontier(proposal)
    const { intent, ctx } = singleStep(this.primary, proposal.batch, this.pins, this.runtime)
    return generateTransitionWitness(this.readView().ledgerState(this.domain), intent, ctx)
  }

  private recover(batches: readonly LedgerReplayBatch[], expectedExecution: Bytes32) {
    const { workspace } = openReplica(this.pins, this.authorityQC, this.runtime, batches)
    const execution = workspace.readView().executionFrontier(this.domain)
    requireRule(execution && equalBytes(executionFrontierHash(execution), expectedExecution), 'REPLICA_DIVERGENCE')
    return workspace
  }

  /** Rebuild from certified history off to the side. Never replace a live
   * replica with a shorter prefix or a different execution of the same tip. */
  recoverReplica(index: number, batches: readonly LedgerReplayBatch[] = this.history) {
    requireRule(!this.halted, 'ORDERING_HALTED')
    const execution = this.readView(index).executionFrontier(this.domain)
    requireRule(execution, 'HISTORY_UNAVAILABLE')
    this.replicas[index] = this.recover(batches, executionFrontierHash(execution))
  }

  settle(proposal: CommitteeProposal, commitQC: SettlementQC, readinessQC?: SettlementQC): FoldResult {
    const f = this.authenticate(proposal, commitQC)
    const { batch, successor } = proposal
    let rollover: EpochRollover | undefined
    if (successor) {
      requireRule(readinessQC, 'READINESS_QC_REQUIRED')
      rollover = { successor, readinessQC: encode(readinessQC) }
      verifyReadiness(f, rollover, this.verify)
    } else requireRule(!readinessQC, 'ROLLOVER_NOT_SCHEDULED')

    const raw = encode(commitQC)
    // Once certified, a local execution fault must never allow a replacement
    // decision at this height. A successor joins by replaying the entire prefix.
    this.halted = true
    const results = this.replicas.map(replica => replica.foldBatch(batch, raw, rollover))
    const result = results[0]!, expected = executionFrontierHash(result.executionFrontier)
    requireRule(results.every(r => equalBytes(executionFrontierHash(r.executionFrontier), expected)), 'REPLICA_DIVERGENCE')
    if (successor) {
      const history = this.history
      this.replicas = successor.members.map(() => this.recover(history, expected))
    }
    this.tip = structuredClone(result.inputFrontier)
    this.locks.clear()
    this.pendingTransition = undefined
    this.halted = false
    return result
  }

  executionVotes() {
    requireRule(!this.halted, 'ORDERING_HALTED')
    const view = this.readView(), f = view.inputFrontier(this.domain), e = view.executionFrontier(this.domain)
    const { epoch, committee } = this.active
    requireRule(f?.kind === 'settlement-batch' && f.epoch === epoch && e, 'EXECUTION_NOT_READY')
    return collect(executionSignable(f, e, committee), committee, this.verify)
  }

  exportCertifiedOutbox(effectId: Bytes32, executionQC?: SettlementQC) {
    requireRule(!this.halted, 'ORDERING_HALTED')
    return this.readView().exportCertifiedOutbox(this.domain, effectId,
      executionQC ? { executionQC: encode(executionQC) } : {})
  }
}

export interface CarolOptions extends CommitteeRuntime {
  /** Supplying batches selects independent replay, with no attestation fallback. */
  replayBatches?: readonly LedgerReplayBatch[]
  /** Optional additional checks for one successful intent per batch. */
  witnesses?: readonly TransitionWitness[]
  /** Opt-in verifier configuration. The pre-state must already be authenticated. */
  validityProof?: ValidityProofPins & {
    registry: LedgerProofBackendRegistry
    verifyRetention?: ExportEnvironment['verifyRetention']
  }
  /** Light clients can pin a later epoch independently of the export. */
  pinnedSuccessors?: readonly { committee: CommitteeConfig; activationHeight: bigint }[]
  destination?: { targetLogId: Bytes32; targetDomainId: string; committedTimeMs: bigint; committedHeight: bigint }
}

function replay(workspace: LedgerWorkspaceSession, pins: CommitteeGenesis, options: CarolOptions,
    batches: readonly LedgerReplayBatch[]) {
  const { domainId } = pins.ledger.genesis
  const { witnesses } = options
  requireRule(batches.length && (!witnesses || witnesses.length === batches.length), 'HISTORY_UNAVAILABLE')
  let binding = workspace.ledgerBinding(domainId)
  let result: FoldResult | undefined
  for (const [i, { batch, commitQC, rollover }] of batches.entries()) {
    binding = workspace.ledgerBinding(domainId)
    const pre = workspace.readView().domainStateRoot(domainId)
    result = workspace.foldBatch(batch, commitQC, rollover)
    requireRule(result.computation === 'local-replay', 'HISTORY_UNAVAILABLE')
    if (witnesses) {
      const { intent, ctx } = singleStep(workspace, batch, pins, options)
      const step = verifyStep(pre, witnesses[i]!, intent, ctx)
      requireRule(step.ok && result.outcomes[0]?.ok &&
        equalBytes(step.postDomainStateRoot, result.executionFrontier.domainStateRoot) &&
        step.fuelUsed + 1n === result.executionFrontier.statementFuelUsed, 'WITNESS_MISMATCH')
    }
  }
  requireRule(result, 'HISTORY_UNAVAILABLE')
  const replayed: ReplayResult = { computation: 'local-replay', genesisRoot: binding.genesisRoot,
    executionFrontier: result.executionFrontier }
  return { binding, replayed }
}

function checkPayout(workspace: LedgerWorkspaceSession, obj: CertifiedExport) {
  const state = workspace.readView().ledgerState(obj.core.sourceDomainId)
  const record = state.outbox.get(toHex(obj.core.stateKey))
  if (!record || !equalBytes(encodeLedgerCbor(encodeOutboxRecord(record)), obj.opening.stateProof.valueBytes!)) return false
  const fields = asRecord(decodeLedgerCbor(record.payload))
  const field = (name: string) => fixedBytes(expectTag(fields[name], 'bytes').value)
  const objectId = field('escrowObjectId')
  const marker = state.consumed.get(toHex(consumedKey({ objectId, version: 0n })))
  const payout = state.objects.get(toHex(freshObjectId(record.txId, 0)))
  return !!marker && equalBytes(marker.txId, record.txId) && marker.settledHeight === record.settledHeight &&
    !state.objects.has(toHex(objectId)) && payout?.ownership.kind === 'ownedByPrincipal' && payout.capability === null &&
    equalBytes(payout.ownership.principalId, field('beneficiary')) && payout.resources.length === 1 &&
    equalBytes(payout.resources[0]!.resourceId, field('resourceId')) &&
    payout.resources[0]!.fungibleAmount === bytesToU256(field('amount'))
}

/** No source session, clock, cache, checkpoint or pre-verified claim crosses
 * this boundary. The registry QC travels inside the authority dependency. */
export function verifyCarolOffline(obj: CertifiedExport, policy: ClosedAcceptancePolicy,
    pins: CommitteeGenesis, options: CarolOptions = {}): ExportResult {
  let code = 'export:invalid_claim_bundle'
  try {
    const { ledger } = pins, { logId, domainId } = ledger.genesis
    const { claimBundle: b, core } = obj, f = b.coverage, cf = b.artifacts.certifiedFrontier
    const authority = b.artifacts.dependencyBundles?.[0]
    const cert = authority?.artifacts.certifiedFrontier.inputCert
    const seal = ledgerProgramSeal(ledger)
    requireRule(authority && cert?.kind === 'committee-quorum' && b.artifacts.dependencyBundles?.length === 1 &&
      b.requiredDependencies.length === 1 && b.requiredDependencies[0]!.required &&
      f.kind === 'settlement-batch' && !('signerBitmap' in f) && f.closedEnvironment && f.height > 0n &&
      !Object.keys(f.dependencies).length &&
      b.subject.bindingSealed && pins.authority.update.sealPrograms?.some(s => equalBytes(digest(s), digest(seal))), code)
    const { workspace, cut } = openReplica(pins, cert.quorumCertCbor, options)
    const registry = workspace.readView().evidenceForDomain('authority')!.bundle
    const verifiedDependencies = workspace.closedDependencies(cut.authorityHeight)
    const slot = verifiedDependencies.get('authority')!.slot
    requireRule(equalBytes(encodeLedgerCbor(encodeClaimBundle(registry)), encodeLedgerCbor(encodeClaimBundle(authority))) &&
      equalBytes(encode(slot), encode(b.requiredDependencies[0])) && equalBytes(digest(f.authorityLink), slot.commitment) &&
      f.effectiveTimeMs >= cut.authorityTimeMs && f.effectiveTimeMs - cut.authorityTimeMs <= ledger.maxLinkLagMs, code)
    requireRule(cf.inputCert.kind === 'committee-quorum' && cf.execution?.executedInputCert.kind === 'committee-quorum' &&
      equalBytes(cf.inputCert.statementCbor, encode(cf.inputFrontier)) &&
      equalBytes(cf.execution.executedInputCert.statementCbor, encode(f)), code)
    if (!options.destination && (core.targetAudience !== null || core.expiresAtMs !== null))
      return { ok: false, code: 'export:destination_required' }

    code = 'export:unauthenticated_execution_root'
    const { replayBatches } = options
    requireRule(!options.witnesses || replayBatches, code)
    const independent = replayBatches && replay(workspace, pins, options, replayBatches)
    const binding = independent?.binding ?? workspace.ledgerBinding(domainId)
    let { committee, contractHash, epoch } = options.pinnedSuccessors ? ledger : binding
    if (options.pinnedSuccessors) {
      let previous = 1n
      for (const pin of options.pinnedSuccessors) {
        requireRule(pin.activationHeight > previous && pin.activationHeight <= f.height, code)
        const next = successorContract(contractHash, epoch, pin.activationHeight - 1n, pin.committee)
        contractHash = digest(next)
        epoch = next.successorEpoch
        committee = pin.committee
        previous = pin.activationHeight
      }
    }
    const verifySignature = options.verifySignature ?? verifyMLDSA65Sync
    const executionCert = cf.execution.executionCert, proof = options.validityProof
    requireRule(executionCert.kind === 'none' || executionCert.kind === 'committee-exec-cert' ||
      (executionCert.kind === 'validity-proof' && proof), code)
    // An included execution QC must be valid even when replay independently
    // authenticates the same root. Never downgrade a bad QC to absent evidence.
    if (independent && executionCert.kind === 'committee-exec-cert') {
      requireRule(b.execution && executionCert.atInputHeight === f.height, code)
      certifyExecution(f, b.execution, { executionQC: executionCert.quorumCertCbor,
        signedAtHeight: executionCert.signedAtHeight }, { committee, verifySignature })
    }
    const destination = options.destination
    return verifyCertifiedExport(obj, policy, {
      committee, contractHash, epoch, verifySignature, genesisRoot: binding.genesisRoot,
      programHash: seal.programHash, configHash: seal.configHash, verifiedDependencies,
      closedEnvironment: true, targetLogId: destination?.targetLogId ?? logId,
      targetDomainId: destination?.targetDomainId ?? domainId,
      policyContext: {
        expectedSubject: { logId, domainId, contractHash, programHash: seal.programHash, configHash: seal.configHash },
        trustAnchors: { recognizedLogs: new Map([[toHex(logId), { logId, pinnedAuthorityRoot: cut.authorityRoot,
          pinnedCommitteeKeys: committee.members.map(m => m.pubKey) }]]),
          qualifiedProofBackends: proof?.registry.qualifiedDescriptors() ?? new Map() },
        maxDependencyDepth: 8, committedHeight: checkedUint(destination?.committedHeight ?? f.height),
        committedTimeMs: checkedUint(destination?.committedTimeMs ?? f.effectiveTimeMs),
      },
      replay: independent && (() => independent.replayed),
      verifyValidityProof: proof && ((bundle, receipt) => proof.registry.verifyValidityProofExecution(bundle, receipt, proof)),
      verifyRetention: proof?.verifyRetention,
      checkRecord: value => {
        if (core.sourceTopic !== 'ledger') return false
        if (core.sourceTable !== 'outbox') return true
        const record = decodeOutboxRecord(value)
        if (record.settledHeight > f.height || record.effectiveTimeMs > f.effectiveTimeMs) return false
        return !independent || !['escrow.released', 'escrow.refunded'].includes(record.effectKind) ||
          checkPayout(workspace, obj)
      },
    })
  } catch (error) {
    if (error instanceof Rejection || error instanceof TypeError || error instanceof RangeError) return { ok: false, code }
    throw error
  }
}
