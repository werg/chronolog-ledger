import {
  checkedUint, committeeConfigHash, decodeLedgerCbor, equalBytes, fromHex, evaluateLocalAcceptancePolicy,
  exportId, exportPayloadDigest, fixedBytes, FoldInterruptedError, inputFrontierHash, sha256, toHex, verifyMLDSA65Sync,
  type AcceptancePolicy, type BatchInterruptionCursor, type Bytes32, type CertifiedExport,
  type CertifiedExportCore, type CertifiedFrontier, type CommitteeConfig, type ExecutionFrontier,
  type InputFrontier, type LocalPolicyContext, type OutboxRecord, type PolicyVerdict,
  type ReplayResult, type SettlementBatchInput, type SignatureVerifier, type VerifiedAuthorityCut,
  PUBLIC_DOMAIN, type AnchorPolicy, type DomainDeclaration, type RegistryEntry, type VerifiedClaim, type VerifiedFact, type VerifiedSettlementBatch,
} from '@chronolog-ledger/core'
import {
  checkProgram, checkpointDigest, commitBatch, DomainFoldEngine, ESCROW_V1_REF, LedgerState,
  programRef, Rejection, settlementInputFrontier, type FoldConfig, type FoldResult, type Genesis,
  type LedgerCheckpoint, type Program, type ReplayBatch,
} from '@chronolog-ledger/crl-ref'
import { AuthorityHistory, authenticatedKey, linkOf, type AuthorityUpdate, type ProgramSeal } from './authority.js'
import {
  certifyExecution, certifyInput, digest, requireRule, successorContract, verifyLedgerFact, verifyReadiness,
  type CertificateSource, type CommitteeBinding, type EpochRollover, type ExportOptions,
} from './certificates.js'
import { closedAuthorityDependencies, domainClaim, type CheckpointBasis } from './claims.js'
import { CollaborativeDomain, documentBytes, type AnchoredEdits } from './collaboration.js'
import { CRL_INTERPRETER_SHA256 } from './wasm-interpreter.js'

export interface WorkspaceOptions {
  logId: Bytes32
  authorityCommittee: CommitteeConfig
  verifySignature?: SignatureVerifier
  /** Local evidence only. Never consulted by the fold engine. */
  clock?: () => bigint
}

export interface LedgerOptions {
  genesis: Genesis
  committee: CommitteeConfig
  contractHash: Bytes32
  epoch: bigint
  perStatementMaxFuel: bigint
  maxLinkLagMs: bigint
  programs?: readonly Program[]
  checkpointOwner?: Bytes32
  wasmInterpreter?: FoldConfig['wasmInterpreter']
  beforeFact?: FoldConfig['beforeFact']
}

/** Pin the economic effects program and its domain parameters in an authority update. */
export function ledgerProgramSeal({ genesis, contractHash }: LedgerOptions): ProgramSeal {
  return { domainId: genesis.domainId, contractHash: new Uint8Array(fixedBytes(contractHash)),
    programHash: new Uint8Array(ESCROW_V1_REF[1]), configHash: new Uint8Array(genesis.paramsRoot ?? digest([])) }
}

/** The interpreter registry entry of the pinned CRL interpreter. */
export const CRL_INTERPRETER_ENTRY: RegistryEntry = Object.freeze({
  registry: 'interpreter', name: 'crl', ref: fromHex(CRL_INTERPRETER_SHA256), profile: 'chronolog-ledger/crl/v1' })

/** The declaration of a settled ledger domain: sequenced batches made final by its weighted BFT committee's QCs. */
export function ledgerDeclaration({ genesis, committee }: LedgerOptions): DomainDeclaration {
  return { domainId: genesis.domainId, lane: 'settled-sequence', finality: { kind: 'bft-qc', committee },
    privacy: PUBLIC_DOMAIN, interpreters: [CRL_INTERPRETER_ENTRY.name], proofVerifiers: [] }
}

/** The declaration of a collaborative domain: authored order, made final by anchors from `policy`'s signers. */
export function collaborativeDeclaration(domainId: string, policy: AnchorPolicy): DomainDeclaration {
  return { domainId, lane: 'authored-order', finality: { kind: 'anchor-quorum', policy }, privacy: PUBLIC_DOMAIN,
    interpreters: [], proofVerifiers: [] }
}

export function outboxExportCore(record: OutboxRecord): CertifiedExportCore {
  return {
    format: 'chronolog-certified-export/v1', sourceLogId: record.logId, sourceDomainId: record.domainId,
    sourceTopic: 'ledger', sourceTable: 'outbox', claimType: record.effectKind.replace('.', '-'),
    documentDigest: null, documentRef: null, payloadDigest: exportPayloadDigest(decodeLedgerCbor(record.payload)),
    targetAudience: null, expiresAtMs: null, stateKey: record.effectId, singleUse: false,
  }
}

export interface WorkspaceCheckpoint extends LedgerCheckpoint {
  commitQC: Uint8Array
  owner: Bytes32
  signature: Uint8Array
}

export interface LedgerReplayBatch extends ReplayBatch {
  rollover?: EpochRollover
}

export interface LedgerHistory {
  pruned: boolean
  checkpoint?: WorkspaceCheckpoint
  batches: readonly LedgerReplayBatch[]
}

/** Local work performed by a reader. These counters never enter a frontier. */
export interface VerificationCounts {
  authorSignatureVerifications: number
  receiptOrCommitteeQcVerifications: number
  checkpointClaimVerifications: number
  authorityCutVerifications: number
}

interface Decision extends ReturnType<typeof certifyInput> {
  frontier: SettlementBatchInput
  binding: CommitteeBinding
}

class LedgerDomain {
  engine: DomainFoldEngine
  binding: CommitteeBinding
  readonly subject: ProgramSeal
  readonly genesisRoot: Bytes32
  readonly programs = new Map<string, Program>()
  readonly history: LedgerReplayBatch[] = []
  readonly decisions = new Map<bigint, Decision>()
  private base?: WorkspaceCheckpoint
  private basis?: CheckpointBasis
  private pending?: { batch: VerifiedSettlementBatch; decision: Decision; rollover?: EpochRollover
    activation?: ReturnType<typeof verifyReadiness> }
  private halted = false
  private verifiedAtMs = 0n
  private readonly linkedHeights = new Set<bigint>()
  private readonly counts: VerificationCounts = {
    authorSignatureVerifications: 0, receiptOrCommitteeQcVerifications: 0,
    checkpointClaimVerifications: 0, authorityCutVerifications: 0,
  }

  constructor(readonly options: LedgerOptions, private readonly authority: AuthorityHistory,
      verifySignature: SignatureVerifier) {
    const { genesis, committee, contractHash, epoch, perStatementMaxFuel, maxLinkLagMs, beforeFact } = options
    this.binding = { committee, verifySignature }
    for (const program of options.programs ?? []) this.hydrateProgram(program)
    this.engine = new DomainFoldEngine(genesis, { contractHash, epoch, perStatementMaxFuel, maxLinkLagMs,
      programs: this.programs, beforeFact, wasmInterpreter: options.wasmInterpreter, authorityAt: height => this.authority.at(height),
      verifySignature: (pk, message, signature) => {
        this.counts.authorSignatureVerifications++
        return verifySignature(pk, message, signature)
      } })
    this.genesisRoot = this.engine.state.domainStateRoot
    checkedUint(epoch)
    this.subject = ledgerProgramSeal(options)
  }

  verificationCounts() { return { ...this.counts } }

  private decision(frontier: SettlementBatchInput, source: CertificateSource, binding = this.binding): Decision {
    const { committee, verifySignature } = binding
    const cert = certifyInput(frontier, source, { committee, verifySignature: (pk, message, signature) => {
      this.counts.receiptOrCommitteeQcVerifications++
      return verifySignature(pk, message, signature)
    } })
    this.linkedHeights.add(frontier.authorityLink.authorityHeight)
    this.counts.authorityCutVerifications = this.linkedHeights.size
    return { frontier, binding, ...cert }
  }

  hydrateProgram(program: Program) {
    checkProgram(program)
    const hash = programRef(program)[1]
    this.programs.set(toHex(hash), structuredClone(program))
    return hash
  }

  get input() { return this.pending?.decision.frontier ?? this.engine.inputFrontier }
  get claim(): VerifiedClaim | undefined {
    const coverage = this.engine.inputFrontier, execution = this.engine.executionFrontier
    if (!coverage || !execution) return undefined
    const { inputCert, faultModel } = this.decisions.get(coverage.height)!
    const tip = this.pending?.decision
    return domainClaim({ coverage, execution, inputCert, faultModel, ...this.subject,
      bindingSealed: this.authority.isSealed(coverage.authorityLink.authorityHeight, this.subject),
      authority: this.authority.claim(coverage.authorityLink.authorityHeight), checkpoint: this.basis,
      halted: this.halted, verifiedAtMs: this.verifiedAtMs,
      pendingInput: tip && { frontier: tip.frontier, cert: tip.inputCert } })
  }
  get inputOnlyCertificate(): CertifiedFrontier | undefined {
    const decision = this.pending?.decision
    return decision && {
      inputFrontier: decision.frontier, inputCert: decision.inputCert,
    }
  }

  prepare(orderedFacts: readonly VerifiedFact[], effectiveTimeMs: bigint, authorityCut: VerifiedAuthorityCut,
      successor?: CommitteeConfig) {
    const prior = this.engine.inputFrontier
    const { logId, domainId } = this.options.genesis
    const { epoch, contractHash } = this.engine.config
    const height = this.engine.settledHeight + 1n, predecessorHash = prior?.statementHash ?? null
    const statementHash = digest([logId, domainId, contractHash, epoch, height, predecessorHash,
      orderedFacts.map(f => f.factId), effectiveTimeMs, linkOf(authorityCut),
      ...(successor ? [successorContract(contractHash, epoch, height, successor)] : [])])
    return structuredClone(commitBatch({ kind: 'settlement-batch', logId, domainId, contractHash, epoch,
      height, statementHash, predecessorHash, orderedFacts, effectiveTimeMs, authoredThroughMs: null,
      authorityCut, dependencies: {} } satisfies VerifiedSettlementBatch))
  }

  fold(batch: VerifiedSettlementBatch, source: CertificateSource, verifiedAtMs: bigint, rollover?: EpochRollover): FoldResult {
    requireRule(!this.halted, 'ORDERING_HALTED')
    requireRule(!('signerBitmap' in batch), 'STATEMENT_CONTEXT_MISMATCH')
    const { genesis, maxLinkLagMs } = this.options
    const existing = this.decisions.get(batch.height)
    const { contractHash, epoch } = existing?.frontier ?? this.engine.config
    requireRule(batch.domainId === genesis.domainId && equalBytes(batch.logId, genesis.logId) &&
      equalBytes(batch.contractHash, contractHash) && batch.epoch === epoch, 'STATEMENT_CONTEXT_MISMATCH')
    requireRule(batch.orderedFacts.every(verifyLedgerFact), 'FACT_ID_MISMATCH')
    requireRule(!Object.keys(batch.dependencies).length, 'UNSUPPORTED_DEPENDENCY')
    const prior = this.engine.inputFrontier
    const count = existing ? this.decisions.get(batch.height - 1n)?.frontier.factCount : prior?.factCount
    const frontier = settlementInputFrontier(batch, count)
    this.authority.resolve(batch.authorityCut)
    const lag = batch.effectiveTimeMs - batch.authorityCut.authorityTimeMs
    requireRule(lag >= 0n && lag <= maxLinkLagMs, 'STATEMENT_LINK_STALE')
    const decision = this.decision(frontier, source, existing?.binding)
    if (existing && !equalBytes(inputFrontierHash(existing.frontier), inputFrontierHash(frontier))) {
      this.halted = true
      throw new Rejection('ORDERING_HALTED')
    }
    requireRule(!this.pending, 'BATCH_RESUME_REQUIRED')
    requireRule(batch.height === this.engine.settledHeight + 1n &&
      equalBytes(digest(batch.predecessorHash), digest(prior?.statementHash ?? null)), 'STATEMENT_CHAIN_MISMATCH')
    requireRule(batch.effectiveTimeMs >= (prior?.effectiveTimeMs ?? 0n), 'STATEMENT_TIME_REGRESSION')
    requireRule(batch.authorityCut.authorityHeight >= (prior?.authorityLink.authorityHeight ?? 0n),
      'STATEMENT_AUTHORITY_REGRESSION')
    // Reconstruct the statement including the full successor. A transition
    // cannot be replayed as an ordinary batch by stripping its readiness QC.
    const expected = this.prepare(batch.orderedFacts, batch.effectiveTimeMs, batch.authorityCut, rollover?.successor)
    requireRule(equalBytes(batch.statementHash, expected.statementHash), 'STATEMENT_HASH_MISMATCH')
    const activation = rollover && verifyReadiness(frontier, rollover, (pk, message, signature) => {
      this.counts.receiptOrCommitteeQcVerifications++
      return this.binding.verifySignature(pk, message, signature)
    })
    this.decisions.set(batch.height, decision)
    this.pending = { batch, decision, rollover, activation }
    return this.finish(verifiedAtMs)
  }

  finish(verifiedAtMs: bigint, cursor?: BatchInterruptionCursor): FoldResult {
    requireRule(!this.halted, 'ORDERING_HALTED')
    requireRule(this.pending, 'NO_PENDING_BATCH')
    const { batch, decision, rollover, activation } = this.pending
    let result: FoldResult
    try {
      result = cursor ? this.engine.resumeBatch(batch, cursor) : this.engine.foldBatch(batch)
    } catch (error) {
      // The public cursor must not alias buffers in the authenticated pending batch.
      if (error instanceof FoldInterruptedError) {
        throw new FoldInterruptedError({ reason: error.reason, missing: error.missing, cursor: this.engine.cursor })
      }
      throw error
    }
    this.history.push({ batch, commitQC: decision.inputCert.quorumCertCbor, ...(rollover && { rollover }) })
    if (rollover && activation) {
      this.binding = { ...this.binding, committee: rollover.successor }
      this.engine.config.epoch = activation.successorEpoch
      this.engine.config.contractHash = activation.successorContractHash
    }
    this.pending = undefined
    this.verifiedAtMs = verifiedAtMs
    return structuredClone(result)
  }

  checkpoint(sign: (digest: Bytes32) => Uint8Array): WorkspaceCheckpoint {
    requireRule(!this.halted && !this.pending, 'CHECKPOINT_NOT_READY')
    // At the transition itself v3 still names the outgoing epoch and cannot
    // convey the active roster. Wait for the successor's first certified input.
    const tip = this.engine.inputFrontier
    requireRule(!tip || tip.epoch === this.engine.config.epoch, 'CHECKPOINT_NOT_READY')
    const owner = this.options.checkpointOwner
    requireRule(owner, 'CHECKPOINT_TRUST_DISABLED')
    const cp = this.engine.exportCheckpoint()
    const commitQC = this.decisions.get(this.engine.settledHeight)!.inputCert.quorumCertCbor
    return structuredClone({ ...cp, owner, commitQC, signature: sign(checkpointDigest(cp.header)) })
  }

  restore(cp: WorkspaceCheckpoint, verifiedAtMs: bigint) {
    requireRule(!this.input && !this.halted, 'CHECKPOINT_NONEMPTY_DOMAIN')
    const { header: h, owner, signature, commitQC } = cp, f = h.inputFrontier
    const { genesis, checkpointOwner } = this.options
    requireRule(h.format === 'chronolog-checkpoint/v3' && f.kind === 'settlement-batch' && f.closedEnvironment &&
      h.domainId === genesis.domainId && equalBytes(h.logId, genesis.logId) && !h.nodes.length &&
      equalBytes(digest(h.domainHeader.paramsRoot), digest(genesis.paramsRoot ?? null)) &&
      !Object.keys(f.dependencies).length && f.height > 0n, 'CHECKPOINT_INVALID')
    const a = this.authority.at(f.authorityLink.authorityHeight)
    requireRule(a, 'CHECKPOINT_AUTHORITY_AHEAD')
    const root = checkpointDigest(h)
    requireRule(checkpointOwner && equalBytes(checkpointOwner, owner) && signature.length === 3309, 'CHECKPOINT_UNTRUSTED')
    this.counts.checkpointClaimVerifications++
    requireRule(this.binding.verifySignature(authenticatedKey(a, owner), root, signature), 'CHECKPOINT_UNTRUSTED')
    const decision = this.decision(f, commitQC)
    const engine = DomainFoldEngine.fromCheckpoint(cp, this.engine.config, root)
    this.engine = engine
    this.base = cp
    this.basis = { checkpointRoot: root, checkpointHeight: f.height, entryCount: h.entryCount,
      claimerPrincipalId: owner, signature }
    this.decisions.set(f.height, decision)
    this.verifiedAtMs = verifiedAtMs
  }

  exportHistory(): LedgerHistory {
    return structuredClone({ pruned: !!this.base, checkpoint: this.base, batches: this.history })
  }
}

interface DomainSnapshot {
  root: Bytes32
  claim?: VerifiedClaim
  input?: InputFrontier
  certified?: CertifiedFrontier
  document?: Uint8Array
  ledger?: { state: LedgerState; binding: CommitteeBinding }
}

/** A read view pins all roots and their evidence together, even across asynchronous handler calls. */
export class LedgerReadView {
  constructor(private readonly snapshots: ReadonlyMap<string, DomainSnapshot>, private readonly now: bigint) {}

  private domain(domainId: string) {
    const domain = this.snapshots.get(domainId)
    requireRule(domain, 'UNKNOWN_DOMAIN')
    return domain
  }
  evidenceForDomain(domainId: string) { return this.snapshots.get(domainId)?.claim }
  satisfiesDomain(domainId: string, policy: AcceptancePolicy, ctx?: LocalPolicyContext): PolicyVerdict {
    const claim = this.evidenceForDomain(domainId)
    if (!claim) return { status: 'pending', unmetObligations: [
      { code: 'CLAIM_UNAVAILABLE', severity: 'pending', path: '$', detail: domainId },
    ] }
    return evaluateLocalAcceptancePolicy(policy, claim, ctx ?? {
      expectedSubject: { domainId }, verifierClockMs: this.now, maxDependencyDepth: 8,
      trustAnchors: { recognizedLogs: new Map(), qualifiedProofBackends: new Map() },
    })
  }
  domainStateRoot(domainId: string): Bytes32 { return new Uint8Array(this.domain(domainId).root) }
  inputFrontier(domainId: string): InputFrontier | null {
    const d = this.domain(domainId)
    return structuredClone(d.input ?? d.claim?.bundle.coverage ?? null)
  }
  executionFrontier(domainId: string): ExecutionFrontier | null {
    return this.domain(domainId).claim?.bundle.execution ?? null
  }
  certifiedFrontier(domainId: string): CertifiedFrontier | null {
    const d = this.domain(domainId)
    return structuredClone(d.certified ?? d.claim?.bundle.artifacts.certifiedFrontier ?? null)
  }
  document(domainId: string): Uint8Array {
    const doc = this.domain(domainId).document
    requireRule(doc, 'NOT_COLLABORATIVE')
    return new Uint8Array(doc)
  }
  documentDigest(domainId: string) { return sha256(this.document(domainId)) }
  ledgerState(domainId: string) {
    const ledger = this.domain(domainId).ledger
    requireRule(ledger, 'NOT_LEDGER')
    return ledger.state.fork()
  }
  outbox(domainId: string): OutboxRecord[] {
    const records = [...this.ledgerState(domainId).outbox.values()]
    return records.sort((a, b) => a.settledHeight === b.settledHeight ? a.batchIndex - b.batchIndex :
      a.settledHeight < b.settledHeight ? -1 : 1)
  }

  exportCertifiedOutbox(domainId: string, effectId: Bytes32, opts: ExportOptions = {}): CertifiedExport {
    const { claim, ledger } = this.domain(domainId)
    requireRule(ledger && claim && !claim.verifiedOrdering.halted && claim.bundle.subject.bindingSealed,
      'EXPORT_UNAVAILABLE')
    const { coverage, subject, execution, artifacts, ...rest } = claim.bundle
    const executed = artifacts.certifiedFrontier.execution
    requireRule(coverage.kind === 'settlement-batch' && execution && executed, 'EXPORT_UNAVAILABLE')
    const record = ledger.state.outbox.get(toHex(effectId))
    requireRule(record, 'EFFECT_NOT_FOUND')
    const core = outboxExportCore(record)
    const id = exportId(core)
    const inputCert = executed.executedInputCert
    const executionCert = certifyExecution(coverage, execution, opts, ledger.binding)
    // Export at the executed height. A newer, interrupted tip cannot authenticate this opening.
    const certifiedFrontier: CertifiedFrontier = { inputFrontier: coverage, inputCert, execution: {
      executedInputFrontier: coverage, executedInputCert: inputCert, executionFrontier: execution, executionCert,
    } }
    return structuredClone<CertifiedExport>({ core, exportId: id, payload: record.payload, opening: ledger.state.opening('outbox', effectId),
      claimBundle: { ...rest, coverage, execution, artifacts: { ...artifacts, certifiedFrontier },
        subject: { ...subject, stateOrValueRef: { kind: 'certified-export', exportId: id,
          claimedOutputDigest: core.payloadDigest, domainStateRoot: execution.domainStateRoot } } },
    })
  }
}

export class LedgerWorkspaceSession {
  private readonly id: Bytes32
  private readonly authority: AuthorityHistory
  private readonly ledgers = new Map<string, LedgerDomain>()
  private readonly documents = new Map<string, CollaborativeDomain>()
  private readonly verify: SignatureVerifier
  private readonly clock: () => bigint
  constructor(options: WorkspaceOptions) {
    this.id = new Uint8Array(fixedBytes(options.logId))
    this.verify = options.verifySignature ?? verifyMLDSA65Sync
    this.clock = options.clock ?? (() => BigInt(Date.now()))
    this.authority = new AuthorityHistory(this.id, {
      committee: structuredClone(options.authorityCommittee), verifySignature: this.verify,
    })
  }

  get logId() { return new Uint8Array(this.id) }
  authorityAt(height: bigint) { return this.authority.at(height) }
  advanceAuthority(update: AuthorityUpdate, commitQC: CertificateSource) {
    return this.authority.append(structuredClone(update), commitQC, checkedUint(this.clock()))
  }
  closedDependencies(height: bigint) {
    return closedAuthorityDependencies(this.authority.claim(height))
  }

  private unused(id: string) {
    requireRule(id && id !== 'authority' && !this.documents.has(id) && !this.ledgers.has(id), 'DOMAIN_MISMATCH')
  }
  private ledger(id: string) {
    const domain = this.ledgers.get(id)
    requireRule(domain, 'NOT_LEDGER')
    return domain
  }
  private document(id: string) {
    const domain = this.documents.get(id)
    requireRule(domain, 'NOT_COLLABORATIVE')
    return domain
  }

  /** The domain's declaration in the current authority state; a replica follows only declared domains. */
  private declared(domainId: string) {
    const declaration = this.authority.declaration(this.authority.height, domainId)
    requireRule(declaration, 'DOMAIN_UNDECLARED')
    return declaration
  }
  /**
   * Follow a collaborative domain as the authority domain declares it. Its anchor policy names the
   * signers whose anchors make edits final. A verifier this replica does not implement fails closed.
   */
  addCollaborativeDomain(domainId: string) {
    this.unused(domainId)
    const { lane, finality } = this.declared(domainId)
    requireRule(lane === 'authored-order', 'LANE_MISMATCH')
    requireRule(finality.kind === 'anchor-quorum', 'FINALITY_VERIFIER_UNSUPPORTED')
    this.documents.set(domainId, new CollaborativeDomain(this.id, domainId, this.authority, finality.policy, this.verify))
  }
  previewEdits(domainId: string, edits: readonly VerifiedFact[], observedAtMs: bigint, cut: VerifiedAuthorityCut) {
    return this.document(domainId).preview(edits, observedAtMs, cut)
  }
  /** Advance a collaborative domain's final prefix from held edits and anchor chains; null if the cut holds. */
  foldFinalPrefix(domainId: string, input: AnchoredEdits) {
    return this.document(domainId).fold(structuredClone(input), checkedUint(this.clock()))
  }
  finalThroughMs(domainId: string) { return this.document(domainId).finalThroughMs }
  editStatus(domainId: string, factId: Bytes32) { return this.document(domainId).status(factId) }
  exportFinalHistory(domainId: string) { return this.document(domainId).exportHistory() }

  /** Construct off to the side so failed restores never publish an empty or partial domain. */
  addLedgerDomain(options: LedgerOptions, history?: LedgerHistory, trust: 'owner' | 'none' = 'none') {
    const { beforeFact, wasmInterpreter, ...data } = options
    const { logId, domainId } = options.genesis
    this.unused(domainId)
    requireRule(equalBytes(logId, this.id), 'DOMAIN_MISMATCH')
    const { lane, finality, interpreters } = this.declared(domainId)
    requireRule(lane === 'settled-sequence', 'LANE_MISMATCH')
    requireRule(finality.kind === 'bft-qc', 'FINALITY_VERIFIER_UNSUPPORTED')
    requireRule(equalBytes(committeeConfigHash(finality.committee), committeeConfigHash(options.committee)), 'DECLARATION_MISMATCH')
    requireRule(interpreters.some(name => {
      const entry = this.authority.registryEntry(this.authority.height, 'interpreter', name)
      return entry && toHex(entry.ref) === CRL_INTERPRETER_SHA256
    }), 'INTERPRETER_UNSUPPORTED')
    const domain = new LedgerDomain({ ...structuredClone(data), beforeFact, wasmInterpreter }, this.authority, this.verify)
    if (history) {
      const { checkpoint, batches, pruned } = structuredClone(history)
      if (pruned && (!checkpoint || trust === 'none')) throw new Rejection('HISTORY_UNAVAILABLE')
      if (checkpoint && trust === 'owner') {
        try {
          domain.restore(checkpoint, checkedUint(this.clock()))
        } catch (error) {
          if (!(error instanceof Rejection || error instanceof TypeError || error instanceof RangeError)) throw error
          if (pruned) throw new Rejection('HISTORY_UNAVAILABLE')
          // A complete history permits fallback to independent replay.
        }
      }
      const base = domain.engine.settledHeight
      if (!base && checkpoint && !batches.length) throw new Rejection('HISTORY_UNAVAILABLE')
      for (const { batch, commitQC, rollover } of batches) {
        if (batch.height <= base && !pruned) continue
        if (batch.height > domain.engine.settledHeight + 1n) throw new Rejection('HISTORY_UNAVAILABLE')
        domain.fold(batch, commitQC, checkedUint(this.clock()), rollover)
      }
    }
    this.ledgers.set(domainId, domain)
  }
  /** Explicitly opt into the pinned owner's v3 base on a fresh domain. */
  restoreCheckpoint(options: LedgerOptions, checkpoint: WorkspaceCheckpoint, tail: readonly LedgerReplayBatch[] = []) {
    this.addLedgerDomain(options, { checkpoint, pruned: true, batches: tail }, 'owner')
  }
  prepareBatch(domainId: string, facts: readonly VerifiedFact[], time: bigint, cut: VerifiedAuthorityCut,
      successor?: CommitteeConfig) {
    return this.ledger(domainId).prepare(facts, time, cut, successor)
  }
  foldBatch(batch: VerifiedSettlementBatch, commitQC: CertificateSource, rollover?: EpochRollover) {
    return this.ledger(batch.domainId).fold(structuredClone(batch), commitQC, checkedUint(this.clock()), structuredClone(rollover))
  }
  resumeBatch(cursor: BatchInterruptionCursor) {
    return this.ledger(cursor.domainId).finish(checkedUint(this.clock()), structuredClone(cursor))
  }
  interruptionCursor(domainId: string) { return this.ledger(domainId).engine.cursor }
  cas(domainId: string) { return this.ledger(domainId).engine.cas }
  hydrateProgram(domainId: string, program: Program) {
    const ledger = this.ledger(domainId)
    ledger.engine.cas.hydrate(ledger.hydrateProgram(program))
  }
  exportCheckpoint(domainId: string, sign: (digest: Bytes32) => Uint8Array) {
    return this.ledger(domainId).checkpoint(sign)
  }
  exportHistory(domainId: string) { return this.ledger(domainId).exportHistory() }
  verificationCounts(domainId: string) { return this.ledger(domainId).verificationCounts() }
  replayFromGenesis(domainId: string): ReplayResult {
    const ledger = this.ledger(domainId)
    const history = ledger.exportHistory()
    requireRule(!history.pruned, 'HISTORY_UNAVAILABLE')
    const replica = new LedgerDomain({ ...ledger.options, beforeFact: undefined,
      programs: [...ledger.programs.values()] }, this.authority, this.verify)
    for (const { batch, commitQC, rollover } of history.batches) replica.fold(batch, commitQC, 0n, rollover)
    const executionFrontier = replica.engine.executionFrontier
    requireRule(executionFrontier && replica.engine.computation === 'local-replay', 'HISTORY_UNAVAILABLE')
    return { computation: 'local-replay', genesisRoot: replica.genesisRoot, executionFrontier }
  }
  ledgerBinding(domainId: string) {
    const ledger = this.ledger(domainId)
    const { epoch, contractHash } = ledger.engine.config
    return structuredClone({ ...ledger.subject, genesisRoot: ledger.genesisRoot, committee: ledger.binding.committee,
      epoch, contractHash })
  }

  readView(): LedgerReadView {
    const snapshots = new Map<string, DomainSnapshot>()
    if (this.authority.height) {
      const claim = this.authority.claim(this.authority.height)
      snapshots.set('authority', { claim, root: claim.bundle.subject.authorityRoot })
    }
    for (const [id, domain] of this.documents) snapshots.set(id, {
      root: domain.root, claim: domain.claim, document: documentBytes(domain.ordered),
    })
    for (const [id, domain] of this.ledgers) {
      const state = domain.engine.state, claim = domain.claim
      const binding = domain.decisions.get(domain.engine.settledHeight)?.binding ?? domain.binding
      snapshots.set(id, { root: state.domainStateRoot, input: domain.input, claim,
        certified: claim ? undefined : domain.inputOnlyCertificate, ledger: { state, binding } })
    }
    return new LedgerReadView(snapshots, checkedUint(this.clock()))
  }
}
