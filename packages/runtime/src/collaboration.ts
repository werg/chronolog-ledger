import {
  anchorFaultModel, anchorPolicyHash, checkedUint, decideFinalPrefix, domainStateRoot, encodeAnchorChains, equalBytes,
  fixedBytes, inputFrontierHash, sha256, tableRoot, toHex, utf8, verifyMLDSA65Sync,
  type AnchorPolicy, type AnchorStatement, type Bytes32, type FactDecision, type FinalPrefixInput, type ProvisionalOverlay,
  type SignatureVerifier, type VerifiedAuthorityCut, type VerifiedClaim, type VerifiedFact, type VerifiedFinalPrefix,
} from '@chronolog-ledger/core'
import { authoredFacts, orderAuthoredFacts, type AuthoredFact } from '@chronolog-ledger/crl-ref'
import { authenticatedKey, linkOf, type AuthorityHistory } from './authority.js'
import { digest, encode, requireRule } from './certificates.js'
import { domainClaim } from './claims.js'

/** Offline edits are immutable fragments. The canonical document is the ordered sequence of fragments. */
export function authorEdit(logId: Bytes32, domainId: string, principalId: Bytes32,
    authorTime: bigint | null, payload: Uint8Array): VerifiedFact {
  const factId = digest([fixedBytes(logId), domainId, fixedBytes(principalId), authorTime, payload])
  return structuredClone({ factId, principalId, authorTime, payload })
}

export function documentBytes(facts: readonly AuthoredFact[]): Uint8Array {
  return encode(facts.map(f => f.payload))
}

/** What a replica holds for a collaborative domain: edits it has seen and the policy signers' anchor chains. */
export interface AnchoredEdits {
  readonly edits: readonly VerifiedFact[]
  readonly anchors: readonly (readonly AnchorStatement[])[]
  readonly authorityCut: VerifiedAuthorityCut
}

export class CollaborativeDomain {
  private facts = new Map<string, AuthoredFact>()
  private held = new Map<string, VerifiedFact>()
  private decisions: ReadonlyMap<string, FactDecision> = new Map()
  private frontier?: FinalPrefixInput
  private readonly history: VerifiedFinalPrefix[] = []
  private readonly policyHash: Bytes32
  claim?: VerifiedClaim

  /** `policy` is the domain's genesis settlement policy: the signers whose anchors make edits final. */
  constructor(private readonly logId: Bytes32, private readonly domainId: string,
      private readonly authority: AuthorityHistory, private readonly policy: AnchorPolicy,
      private readonly verify: SignatureVerifier = verifyMLDSA65Sync) {
    this.policyHash = anchorPolicyHash(policy)
  }

  private rootFor(ordered: readonly AuthoredFact[]) {
    const state = encode(ordered.map(f => [f.effectiveTimeMs, f.principalId, f.factId, f.payload]))
    return domainStateRoot({ logId: this.logId, domainId: this.domainId, paramsRoot: null,
      topicsRoot: tableRoot([[utf8('document'), state]]), prefixBindingsRoot: null,
      headsRoot: null, sealsRoot: null, requestRoot: null, receiptsRoot: null })
  }
  get root() { return this.rootFor(this.ordered) }
  get ordered() { return orderAuthoredFacts([...this.facts.values()]) }
  get finalThroughMs() { return this.frontier?.finalThroughMs ?? null }
  exportHistory() { return structuredClone(this.history) }
  /** How the policy signers decided a held edit: accepted, refused (`late`) or undecided. */
  status(factId: Bytes32): FactDecision | undefined { return this.decisions.get(toHex(factId)) }

  private checkEdit(f: VerifiedFact) {
    requireRule(f.payload && !f.intent && !f.agreements && !f.exports &&
      equalBytes(f.factId, authorEdit(this.logId, this.domainId, f.principalId, f.authorTime, f.payload).factId),
    'INVALID_EDIT')
  }

  private merge(input: VerifiedFinalPrefix | ProvisionalOverlay) {
    const snapshot = this.authority.resolve(input.authorityCut)
    const next = new Map(this.facts)
    const horizon = this.finalThroughMs
    const edits = input.kind === 'final-prefix' ? input.orderedFacts : input.overlayFacts
    for (const f of edits) this.checkEdit(f)
    for (const fact of authoredFacts(input)) {
      const key = toHex(fact.factId)
      if (next.has(key)) continue
      authenticatedKey(snapshot, fact.principalId)
      // Chronolog refuses an edit authored at or before a closed window as `late`.
      requireRule(horizon === null || fact.effectiveTimeMs > horizon, 'late')
      next.set(key, fact)
    }
    return next
  }

  /** The document with provisional edits shown at once; nothing waits for finality. */
  preview(overlayFacts: readonly VerifiedFact[], provisionalObservedAtMs: bigint, authorityCut: VerifiedAuthorityCut) {
    const next = this.merge({ kind: 'provisional-overlay', logId: this.logId, domainId: this.domainId,
      baseFrontierHash: this.frontier ? inputFrontierHash(this.frontier) : null,
      overlayFacts, provisionalObservedAtMs, authorityCut, dependencies: {} })
    return documentBytes(orderAuthoredFacts([...next.values()]))
  }

  /**
   * Advance the final prefix from the edits and anchor chains this replica holds. The cut and every
   * decision come from `decideFinalPrefix` under the genesis policy; edits the signers refused stay out.
   * Returns null when the cut does not move.
   */
  fold(input: AnchoredEdits, verifiedAtMs: bigint) {
    for (const f of input.edits) {
      this.checkEdit(f)
      requireRule(f.authorTime !== null, 'MISSING_AUTHOR_TIME')
    }
    const held = new Map(this.held)
    for (const f of input.edits) held.set(toHex(f.factId), structuredClone(f))
    const decided = decideFinalPrefix({ logId: toHex(this.logId), domain: this.domainId, policy: this.policy,
      chains: input.anchors, verify: this.verify,
      facts: [...held.values()].map(f => ({ id: toHex(f.factId), authorTime: Number(checkedUint(f.authorTime!)) })) })
    requireRule(decided.ok, decided.ok ? '' : decided.code)
    const { finalThroughMs, finalFacts, decisions, tips } = decided.value
    const prior = this.frontier
    requireRule(finalThroughMs === null ? !prior : !prior || BigInt(finalThroughMs) >= prior.finalThroughMs, 'FINAL_CUT_REGRESSION')
    // Decisions never change once made: every edit already folded is still accepted.
    for (const key of this.facts.keys()) requireRule(decisions.get(key) === 'accepted', 'FINAL_DECISION_CHANGED')
    this.held = held
    this.decisions = decisions
    if (finalThroughMs === null || (prior && BigInt(finalThroughMs) === prior.finalThroughMs)) return null
    // decideFinalPrefix lists final facts in authored order; fixed-length lowercase hex sorts as the bytes do.
    const fresh = finalFacts.filter(f => !this.facts.has(f.id)).map(f => held.get(f.id)!)
    const cut = BigInt(finalThroughMs)
    const predecessorHash = prior?.statementHash ?? null
    const tipList = [...tips].sort(([a], [b]) => (a < b ? -1 : 1))
    const statementHash = digest([predecessorHash, this.policyHash, cut, tipList, fresh.map(f => f.factId)])
    const advance: VerifiedFinalPrefix = { kind: 'final-prefix', logId: this.logId, domainId: this.domainId,
      policyHash: this.policyHash, finalThroughMs: cut, statementHash, predecessorHash, orderedFacts: fresh,
      authorityCut: input.authorityCut, dependencies: {} }
    requireRule(input.authorityCut.authorityHeight >= (prior?.authorityLink.authorityHeight ?? 0n), 'AUTHORITY_REGRESSION')
    const next = this.merge(advance)
    const ordered = orderAuthoredFacts([...next.values()])
    const { orderedFacts, authorityCut, ...fields } = advance
    const coverage: FinalPrefixInput = { ...fields, orderingMode: 'authored-crdt', authorityLink: linkOf(authorityCut),
      closedEnvironment: false, inputCommitment: digest(ordered.map(f => [f.effectiveTimeMs, f.principalId, f.factId])),
      factCount: BigInt(next.size) }
    const execution = { inputFrontierHash: inputFrontierHash(coverage), domainStateRoot: this.rootFor(ordered),
      statementFuelUsed: BigInt(orderedFacts.length) }
    this.claim = domainClaim({ coverage, execution, verifiedAtMs,
      inputCert: { kind: 'anchor-final', policyHash: this.policyHash, anchorsCbor: encodeAnchorChains(input.anchors) },
      faultModel: anchorFaultModel(this.policy), authority: this.authority.claim(authorityCut.authorityHeight),
      programHash: sha256(utf8('document')), configHash: this.policyHash, bindingSealed: false })
    this.facts = next
    this.frontier = coverage
    this.history.push(advance)
    return structuredClone(execution)
  }
}
