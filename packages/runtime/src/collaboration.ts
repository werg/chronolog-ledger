import {
  checkedUint, domainStateRoot, equalBytes, fixedBytes, inputFrontierHash, sha256, tableRoot, toHex, utf8,
  type Bytes32, type NotaryCutInput, type ProvisionalOverlay, type VerifiedAuthorityCut,
  type VerifiedClaim, type VerifiedFact, type VerifiedNotaryCut,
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

export class CollaborativeDomain {
  private facts = new Map<string, AuthoredFact>()
  private frontier?: NotaryCutInput
  private readonly history: VerifiedNotaryCut[] = []
  claim?: VerifiedClaim

  constructor(private readonly logId: Bytes32, private readonly domainId: string,
      private readonly authority: AuthorityHistory) {}

  private rootFor(ordered: readonly AuthoredFact[]) {
    const state = encode(ordered.map(f => [f.effectiveTimeMs, f.principalId, f.factId, f.payload]))
    return domainStateRoot({ logId: this.logId, domainId: this.domainId, paramsRoot: null,
      topicsRoot: tableRoot([[utf8('document'), state]]), prefixBindingsRoot: null,
      headsRoot: null, sealsRoot: null, requestRoot: null, receiptsRoot: null })
  }
  get root() { return this.rootFor(this.ordered) }
  get ordered() { return orderAuthoredFacts([...this.facts.values()]) }
  exportHistory() { return structuredClone(this.history) }

  private merge(input: VerifiedNotaryCut | ProvisionalOverlay) {
    const snapshot = this.authority.resolve(input.authorityCut)
    const next = new Map(this.facts)
    const horizon = this.frontier?.authoredThroughMs ?? null
    const edits = input.kind === 'notary-cut' ? input.orderedFacts : input.overlayFacts
    for (const f of edits) {
      requireRule(f.payload && !f.intent && !f.agreements && !f.exports &&
        equalBytes(f.factId, authorEdit(this.logId, this.domainId, f.principalId, f.authorTime, f.payload).factId),
      'INVALID_EDIT')
    }
    for (const fact of authoredFacts(input)) {
      const key = toHex(fact.factId)
      if (next.has(key)) continue
      authenticatedKey(snapshot, fact.principalId)
      requireRule(horizon === null || fact.effectiveTimeMs > horizon, 'AUTHORED_HORIZON_CLOSED')
      next.set(key, fact)
    }
    return next
  }

  preview(overlayFacts: readonly VerifiedFact[], provisionalObservedAtMs: bigint, authorityCut: VerifiedAuthorityCut) {
    const next = this.merge({ kind: 'provisional-overlay', logId: this.logId, domainId: this.domainId,
      baseFrontierHash: this.frontier ? inputFrontierHash(this.frontier) : null,
      overlayFacts, provisionalObservedAtMs, authorityCut, dependencies: {} })
    return documentBytes(orderAuthoredFacts([...next.values()]))
  }

  /** The notary adapter authenticates receipts before supplying a VerifiedNotaryCut. */
  fold(cut: VerifiedNotaryCut, verifiedAtMs: bigint) {
    const prior = this.frontier
    requireRule(equalBytes(cut.logId, this.logId) && cut.domainId === this.domainId &&
      equalBytes(digest(cut.predecessorHash), digest(prior?.statementHash ?? null)) &&
      (!prior || equalBytes(prior.notaryId, cut.notaryId)) &&
      checkedUint(cut.receiptWatermarkMs) >= (prior?.receiptWatermarkMs ?? 0n) &&
      cut.authorityCut.authorityHeight >= (prior?.authorityLink.authorityHeight ?? 0n), 'NOTARY_CHAIN_MISMATCH')
    fixedBytes(cut.notaryId)
    if (cut.authoredThroughMs !== null) checkedUint(cut.authoredThroughMs)
    const horizon = prior?.authoredThroughMs ?? null
    requireRule(horizon === null || (cut.authoredThroughMs !== null && cut.authoredThroughMs >= horizon),
      'AUTHORED_HORIZON_REGRESSION')
    const next = this.merge(cut)
    const ordered = orderAuthoredFacts([...next.values()])
    const { orderedFacts, authorityCut, ...fields } = cut
    const coverage: NotaryCutInput = { ...fields, orderingMode: 'authored-crdt', authorityLink: linkOf(authorityCut),
      closedEnvironment: false, inputCommitment: digest(ordered.map(f => [f.effectiveTimeMs, f.principalId, f.factId])),
      factCount: BigInt(next.size) }
    const execution = { inputFrontierHash: inputFrontierHash(coverage), domainStateRoot: this.rootFor(ordered),
      statementFuelUsed: BigInt(orderedFacts.length) }
    this.claim = domainClaim({ coverage, execution, verifiedAtMs,
      inputCert: { kind: 'notary-statement', statementCbor: encode(coverage) },
      faultModel: { kind: 'none', revisable: true }, authority: this.authority.claim(authorityCut.authorityHeight),
      programHash: sha256(utf8('document')), configHash: digest([cut.notaryId]), bindingSealed: false })
    this.facts = next
    this.frontier = coverage
    this.history.push(cut)
    return structuredClone(execution)
  }
}
