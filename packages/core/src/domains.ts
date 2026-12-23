import {
  AnchorBook, decideDomain, principalOf, resolveSettlement, settlementPolicyProblem, staticSignerSegments,
  type AnchorStatement, type FactDecision, type SettlementPolicy,
} from '@chronolog/peer-session'

/**
 * Sovereign domains are Chronolog's (`docs/SOVEREIGN_DOMAINS.md`): the genesis states each domain's
 * record (`DomainRecord`: lane, finality verifier, privacy, fact fuel, registry names it uses), the
 * authority domain rotates and seals it, and Chronolog refuses what it cannot run. The ledger adds no
 * record of its own; it registers its CRL interpreter (`ledgerRegistration` in the runtime package).
 * What stays here is the offline use of the `anchor-quorum` verifier for signers given by key.
 */
export { committeePolicy, notaryPolicy, signAnchorStatement, verifyAnchorStatement, anchorStatementHash } from '@chronolog/peer-session'
export type { AnchorStatement, DomainOptions, DomainPrivacy, DomainRecord, FactDecision, SettlementPolicy, VerifierBinding } from '@chronolog/peer-session'

/**
 * A Chronolog settlement policy a verifier can apply without the log's authority state: signers given
 * by key, weighted or not (`notaryPolicy(key)`, `committeePolicy(signers, quorum)`), never by role.
 */
export type AnchorPolicy = Exclude<SettlementPolicy, 'none'>

/** Why the policy cannot be used offline, or null. */
export function anchorPolicyProblem(p: AnchorPolicy): string | null {
  if (p === null || typeof p !== 'object') return 'policy'
  const problem = settlementPolicyProblem(p)
  if (problem) return problem
  if (p.signers.roles?.length || !p.signers.keys?.length) return 'signers must be keys'
  return null
}

function resolved(p: AnchorPolicy) {
  const problem = anchorPolicyProblem(p)
  if (problem) throw new TypeError('ANCHOR_POLICY_INVALID: ' + problem)
  return resolveSettlement(p)!
}

export interface AnchorFinality {
  readonly decisions: ReadonlyMap<string, FactDecision>
  readonly finalThroughMs: number | null
  /** Accepted facts at or before the cut, in authored order (authorTime, factId). */
  readonly finalFacts: readonly { readonly id: string; readonly authorTime: number }[]
  /** Each signer's last usable statement hash. */
  readonly tips: ReadonlyMap<string, string>
}

/**
 * Decide held facts and the final cut with Chronolog's `AnchorBook` and `decideDomain`, for a domain
 * whose signers are fixed keys (each counting its weight). A statement from a non-signer or one the
 * book refuses is an error, because the statements given here are evidence that must all check.
 */
export function decideAnchorFinality(input: {
  readonly logId: string
  readonly domain: string
  readonly policy: AnchorPolicy
  readonly statements: readonly AnchorStatement[]
  readonly facts: readonly { readonly id: string; readonly authorTime: number }[]
}): { readonly ok: true; readonly value: AnchorFinality } | { readonly ok: false; readonly code: string } {
  let policy
  try { policy = resolved(input.policy) } catch { return { ok: false, code: 'anchor:policy_invalid' } }
  const book = new AnchorBook(input.logId, input.domain)
  for (const s of input.statements) {
    if (!policy.keys.includes(principalOf(s.signer))) return { ok: false, code: 'anchor:unknown_signer' }
    if (book.add(s) === 'invalid') return { ok: false, code: 'anchor:invalid' }
  }
  const { decisions, finalThroughMs } = decideDomain({ book, policy, segments: staticSignerSegments(policy),
    signersKnownThrough: Number.POSITIVE_INFINITY, facts: input.facts.map(f => ({ id: f.id, aliases: [f.id], t: f.authorTime })) })
  const finalFacts = finalThroughMs === null ? [] : input.facts
    .filter(f => f.authorTime <= finalThroughMs && decisions.get(f.id) === 'accepted')
    .sort((a, b) => a.authorTime - b.authorTime || (a.id < b.id ? -1 : a.id > b.id ? 1 : 0))
  const tips = new Map<string, string>()
  for (const key of policy.keys) { const tip = book.tip(principalOf(key)); if (tip) tips.set(key, tip.hash) }
  return { ok: true, value: { decisions, finalThroughMs, finalFacts, tips } }
}
