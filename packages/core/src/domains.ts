import {
  AnchorBook, decideDomain, resolveSettlement, settlementPolicyProblem,
  type AnchorStatement, type FactDecision, type SettlementPolicy,
} from '@chronolog/peer-session'
import { array, encodeLedgerCbor, text, uint } from './cbor.js'
import { fixedBytes, sha256 } from './ids.js'
import type { Bytes32 } from './types.js'

export { committeePolicy, notaryPolicy, signAnchorStatement, verifyAnchorStatement, anchorStatementHash } from '@chronolog/peer-session'
export type { AnchorStatement, FactDecision, SettlementPolicy } from '@chronolog/peer-session'

/**
 * Sovereign domains (Chronolog `docs/SOVEREIGN_DOMAINS.md`). The authority domain states, for each
 * domain, how it is ordered, what makes it final, which interpreters and proof verifiers it uses,
 * and what it exposes. Consensus is chosen per domain. External engines (a BFT cluster, a sequencer,
 * another chain, a prover) only produce evidence; the pinned verifier named here decides.
 */
export type OrderingLane = 'authored-order' | 'settled-sequence'

/**
 * What makes a domain final: a verifier and its parameters, Chronolog's `VerifierBinding`
 * (ledger-cr 90c177ed `log-session-types.ts`), which has `anchor-quorum` only. The other verifiers
 * are the ledger's reserved names: a replica refuses to follow them. Every field is JSON (byte
 * strings as lowercase hex) because the record travels as an authority-domain JSON value.
 */
export type VerifierBinding =
  /** Chronolog anchor finality from the signers of `policy`; `policy: 'none'` makes nothing final. */
  | { readonly verifier: 'anchor-quorum'; readonly policy: SettlementPolicy }
  /** A weighted BFT committee's quorum certificates over each settled batch, the committee pinned by its config hash. */
  | { readonly verifier: 'bft-qc'; readonly committeeConfigHash: string }
  /** A single sequencer's signed batches (its 32-byte key). */
  | { readonly verifier: 'sequencer'; readonly sequencer: string }
  /** Batches final after an unchallenged window; fraud proofs go through `proofVerifier`. */
  | { readonly verifier: 'optimistic'; readonly challengeWindowMs: number; readonly proofVerifier: string }
  /** Inclusion under another system's committed checkpoints, checked by `proofVerifier`. */
  | { readonly verifier: 'external-anchor'; readonly system: string; readonly proofVerifier: string }
  /** A validity proof per advance, checked by `proofVerifier` for `relationId`. */
  | { readonly verifier: 'zk-validity'; readonly proofVerifier: string; readonly relationId: string }

/** Per-domain privacy, one field per concern (SOVEREIGN_DOMAINS.md §6). */
export interface DomainPrivacy {
  readonly content: 'public' | { readonly group: string }
  readonly authorTime: 'shown' | 'sealed'
  readonly author: 'shown' | 'pseudonym'
  readonly hostView: 'store-and-relay' | 'opaque'
  readonly disclosure: { readonly exports: 'none' | 'consented' | 'public' }
}
export const PUBLIC_DOMAIN: DomainPrivacy = Object.freeze({
  content: 'public', authorTime: 'shown', author: 'shown', hostView: 'store-and-relay',
  disclosure: Object.freeze({ exports: 'public' }),
}) as DomainPrivacy

/**
 * A domain's record (SOVEREIGN_DOMAINS.md §1), in the field shape of Chronolog's genesis v2
 * `DomainRecord` (ledger-cr 90c177ed), with §1's registry names. It lives in the page log's
 * authority domain, admin-written and sealable; a replica follows a domain only as its record
 * states (`LedgerSession`, `declarationRefusal`).
 */
export interface DomainRecord {
  readonly domain: string
  readonly topics: readonly string[]
  readonly isDefaultDomain: boolean
  readonly lane: OrderingLane
  readonly finality: VerifierBinding
  readonly privacy: DomainPrivacy
  /** Most fuel one fact may spend folding; absent: Chronolog's default (1,000,000). */
  readonly factFuel?: number
  /** Names from the log's interpreter registry. */
  readonly interpreters?: readonly string[]
  /** Names from the log's proof-verifier registry. */
  readonly proofVerifiers?: readonly string[]
}

/** An entry of the interpreter or proof-verifier registry kept in the authority domain. */
export interface RegistryEntry {
  readonly registry: 'interpreter' | 'proof'
  readonly name: string
  /** Digest of the pinned program (for the CRL interpreter, `CRL_INTERPRETER_SHA256`). */
  readonly ref: Bytes32
  readonly profile: string
}

/** The pinned program each verifier names. A replica that does not implement one cannot follow the domain. */
export const FINALITY_VERIFIER_PROGRAMS = {
  'anchor-quorum': 'chronolog/finality/anchor-quorum',
  'bft-qc': 'chronolog/finality/bft-qc',
  'sequencer': 'chronolog/finality/sequencer',
  'optimistic': 'chronolog/finality/optimistic',
  'external-anchor': 'chronolog/finality/external-anchor',
  'zk-validity': 'chronolog/finality/zk-validity',
} as const

/** The program a binding runs. Weighted anchors (`chronolog/finality/weighted-anchors`) are Chronolog's CR-7, not yet on main. */
export const finalityProgram = (f: VerifierBinding): string => FINALITY_VERIFIER_PROGRAMS[f.verifier]

/** Nothing becomes final under this binding. */
export const finalizesNothing = (f: VerifierBinding) => f.verifier === 'anchor-quorum' && f.policy === 'none'

const isHex32 = (x: unknown) => typeof x === 'string' && /^[0-9a-f]{64}$/.test(x)

/** Whether a binding's parameters are well formed. */
function finalityParamsOk(f: VerifierBinding): boolean {
  switch (f.verifier) {
    case 'anchor-quorum': return f.policy === 'none' || (f.policy !== null && typeof f.policy === 'object' && settlementPolicyProblem(f.policy) === null)
    case 'bft-qc': return isHex32(f.committeeConfigHash)
    case 'sequencer': return isHex32(f.sequencer)
    case 'optimistic': return Number.isSafeInteger(f.challengeWindowMs) && f.challengeWindowMs >= 0
    case 'external-anchor': return typeof f.system === 'string' && f.system.length > 0
    case 'zk-validity': return isHex32(f.relationId)
  }
}

const names = (xs: readonly string[] | undefined) => xs === undefined || (Array.isArray(xs) &&
  xs.every(x => typeof x === 'string' && x.length > 0) && new Set(xs).size === xs.length)

function privacyProblem(p: DomainPrivacy): boolean {
  return !p || !(p.content === 'public' || (typeof p.content === 'object' && typeof p.content.group === 'string' && !!p.content.group)) ||
    !['shown', 'sealed'].includes(p.authorTime) || !['shown', 'pseudonym'].includes(p.author) ||
    !['store-and-relay', 'opaque'].includes(p.hostView) || !['none', 'consented', 'public'].includes(p.disclosure?.exports)
}

/**
 * Whether two settlement policies are the same as Chronolog resolves them (signer roles and keys as
 * sets, quorum, windows). The record lives in the authority domain, so roles are as pinnable as keys.
 */
export function settlementPoliciesEqual(a: SettlementPolicy, b: SettlementPolicy): boolean {
  if (a === 'none' || b === 'none') return a === b
  try {
    const [x, y] = [resolveSettlement(a)!, resolveSettlement(b)!]
    const set = (xs: readonly string[]) => [...new Set(xs)].sort().join('\n')
    return set(x.roles) === set(y.roles) && set(x.keys) === set(y.keys) && x.quorum === y.quorum &&
      x.slackMs === y.slackMs && x.intervalMs === y.intervalMs && x.maxFutureSkewMs === y.maxFutureSkewMs
  } catch { return false }
}

/** Why a record cannot be made, or null (the field that is wrong). */
export function domainRecordProblem(d: DomainRecord): string | null {
  if (d === null || typeof d !== 'object') return 'record'
  if (typeof d.domain !== 'string' || !d.domain.length || d.domain.length > 256 || d.domain === 'authority') return 'domain'
  if (!names(d.topics) || !Array.isArray(d.topics)) return 'topics'
  if (typeof d.isDefaultDomain !== 'boolean') return 'isDefaultDomain'
  if (d.lane !== 'authored-order' && d.lane !== 'settled-sequence') return 'lane'
  if (!d.finality || !Object.hasOwn(FINALITY_VERIFIER_PROGRAMS, d.finality.verifier)) return 'finality'
  if (d.finality.verifier === 'anchor-quorum' && !finalityParamsOk(d.finality)) return 'finality'
  // Anchor finality decides an authored-order time cut; batch verifiers decide a settled-sequence position.
  if ((d.lane === 'authored-order') !== (d.finality.verifier === 'anchor-quorum') && !finalizesNothing(d.finality)) return 'lane'
  if (privacyProblem(d.privacy)) return 'privacy'
  if (d.factFuel !== undefined && (!Number.isSafeInteger(d.factFuel) || d.factFuel <= 0)) return 'factFuel'
  if (!names(d.interpreters)) return 'interpreters'
  if (!names(d.proofVerifiers)) return 'proofVerifiers'
  if ('proofVerifier' in d.finality && !(d.proofVerifiers ?? []).includes(d.finality.proofVerifier)) return 'proofVerifiers'
  if (!finalityParamsOk(d.finality)) return 'finality'
  return null
}

export function registryEntryProblem(e: RegistryEntry): string | null {
  if (e.registry !== 'interpreter' && e.registry !== 'proof') return 'registry'
  if (typeof e.name !== 'string' || !e.name.length || typeof e.profile !== 'string' || !e.profile.length) return 'name'
  try { fixedBytes(e.ref) } catch { return 'ref' }
  return null
}

// --- The anchor-quorum verifier: Chronolog's own anchor finality, applied offline ---

/**
 * A Chronolog settlement policy a replica can apply without the log's authority state: signers given
 * by key (`notaryPolicy(key)` or `committeePolicy(keys, quorum)`), not by role.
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

/** Canonical bytes of a policy as Chronolog resolves it: keys sorted, quorum, windows. */
export function encodeAnchorPolicy(p: AnchorPolicy): Uint8Array {
  const r = resolved(p)
  return encodeLedgerCbor(array([text('chronolog-ledger/anchor-policy/v2'), array([...r.keys].sort().map(text)),
    typeof r.quorum === 'number' ? uint(BigInt(r.quorum)) : text(r.quorum),
    uint(BigInt(r.slackMs)), uint(BigInt(r.intervalMs)), uint(BigInt(r.maxFutureSkewMs))]))
}
export const anchorPolicyHash = (p: AnchorPolicy): Bytes32 => sha256(encodeAnchorPolicy(p))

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
 * whose signers are fixed keys. A statement from a non-signer or one the book refuses is an error,
 * because the statements given here are evidence that must all check.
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
    if (!policy.keys.includes(s.signer)) return { ok: false, code: 'anchor:unknown_signer' }
    if (book.add(s) === 'invalid') return { ok: false, code: 'anchor:invalid' }
  }
  const { decisions, finalThroughMs } = decideDomain({ book, policy, segments: [{ from: Number.NEGATIVE_INFINITY, signers: policy.keys }],
    signersKnownThrough: Number.POSITIVE_INFINITY, facts: input.facts.map(f => ({ id: f.id, aliases: [f.id], t: f.authorTime })) })
  const finalFacts = finalThroughMs === null ? [] : input.facts
    .filter(f => f.authorTime <= finalThroughMs && decisions.get(f.id) === 'accepted')
    .sort((a, b) => a.authorTime - b.authorTime || (a.id < b.id ? -1 : a.id > b.id ? 1 : 0))
  const tips = new Map<string, string>()
  for (const key of policy.keys) { const tip = book.tip(key); if (tip) tips.set(key, tip.hash) }
  return { ok: true, value: { decisions, finalThroughMs, finalFacts, tips } }
}
