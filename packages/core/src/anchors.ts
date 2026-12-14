import { array, bytes, encodeLedgerCbor, nil, text, uint, type CborVal } from './cbor.js'
import { concatBytes, fromHex, sha256, toHex, utf8 } from './sha256.js'
import type { CommitteeConfig, FinalityFaultModel, SignatureVerifier } from './types.js'

/**
 * Chronolog finality anchors, read offline.
 *
 * A signer named in a log's genesis settlement policy publishes a hash-chained sequence
 * of statements per domain, each listing the entries it has seen. Chronolog decides the
 * final cut from them. The ledger never waits on that cut in ordinary flows; it reads
 * anchors only when a transaction opts into settlement, for example to verify an exported
 * claim without contacting the log. The wire shape and signed bytes match
 * `@chronolog/peer-session` `log-anchors.ts` on Chronolog main.
 */
export const ANCHOR_SIGNING_TAG = 'chronolog/anchor/v1'
export const MAX_ANCHOR_COVERS = 4096

export type AnchorCover = readonly [entryId: string, authorTime: number | null]

export interface AnchorStatementBody {
  readonly logId: string
  readonly domain: string
  /** ML-DSA-65 public key, lowercase hex. */
  readonly signer: string
  readonly seq: number
  /** Hash of the signer's previous statement for this domain; null at seq 0. */
  readonly prev: string | null
  /** The signer's clock; it never decreases along the chain. */
  readonly atMs: number
  /** Newly listed entries, strictly ascending by id, with the author time each shows. */
  readonly covers: readonly AnchorCover[]
}

export interface AnchorStatement extends AnchorStatementBody {
  readonly v: 1
  readonly signature: Uint8Array
}

const HASH = /^[0-9a-f]{64}$/
const KEY = /^[0-9a-f]{3904}$/

const safe = (n: unknown): n is number => typeof n === 'number' && Number.isSafeInteger(n) && n >= 0

/** The bytes a signer signs and hashes: the tag, then canonical CBOR of the body fields. */
export function anchorStatementPreimage(s: AnchorStatementBody): Uint8Array {
  const covers: CborVal[] = s.covers.map(([id, t]) => array([text(id), t === null ? nil : uint(BigInt(t))]))
  const body = array([text(s.logId), text(s.domain), text(s.signer), uint(BigInt(s.seq)),
    s.prev === null ? nil : text(s.prev), uint(BigInt(s.atMs)), array(covers)])
  return concatBytes(utf8(ANCHOR_SIGNING_TAG), encodeLedgerCbor(body))
}

export const anchorStatementHash = (s: AnchorStatementBody): string => toHex(sha256(anchorStatementPreimage(s)))

/** The first malformed field, or null. The signature is checked separately. */
export function anchorStatementProblem(s: AnchorStatement): string | null {
  if (s === null || typeof s !== 'object' || s.v !== 1) return 'version'
  if (typeof s.logId !== 'string' || !HASH.test(s.logId)) return 'logId'
  if (typeof s.domain !== 'string' || s.domain.length === 0 || s.domain.length > 256) return 'domain'
  if (typeof s.signer !== 'string' || !KEY.test(s.signer)) return 'signer'
  if (!safe(s.seq)) return 'seq'
  if (s.seq === 0 ? s.prev !== null : typeof s.prev !== 'string' || !HASH.test(s.prev)) return 'prev'
  if (!safe(s.atMs) || s.atMs >= 1e15) return 'atMs'
  if (!Array.isArray(s.covers) || s.covers.length > MAX_ANCHOR_COVERS) return 'covers'
  let last = ''
  for (const c of s.covers) {
    if (!Array.isArray(c) || c.length !== 2 || typeof c[0] !== 'string' || !HASH.test(c[0]) || c[0] <= last) return 'covers'
    if (c[1] !== null && !safe(c[1])) return 'covers'
    last = c[0]
  }
  if (!(s.signature instanceof Uint8Array)) return 'signature'
  return null
}

export function verifyAnchorStatement(s: AnchorStatement, verify: SignatureVerifier): boolean {
  try {
    return anchorStatementProblem(s) === null && verify(fromHex(s.signer), anchorStatementPreimage(s), s.signature)
  } catch {
    return false
  }
}

export type AnchorChainResult =
  | { readonly ok: true; readonly hashes: readonly string[] }
  | { readonly ok: false; readonly code: string; readonly seq: number }

/**
 * Check one signer's statements for one domain, from seq 0: each is valid, each names
 * the hash of its predecessor, and the signer's clock never decreases.
 */
export function verifyAnchorChain(statements: readonly AnchorStatement[], verify: SignatureVerifier): AnchorChainResult {
  const hashes: string[] = []
  for (const [i, s] of statements.entries()) {
    const first = statements[0]!
    if (!verifyAnchorStatement(s, verify)) return { ok: false, code: 'anchor:invalid', seq: i }
    if (s.seq !== i) return { ok: false, code: 'anchor:gap', seq: i }
    if (s.logId !== first.logId || s.domain !== first.domain || s.signer !== first.signer)
      return { ok: false, code: 'anchor:foreign', seq: i }
    if (i > 0 && (s.prev !== hashes[i - 1] || s.atMs < statements[i - 1]!.atMs))
      return { ok: false, code: 'anchor:broken_link', seq: i }
    hashes.push(anchorStatementHash(s))
  }
  return { ok: true, hashes }
}

// --- Settlement policies and the final cut ---

/**
 * Who anchors a domain, as named in its genesis. Every policy is a weighted signer set with an
 * accept quorum `q`: a fact is accepted once the signers listing it in time weigh at least `q`,
 * and refused once the signers that closed their window without it weigh more than `W - q`.
 * `notary`, `owners` and `committee` are Chronolog main's `notaryPolicy`, owner roles and
 * `committeePolicy` with unit weights; a weighted committee is CR-7's `{ key, weight }` signers.
 * The kind only describes the policy; decisions use the signers and the quorum alone.
 */
export type AnchorPolicyKind = 'notary' | 'owners' | 'committee'
export interface AnchorSigner {
  /** ML-DSA-65 public key, lowercase hex. */
  readonly key: string
  readonly weight: bigint
}
export interface AnchorPolicy {
  readonly kind: AnchorPolicyKind
  readonly signers: readonly AnchorSigner[]
  readonly quorum: bigint
  /** How long after a fact's author time signers may still list it (Chronolog `slackMs`). */
  readonly slackMs: number
}
export type AnchorQuorum = bigint | 'majority' | 'all' | 'any' | 'two-thirds'

/** Chronolog main's default slack: ten minutes. */
export const DEFAULT_ANCHOR_SLACK_MS = 600_000

const weightOf = (signers: readonly AnchorSigner[]) => signers.reduce((w, s) => w + s.weight, 0n)
/** The accept weight for a named quorum. `majority` and `all` agree with Chronolog's `quorumOf` on unit weights. */
export function quorumWeight(quorum: AnchorQuorum, total: bigint): bigint {
  if (typeof quorum === 'bigint') return quorum < total ? quorum : total
  if (quorum === 'all') return total
  if (quorum === 'any') return 1n
  if (quorum === 'majority') return total / 2n + 1n
  return (2n * total) / 3n + 1n
}

function policy(kind: AnchorPolicyKind, signers: readonly AnchorSigner[], quorum: AnchorQuorum, slackMs: number): AnchorPolicy {
  const p: AnchorPolicy = { kind, signers: [...signers], quorum: quorumWeight(quorum, weightOf(signers)), slackMs }
  const problem = anchorPolicyProblem(p)
  if (problem) throw new TypeError('ANCHOR_POLICY_INVALID: ' + problem)
  return p
}
const unit = (keys: readonly string[]) => keys.map(key => ({ key, weight: 1n }))
/** One key anchors alone, such as a Tendriller host's debounced notary. */
export const notaryAnchorPolicy = (key: string, slackMs = DEFAULT_ANCHOR_SLACK_MS) =>
  policy('notary', unit([key]), 1n, slackMs)
/** The domain's owners anchor; Chronolog's default policy is owners and admins with a majority. */
export const ownersAnchorPolicy = (keys: readonly string[], quorum: AnchorQuorum = 'majority', slackMs = DEFAULT_ANCHOR_SLACK_MS) =>
  policy('owners', unit(keys), quorum, slackMs)
/** A fixed committee. Plain keys have weight 1; weighted signers follow CR-7. The default quorum
 * `two-thirds` (more than 2W/3) tolerates faulty weight below W/3. */
export const committeeAnchorPolicy = (signers: readonly (string | AnchorSigner)[], quorum: AnchorQuorum = 'two-thirds',
  slackMs = DEFAULT_ANCHOR_SLACK_MS) =>
  policy('committee', signers.map(s => typeof s === 'string' ? { key: s, weight: 1n } : s), quorum, slackMs)

/** Why the policy cannot be used, or null. */
export function anchorPolicyProblem(p: AnchorPolicy): string | null {
  if (!['notary', 'owners', 'committee'].includes(p.kind)) return 'kind'
  if (!Array.isArray(p.signers) || p.signers.length === 0 || p.signers.length > 256) return 'signers'
  if (p.signers.some(s => typeof s.key !== 'string' || !KEY.test(s.key) || typeof s.weight !== 'bigint' || s.weight < 1n))
    return 'signers'
  if (new Set(p.signers.map(s => s.key)).size !== p.signers.length) return 'signers must be distinct'
  const total = weightOf(p.signers)
  if (total >= 1n << 64n) return 'total weight'
  if (p.kind === 'notary' && p.signers.length !== 1) return 'a notary policy has one signer'
  if (typeof p.quorum !== 'bigint' || p.quorum < 1n || p.quorum > total) return 'quorum'
  if (!safe(p.slackMs) || p.slackMs > 365 * 86_400_000) return 'slackMs'
  return null
}

/** Canonical bytes of a policy: kind, signers sorted by key with weights, quorum, slack. */
export function encodeAnchorPolicy(p: AnchorPolicy): Uint8Array {
  const problem = anchorPolicyProblem(p)
  if (problem) throw new TypeError('ANCHOR_POLICY_INVALID: ' + problem)
  const signers = [...p.signers].sort((a, b) => (a.key < b.key ? -1 : 1))
  return encodeLedgerCbor(array([text('chronolog-ledger/anchor-policy/v1'), text(p.kind),
    array(signers.map(s => array([text(s.key), uint(s.weight)]))), uint(p.quorum), uint(BigInt(p.slackMs))]))
}
export const anchorPolicyHash = (p: AnchorPolicy): Uint8Array => sha256(encodeAnchorPolicy(p))

export type FactDecision = 'accepted' | 'refused' | 'undecided'
export interface HeldFact {
  /** The fact id, lowercase hex. */
  readonly id: string
  readonly authorTime: number
}
export interface FinalPrefixDecision {
  readonly decisions: ReadonlyMap<string, FactDecision>
  /** The domain is final through this author time; null while nothing is. */
  readonly finalThroughMs: number | null
  /** Accepted facts with author time at or before the cut, in authored order (authorTime, factId). */
  readonly finalFacts: readonly HeldFact[]
  /** Each signer's last usable statement hash (absent when it has none). */
  readonly tips: ReadonlyMap<string, string>
}
export type FinalPrefixResult = { readonly ok: true; readonly value: FinalPrefixDecision } |
  { readonly ok: false; readonly code: string; readonly signer?: string; readonly seq?: number }

interface Usable { readonly statements: readonly AnchorStatement[]; readonly hashes: readonly string[] }

/**
 * Decide each held fact and the final cut from the policy signers' anchor chains, offline.
 *
 * This is Chronolog main's `decideDomain` for one static signer set (an application domain whose
 * keys come from genesis), with weights in place of signer counts: a signer votes `accept` on a fact
 * when it listed the fact (with a matching author time) no later than its first statement dated at
 * least `authorTime + slackMs`, and `veto` when that statement exists without the listing. Two
 * different chains from one signer are an equivocation: only their common prefix counts. Every
 * chain must verify (`verifyAnchorChain`) and belong to `logId`/`domain` and a policy signer.
 */
export function decideFinalPrefix(input: {
  readonly logId: string
  readonly domain: string
  readonly policy: AnchorPolicy
  readonly chains: readonly (readonly AnchorStatement[])[]
  readonly facts: readonly HeldFact[]
  readonly verify: SignatureVerifier
}): FinalPrefixResult {
  const { policy: p } = input
  const problem = anchorPolicyProblem(p)
  if (problem) return { ok: false, code: 'anchor:policy_invalid' }
  const weights = new Map(p.signers.map(s => [s.key, s.weight]))
  const usable = new Map<string, Usable>()
  for (const chain of input.chains) {
    if (!chain.length) continue
    const checked = verifyAnchorChain(chain, input.verify)
    const signer = chain[0]!.signer
    if (!checked.ok) return { ...checked, signer }
    if (chain[0]!.logId !== input.logId || chain[0]!.domain !== input.domain) return { ok: false, code: 'anchor:foreign', signer, seq: 0 }
    if (!weights.has(signer)) return { ok: false, code: 'anchor:unknown_signer', signer }
    const prior = usable.get(signer)
    if (!prior) { usable.set(signer, { statements: chain, hashes: checked.hashes }); continue }
    let common = 0
    while (common < prior.hashes.length && common < checked.hashes.length && prior.hashes[common] === checked.hashes[common]) common++
    const longer = checked.hashes.length > prior.hashes.length ? { statements: chain, hashes: checked.hashes } : prior
    const forked = common < Math.min(prior.hashes.length, checked.hashes.length)
    usable.set(signer, forked ? { statements: longer.statements.slice(0, common), hashes: longer.hashes.slice(0, common) } : longer)
  }
  const slack = p.slackMs
  const total = weightOf(p.signers)
  const latest = (key: string) => usable.get(key)?.statements.at(-1)?.atMs ?? Number.NEGATIVE_INFINITY
  const listed = new Map<string, Map<string, { seq: number; t: number | null }>>()
  for (const [key, u] of usable) {
    const m = new Map<string, { seq: number; t: number | null }>()
    for (const s of u.statements) for (const [id, t] of s.covers) if (!m.has(id)) m.set(id, { seq: s.seq, t })
    listed.set(key, m)
  }
  const vote = (key: string, f: HeldFact): 'accept' | 'veto' | null => {
    const u = usable.get(key)
    if (!u || !u.statements.length) return null
    const at = listed.get(key)!.get(f.id)
    const cover = at && (at.t === null || at.t === f.authorTime) ? at.seq : Number.POSITIVE_INFINITY
    const deadline = u.statements.findIndex(s => s.atMs >= f.authorTime + slack)
    if (deadline < 0) return cover < Number.POSITIVE_INFINITY ? 'accept' : null
    return cover <= deadline ? 'accept' : 'veto'
  }
  // Sealed through: the time by which signers weighing more than W - q have all closed their windows.
  const veto = total - p.quorum + 1n
  let sealedThrough = Number.NEGATIVE_INFINITY
  let sealedWeight = 0n
  for (const s of [...p.signers].sort((a, b) => latest(b.key) - latest(a.key))) {
    sealedWeight += s.weight
    if (sealedWeight >= veto) { sealedThrough = latest(s.key) - slack; break }
  }
  const facts = [...input.facts].sort((a, b) => a.authorTime - b.authorTime || (a.id < b.id ? -1 : a.id > b.id ? 1 : 0))
  const decisions = new Map<string, FactDecision>()
  let cut = sealedThrough
  let prefixDecided = true
  for (const f of facts) {
    let accepts = 0n, vetoes = 0n
    for (const s of p.signers) {
      const v = vote(s.key, f)
      if (v === 'accept') accepts += s.weight
      else if (v === 'veto') vetoes += s.weight
    }
    const decision: FactDecision = accepts >= p.quorum ? 'accepted' : vetoes >= veto ? 'refused' : 'undecided'
    decisions.set(f.id, decision)
    if (decision === 'undecided') {
      if (prefixDecided) cut = Math.min(cut, f.authorTime - 1)
      prefixDecided = false
    }
  }
  // An entry a signer listed that this replica does not hold blocks the cut at its listed time.
  const held = new Set(facts.map(f => f.id))
  for (const m of listed.values()) for (const [id, at] of m) {
    if (!held.has(id)) cut = Math.min(cut, at.t === null ? Number.NEGATIVE_INFINITY : at.t - 1)
  }
  const finalThroughMs = Number.isFinite(cut) ? cut : null
  const finalFacts = finalThroughMs === null ? [] :
    facts.filter(f => f.authorTime <= finalThroughMs && decisions.get(f.id) === 'accepted')
  const tips = new Map<string, string>()
  for (const [key, u] of usable) if (u.hashes.length) tips.set(key, u.hashes.at(-1)!)
  return { ok: true, value: { decisions, finalThroughMs, finalFacts, tips } }
}

/** A settlement committee roster as an anchor policy: member keys with their weights, accepting
 * above two thirds of the weight, the same threshold the committee's certificates use. */
export function anchorPolicyOfCommittee(c: CommitteeConfig, slackMs = DEFAULT_ANCHOR_SLACK_MS): AnchorPolicy {
  return committeeAnchorPolicy(c.members.map(m => ({ key: toHex(m.pubKey), weight: m.weight })), 'two-thirds', slackMs)
}

/** The fault model of a cut decided under `policy` by signers weighing `decidingWeight`. */
export function anchorFaultModel(policy: AnchorPolicy, decidingWeight = policy.quorum): FinalityFaultModel {
  return { kind: 'anchor-quorum', policy: policy.kind, policyHash: anchorPolicyHash(policy),
    quorumWeight: decidingWeight, totalWeight: weightOf(policy.signers) }
}

/** Canonical CBOR of anchor chains, as carried in an `anchor-final` input certification. */
export function encodeAnchorChains(chains: readonly (readonly AnchorStatement[])[]): Uint8Array {
  return encodeLedgerCbor(array(chains.map(chain => array(chain.map(s => array([
    text(s.logId), text(s.domain), text(s.signer), uint(BigInt(s.seq)), s.prev === null ? nil : text(s.prev),
    uint(BigInt(s.atMs)), array(s.covers.map(([id, t]) => array([text(id), t === null ? nil : uint(BigInt(t))]))),
    bytes(s.signature),
  ]))))))
}
