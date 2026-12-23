import { asRecord, expectTag, equalBytes as same, objectPrincipal, u256ToBytes, type CborVal, type Claim, type LedgerImport, type ObjectRef, type VersionedObject } from '@chronolog-ledger/core'
import { Bool, Bytes32Ty, option, recordTy, U256Ty, U64Ty, UnitTy, variantTy, vec } from '@chronolog-ledger/crl-ref'
import { accountIn, and, givenBy, givesAsItEnds, no, not, or, predicate, principalOf, reject, rules, signedBy, tx, u256, u64, when, yes, type Term } from './dsl.js'
import { accountOf } from './accounts.js'
import { amountOf, id32, int, judgedBy, optional, optionOf, readJudged, UNIT, wire, type Guarding } from './codec.js'
import type { Held, IntentPlan, Shown, Taking } from './intent.js'
import { ClaimTy, found, guardedIn, isFresh, isRequest, near, passed } from './notes.js'

/**
 * What a checked vault (`checked.ts`) goes by, and what may be asked about it, all at home (Spec 07).
 * - A *post* claims that steps of the away ledger lead from one state to a later one, which its
 *   committee signed. It stands when its time is up and nobody struck it.
 * - A *question* asks a post to show one step, all steps, or what became of a request. Whoever can
 *   answers with a finding of this ledger (`Finding`). One not answered in time strikes the post.
 * Questions only read the post they are about, so nobody can win a race against one.
 */

/** `CheckedTerms`: times and prices, which never change. */
export const TermsTy = recordTy({ answerMs: U64Ty, askMs: U64Ty, asset: Bytes32Ty, bond: U256Ty, closeMs: U64Ty, fee: U256Ty, finalMs: U64Ty, gate: option(Bytes32Ty), includeMs: U64Ty })
/** What a vault knows of the away ledger. `trust` is the hash of its committee, `era` how many came before it, `rules` the hash of its `LedgerRules`. */
export const AwayTy = recordTy({ domain: Bytes32Ty, era: U64Ty, log: Bytes32Ty, rules: Bytes32Ty, trust: Bytes32Ty })
/** The last state that stood: by which post (an object id), and the latest time any step had by then. */
export const TipTy = recordTy({ clockMs: U64Ty, post: Bytes32Ty, root: Bytes32Ty, throughMs: U64Ty })
export const DepositTy = recordTy({ amount: U256Ty, from: Bytes32Ty, to: Bytes32Ty, vault: Bytes32Ty })
export const PayeeTy = variantTy({ Account: Bytes32Ty, Ticket: Bytes32Ty })
export const ExitTy = recordTy({ amount: U256Ty, claim: Bytes32Ty, to: PayeeTy, vault: Bytes32Ty })
export const CheckedVaultTy = recordTy({ away: AwayTy, claim: option(Bytes32Ty), closing: option(U64Ty), founder: Bytes32Ty, limit: U256Ty, terms: TermsTy, tip: option(TipTy) })
export const CheckedDatumTy = variantTy({ Deposit: DepositTy, Exit: ExitTy, Vault: CheckedVaultTy })

/** `atMs` is when its time began to run: when it was made, or when all its steps were shown. */
export const PostTy = recordTy({ atMs: U64Ty, away: AwayTy, base: Bytes32Ty, by: Bytes32Ty, claim: ClaimTy, madeMs: U64Ty, shown: Bool, terms: TermsTy, vault: Bytes32Ty })
const AsksTy = variantTy({ Data: UnitTy, Omitted: Bytes32Ty, Step: U64Ty })
/** After `backMs` its post is over, whatever became of it. */
const QuestionTy = recordTy({ asks: AsksTy, atMs: U64Ty, backMs: U64Ty, by: Bytes32Ty, post: Bytes32Ty })
export const PostsDatumTy = variantTy({ Post: PostTy, Question: QuestionTy })

const zero = u256(0n)
const says = (o: Term, kind: 'Post' | 'Question', test: (x: Term) => Term) => and(guardedIn(o, tx.self), o.get('datumBytes').decode(PostsDatumTy).has(d => d.cases({ [kind]: test }, no)))
const named = (list: Term, who: Term, test: (o: Term) => Term) => list.any(o => and(o.get('objectId').eq(who), test(o)))
/** `x` has these fields; those it has beyond them would be a mistake here. */
const isRecord = (x: Term, fields: Readonly<Record<string, Term>>) => {
  if (x.ty.tag !== 'record' || x.ty.fields.length !== Object.keys(fields).length) throw new TypeError('posts: fields')
  return and(...Object.entries(fields).map(([k, v]) => x.get(k).eq(v)))
}
/** Which program guards the vault does not matter: its object id is what everything here names. */
const vaultIn = (r: Term, test: (v: Term) => Term) => r.get('datumBytes').decode(CheckedDatumTy).has(d => d.cases({ Vault: test }, no))
const twice = (amount: Term, test: (n: Term) => Term) => amount.add(amount).has(test)
/** Twice the amount is paid into the account of `o`, which begins here. */
const bonded = (o: Term, t: Term, amount: Term) => and(not(o.get('hasCapability')), or(amount.eq(zero), twice(amount, n => accountIn(o.get('objectId'), t.get('asset'), a => n.le(a.get('paidIn'))))))
/** What input `i` gives to `who`: at least `amount`. */
const leaves = (i: Term, who: Term, t: Term, amount: Term) => or(amount.eq(zero), tx.inputs.at(i).has(o => givenBy(o.get('objectId'), who, t.get('asset')).has(n => amount.le(n))))
/** Half to `who`, and half into the vault, where nobody has a claim on it: whoever plays both sides pays for it. */
const halves = (i: Term, who: Term, p: Term, amount: Term) => and(leaves(i, who, p.get('terms'), amount), leaves(i, principalOf(p.get('vault')), p.get('terms'), amount))
const whole = (i: Term, who: Term, t: Term, amount: Term) => twice(amount, n => leaves(i, who, t, n))

const posted = (o: Term, p: Term) => { const c = p.get('claim'), t = p.get('terms')
  return rules([and(bonded(o, t, t.get('bond')), near(p.get('atMs')), p.get('madeMs').eq(p.get('atMs')), not(p.get('shown')), c.get('throughMs').le(p.get('atMs')),
    // As of not long ago: what is asked about a request is asked of that time
    c.get('throughMs').add(t.get('includeMs')).has(until => p.get('atMs').le(until)),
    or(u64(0n).lt(c.get('count')), and(c.get('from').eq(c.get('to')), c.get('fromMs').eq(c.get('toMs'))))), 1601],
  [named(tx.refs, p.get('vault'), r => vaultIn(r, v => { const a = v.get('away')
    return and(v.get('terms').eq(t), a.eq(p.get('away')), a.get('rules').eq(c.get('rules')),
      found('Signed', x => isRecord(x, { committee: a.get('trust'), domain: a.get('domain'), log: a.get('log'), root: c.get('to'), throughMs: c.get('throughMs') })),
      // From the last state that stood, or from a post that is there to be looked at
      or(v.get('tip').has(s => and(s.get('post').eq(p.get('base')), s.get('root').eq(c.get('from')), s.get('clockMs').eq(c.get('fromMs')))),
        named(tx.refs, p.get('base'), q => says(q, 'Post', b => and(b.get('vault').eq(p.get('vault')), b.get('claim').get('to').eq(c.get('from')), b.get('claim').get('toMs').eq(c.get('fromMs'))))))) })), 1602]) }

const asked = (o: Term, q: Term) => and(near(q.get('atMs')), named(tx.refs, q.get('post'), r => says(r, 'Post', p => { const t = p.get('terms')
  return and(bonded(o, t, t.get('fee')), not(passed(p.get('atMs'), t.get('askMs'))), t.get('gate').match(yes, signedBy),
    t.get('finalMs').add(t.get('finalMs')).has(ms => p.get('atMs').add(ms).has(over => over.le(q.get('backMs')))),
    q.get('asks').cases({ Data: () => not(p.get('shown')), Step: i => i.lt(p.get('claim').get('count')),
      // Due by when the post was made here, not by the time a committee wrote on its state
      Omitted: input => tx.refs.any(x => isRequest(x, m => and(m.get('vault').eq(p.get('vault')), m.get('input').eq(input), m.get('atMs').add(t.get('includeMs')).has(due => due.le(p.get('madeMs')))))) })) })))

const over = (q: Term, p: Term) => passed(q.get('atMs'), p.get('terms').get('answerMs'))
const isData = (q: Term) => q.get('asks').cases({ Data: () => yes }, no)
const settledQuestion = (i: Term, q: Term) => {
  const paid = (p: Term) => and(not(over(q, p)), halves(i, p.get('by'), p, p.get('terms').get('fee')))
  const answered = (p: Term) => { const c = p.get('claim'); return q.get('asks').cases({ Data: () => p.get('shown'), Step: n => found('Step', x => isRecord(x, { claim: c, index: n })),
    Omitted: input => found('Refused', x => isRecord(x, { atMs: c.get('throughMs'), input, root: c.get('to'), rules: c.get('rules') })) }) }
  return rules([or(
    // Answered in time: the post is only read, unless it is all its steps that are shown
    named(tx.refs, q.get('post'), r => says(r, 'Post', p => and(paid(p), answered(p)))),
    named(tx.inputs, q.get('post'), r => says(r, 'Post', p => when(over(q, p),
      // Not answered: the post goes, and does not go on as another
      and(whole(i, q.get('by'), p.get('terms'), p.get('terms').get('fee')), tx.outputs.every(o => o.get('datumBytes').decode(PostsDatumTy).match(yes, d => d.cases({ Post: () => no }, yes)))),
      and(isData(q), paid(p), found('Data', c => c.eq(p.get('claim'))))))),
    and(signedBy(q.get('by')), q.get('backMs').le(tx.now))), 1605]) }

const goesOn = (o: Term, i: Term) => and(guardedIn(o, tx.self), o.get('identity').cases({ Successor: j => j.eq(i) }, no))
const settledPost = (i: Term, own: Term, p: Term) => { const t = p.get('terms')
  const asks = (test: (q: Term) => Term) => tx.inputs.any(x => says(x, 'Question', q => and(q.get('post').eq(own), test(q))))
  const stood = tx.outputs.any(o => and(o.get('identity').cases({ Successor: j => tx.inputs.at(j).has(v => v.get('objectId').eq(p.get('vault'))) }, no), vaultIn(o, w => w.get('tip').has(s => s.get('post').eq(own)))))
  // Before its time a post may be struck or shown, but no vault, whichever it is, goes by it in the same transition
  const idle = tx.outputs.every(o => o.get('datumBytes').decode(CheckedDatumTy).match(yes, d => d.cases({ Vault: w => w.get('tip').match(yes, s => s.get('post').ne(own)) }, yes)))
  const ends = tx.outputs.every(o => o.get('identity').cases({ Successor: j => j.ne(i) }, yes)), stands = and(stood, whole(i, p.get('by'), t, t.get('bond')))
  const keeps = principalOf(own).let(me => tx.takes.every(x => x.get('by').ne(me)))
  const shows = tx.outputs.any(o => and(goesOn(o, i), not(o.get('hasCapability')), keeps, o.get('datumBytes').decode(PostsDatumTy).has(d => d.cases({ Post: n => and(near(n.get('atMs')),
    isRecord(n, { ...Object.fromEntries(['away', 'base', 'by', 'claim', 'madeMs', 'terms', 'vault'].map(k => [k, p.get(k)])), atMs: n.get('atMs'), shown: yes })) }, no))))
  return rules([when(passed(p.get('atMs'), t.get('finalMs')),
    // Its time is up. Whoever made it may take it back only once everyone had time to let it stand
    and(ends, or(stands, and(signedBy(p.get('by')), t.get('finalMs').add(t.get('answerMs')).has(ms => passed(p.get('atMs'), ms))))),
    and(idle, or(and(ends, asks(q => and(over(q, p), halves(i, q.get('by'), p, t.get('bond'))))),
      and(not(p.get('shown')), asks(q => and(isData(q), not(over(q, p)))), shows)))), 1606]) }

/** Guards posts and questions, for every checked vault there is. */
export const { program: posts, ref: POSTS_REF } = predicate(PostsDatumTy, UnitTy, d => tx.target.cases({
  // What it gives is judged where it ends
  Take: i => rules([givesAsItEnds(i), 1600]),
  Input: i => tx.inputs.at(i).match(reject(1600), o => d.cases({ Post: p => settledPost(i, o.get('objectId'), p), Question: q => settledQuestion(i, q) })),
  // What a post goes on as is for the one it was to judge
  OutputInit: i => tx.outputs.at(i).match(reject(1600), o => d.cases({ Post: p => when(isFresh(o), posted(o, p), rules([o.get('identity').cases({ Successor: j => tx.inputs.at(j).has(b => says(b, 'Post', () => yes)) }, no), 1600])),
    Question: q => rules([isFresh(o), 1600], [asked(o, q), 1603]) })),
}, reject(1600)))

/** What a checked vault never changes. Times are in milliseconds. */
export interface CheckedTerms {
  readonly asset: Uint8Array
  /** How long a post may be asked about, and how long there is to answer. */
  readonly askMs: bigint
  readonly answerMs: bigint
  /** When a post stands that nobody struck: at least `askMs` and twice `answerMs`. */
  readonly finalMs: bigint
  /** How old the last state that stood must be before someone can start closing the vault, and how long that then takes: at least twice `finalMs`. */
  readonly closeMs: bigint
  /** How long after a request posts must have dealt with it, and how old a state may be when it is posted. */
  readonly includeMs: bigint
  /** Half of what a post puts up. A struck one leaves this to whoever asked, and as much in the vault. */
  readonly bond: bigint
  /** Half of what a question puts up. An answered one leaves this to who made the post, and as much in the vault. */
  readonly fee: bigint
  /** Who must sign every question, or null when anyone may ask. For a private ledger, a key its members share. */
  readonly gate: Uint8Array | null
}
/** What a checked vault knows of the other ledger. */
export interface CheckedAway {
  readonly logId: Uint8Array
  readonly domainIdHash: Uint8Array
  /** The hash of its committee, and how many handovers led to it. */
  readonly trust: Uint8Array
  readonly era: bigint
  /** The hash of its `LedgerRules`. */
  readonly rules: Uint8Array
}
export interface Post {
  readonly vault: Uint8Array
  readonly claim: Claim
  /** The post it starts from, by object id: the vault's tip, or one that is still to stand. */
  readonly base: Uint8Array
  readonly by: Uint8Array
  readonly away: CheckedAway
  readonly terms: CheckedTerms
  readonly madeMs: bigint
  /** When its time began to run: when it was made, or when all its steps were shown. */
  readonly atMs: bigint
  /** Whether all its steps were shown here. */
  readonly shown: boolean
}
/** What a question asks for: all steps, one of them, or what became of a requested transaction (its `transactionHash`). */
export type Asks = { readonly data: true } | { readonly step: bigint } | { readonly omitted: Uint8Array }
export interface Question { readonly post: Uint8Array; readonly asks: Asks; readonly by: Uint8Array; readonly atMs: bigint; readonly backMs: bigint }

export const wireAway = (a: CheckedAway) => ({ domain: a.domainIdHash, era: a.era, log: a.logId, rules: a.rules, trust: a.trust })
export const wireTerms = (t: CheckedTerms) => ({ ...t, bond: u256ToBytes(t.bond), fee: u256ToBytes(t.fee), gate: optional(t.gate) })
export function readAway(x: CborVal): CheckedAway {
  const f = asRecord(x)
  return { logId: id32(f, 'log'), domainIdHash: id32(f, 'domain'), era: int(f, 'era'), trust: id32(f, 'trust'), rules: id32(f, 'rules') }
}
export function readCheckedTerms(x: CborVal): CheckedTerms {
  const f = asRecord(x)
  return { asset: id32(f, 'asset'), askMs: int(f, 'askMs'), answerMs: int(f, 'answerMs'), finalMs: int(f, 'finalMs'), closeMs: int(f, 'closeMs'), includeMs: int(f, 'includeMs'),
    bond: amountOf(f, 'bond'), fee: amountOf(f, 'fee'), gate: optionOf(f.gate, g => expectTag(g, 'bytes').value) }
}
const postDatum = (p: Post) => wire(['Post', { ...p, away: wireAway(p.away), terms: wireTerms(p.terms) }])
export function readPost(o: Guarding): Post | null {
  const d = readJudged(o, POSTS_REF), f = d?.fields
  if (!f || d.name !== 'Post') return null
  const c = asRecord(f.claim!)
  return { vault: id32(f, 'vault'), base: id32(f, 'base'), by: id32(f, 'by'), away: readAway(f.away!), terms: readCheckedTerms(f.terms!), madeMs: int(f, 'madeMs'), atMs: int(f, 'atMs'), shown: expectTag(f.shown, 'bool').value,
    claim: { rules: id32(c, 'rules'), from: id32(c, 'from'), fromMs: int(c, 'fromMs'), to: id32(c, 'to'), toMs: int(c, 'toMs'), throughMs: int(c, 'throughMs'), count: int(c, 'count'), steps: id32(c, 'steps') } }
}
export function readQuestion(o: Guarding): Question | null {
  const d = readJudged(o, POSTS_REF), f = d?.fields
  if (!f || d.name !== 'Question') return null
  const [kind, of] = expectTag(f.asks, 'array').items, name = expectTag(kind, 'text').value
  return { post: id32(f, 'post'), by: id32(f, 'by'), atMs: int(f, 'atMs'), backMs: int(f, 'backMs'),
    asks: name === 'Data' ? { data: true } : name === 'Step' ? { step: expectTag(of, 'uint').value } : { omitted: expectTag(of, 'bytes').value } }
}
const theirs = <T>(x: T | null): T => {
  if (!x) throw new TypeError('posts: another object')
  return x
}

const guarded = judgedBy(POSTS_REF)
/** A payment that input `of` leaves; none when it is nothing. */
const leave = (of: Pick<ObjectRef, 'objectId'>, to: Uint8Array, resourceId: Uint8Array, amount: bigint): Taking[] => amount === 0n ? [] : [{ from: { owner: accountOf(of), resourceId }, amount, to, redeemer: UNIT }]
/** What somebody puts up for the object that output 0 makes. */
const putUp = (from: Uint8Array, resourceId: Uint8Array, amount: bigint): Taking[] => amount === 0n ? [] : [{ from: { owner: from, resourceId }, amount, to: { output: 0 } }]
const inVault = (p: Post) => objectPrincipal(p.vault)
/** What a post gets back when it ends. */
export const postBond = (object: ObjectRef, p: Post) => leave(object, p.by, p.terms.asset, 2n * p.terms.bond)

/**
 * At home: claim that a state `signed` by the away ledger's committee follows from the last one that
 * stood, or from what another post claims (`after`), as `claim` says. `by` puts up twice `bond`. Output 0
 * is the post. What a claim must say comes from the ledger's history (`History.claim`).
 */
export function post(vault: { object: VersionedObject; terms: CheckedTerms; away: CheckedAway; tip: { readonly post: Uint8Array } | null }, claim: Claim, signed: Pick<LedgerImport, 'attestation' | 'certificate' | 'committee'>, by: Uint8Array, nowMs: bigint,
  after?: VersionedObject): IntentPlan {
  const { terms, away } = vault, base = after?.objectId ?? vault.tip?.post
  if (!base) throw new TypeError('posts: the vault has no state to start from')
  const p: Post = { vault: vault.object.objectId, claim, base, by, away, terms, madeMs: nowMs, atMs: nowMs, shown: false }
  return { signers: [by], refs: [vault.object, ...(after ? [after] : [])], takes: putUp(by, terms.asset, 2n * terms.bond),
    findings: [{ finding: { kind: 'signed', log: away.logId, domain: away.domainIdHash, committee: away.trust, root: claim.to, throughMs: claim.throughMs }, evidence: { kind: 'signed', certified: signed } }],
    outputs: [{ ownership: guarded, datum: postDatum(p), redeemer: UNIT }] }
}
/** Ask a post something, for twice `fee`. `requested` is the request an `omitted` transaction was put in. Output 0 is the question. */
export function ask(object: VersionedObject, asks: Asks, by: Uint8Array, nowMs: bigint, requested?: Held): IntentPlan {
  const p = theirs(readPost(object)), { terms } = p, backMs = p.atMs + 2n * terms.finalMs
  const what = 'data' in asks ? ['Data', { _unit: true }] : 'step' in asks ? ['Step', asks.step] : ['Omitted', asks.omitted]
  return { signers: [by, ...(terms.gate && !same(terms.gate, by) ? [terms.gate] : [])], refs: [object, ...(requested ? [requested] : [])], takes: putUp(by, terms.asset, 2n * terms.fee),
    outputs: [{ ownership: guarded, datum: wire(['Question', { asks: what, atMs: nowMs, backMs, by, post: object.objectId }]), redeemer: UNIT }] }
}
/** Answer a question with what the history shows (`showStep`, `showData`, `showRefused`). Showing all steps gives everyone another round to ask: output 0 is the post as it goes on. Anyone may; the fee is the poster's. */
export function answer(question: VersionedObject, object: VersionedObject, shown: Shown | null, by: Uint8Array, nowMs: bigint): IntentPlan {
  const q = theirs(readQuestion(question)), p = theirs(readPost(object)), showing = 'data' in q.asks && !p.shown
  const paid = [...leave(question, p.by, p.terms.asset, p.terms.fee), ...leave(question, inVault(p), p.terms.asset, p.terms.fee)], findings = shown ? [shown] : []
  return showing
    ? { signers: [by], inputs: [{ object, redeemer: UNIT }, { object: question, redeemer: UNIT }], findings, takes: paid,
      outputs: [{ ownership: guarded, datum: postDatum({ ...p, atMs: nowMs, shown: true }), successorOf: object, redeemer: UNIT }] }
    : { signers: [by], refs: [object], inputs: [{ object: question, redeemer: UNIT }], findings, takes: paid }
}
/** Strike a post by a question nobody answered in time. Anyone may; half of the bond is for who asked. */
export function strike(object: VersionedObject, question: VersionedObject, by: Uint8Array): IntentPlan {
  const q = theirs(readQuestion(question)), p = theirs(readPost(object)), { asset, bond, fee } = p.terms
  return { signers: [by], inputs: [{ object, redeemer: UNIT }, { object: question, redeemer: UNIT }],
    takes: [...leave(object, q.by, asset, bond), ...leave(object, inVault(p), asset, bond), ...leave(question, q.by, asset, 2n * fee)] }
}
/** Take back a post that did not stand, or a question whose post is over. Only who made it can. `of`: the terms of its vault. */
export function takeBack(object: VersionedObject, of: Pick<CheckedTerms, 'asset' | 'fee'>): IntentPlan {
  const p = readPost(object)
  if (p) return { signers: [p.by], inputs: [{ object, redeemer: UNIT }], takes: postBond(object, p) }
  const { by } = theirs(readQuestion(object)), { asset, fee } = of
  return { signers: [by], inputs: [{ object, redeemer: UNIT }], takes: leave(object, by, asset, 2n * fee) }
}
