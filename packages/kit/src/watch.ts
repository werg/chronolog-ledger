import { Claim, codec, concatBytes, transactionHash, Transaction, utf8, type Certified, type LedgerImport, type Of } from '@chronolog-ledger/core'
import type { Speaking } from './account.js'
import { accountOf } from './accounts.js'
import { STANDS_KEY } from './bridge.js'
import type { Asking, IntentPlan, Party, Shown, Thing } from './intent.js'

/**
 * What another ledger did, checked here step by step (`crates/contracts/watch`, Spec 07), so that a vault needn't take its committee's word: it goes by the state
 * that stands here (`Word` of kind `thing`). Whoever posts a state says which steps lead there. Others ask, and this ledger itself runs what is shown for an
 * answer. A question that nobody answers in time strikes the post, and one with no open question once its time is up stands.
 *
 * A vault that goes by it has to give people enough time (`leastWait`).
 */
const { amount, choice, domainId, flag, id, nullable, record, u64 } = codec
export const WatchTerms = record({
  /** The ledger, the hash of its `LedgerRules`, and the account there that says who signs next. */
  log: id, domain: domainId, rules: id, keeper: nullable(id),
  /** What is put up, and half of it: for a post `bond`, for a question `fee`. The other half is destroyed when it is lost, so whoever plays both sides pays. */
  asset: id, bond: amount, fee: amount,
  /** How long a post may be asked about, and how long there is to answer. */
  askMs: u64, answerMs: u64,
  /** How soon a transaction that was asked for here has to be dealt with, and how old a state may be when it is posted. */
  includeMs: u64,
  /** Who has to agree to every question, such as the members of a private ledger; null: anybody may ask. */
  gate: nullable(id),
})
export type WatchTerms = Of<typeof WatchTerms>
export const Tip = record({ post: id, root: id, clockMs: u64, throughMs: u64 })
export type Tip = Of<typeof Tip>
export const WatchBook = record({ tip: Tip, terms: WatchTerms, trust: id })
export type WatchBook = Of<typeof WatchBook>
export const Posted = record({ tx: id, by: id, atMs: u64, base: id, open: u64, claim: Claim, shown: flag, trust: id, madeMs: u64 })
export type Posted = Of<typeof Posted>
/** All steps, one of them, or what became of a transaction that was asked for here. */
export const Asks = choice({ data: {}, step: { index: u64 }, omitted: { input: id } })
export type Asks = Of<typeof Asks>
export const Asked = record({ by: id, asks: Asks, atMs: u64, name: id, post: id })
export type Asked = Of<typeof Asked>
const at = { name: id, question: id }
const WatchWish = choice({
  begin: { terms: WatchTerms, trust: id, start: Tip }, post: { name: id, after: nullable(id), claim: Claim, poster: id }, ask: { name: id, asker: id, wants: Asks, question: id },
  answer: at, strike: at, over: at, stand: { name: id }, withdraw: { name: id }, request: { input: id }, follow: {},
})
export const WATCH_KEY = utf8('watch')
const under = (kind: string) => (name: Uint8Array) => concatBytes(utf8(kind + '/'), name)
export const postKey = under('post'), askKey = under('ask'), wantKey = under('want')
export const WATCH_ERRORS: Readonly<Record<number, string>> = { 1: 'watch:not_named', 2: 'watch:malformed', 3: 'watch:not_known', 4: 'watch:not_there', 7: 'watch:not_yours', 8: 'watch:other_row', 9: 'watch:bad_post', 10: 'watch:too_late', 11: 'watch:too_early', 12: 'watch:not_found' }

/** How long a vault that goes by this has to wait at least, so that a state from after closing began can stand in time, even if all its steps are asked for first. */
export const leastWait = (t: WatchTerms): bigint => t.includeMs + 2n * (t.askMs + t.answerMs)

/** `start`: a state of the other ledger that everybody can work out, such as its first. */
export const newWatch = (program: Uint8Array, terms: WatchTerms, trust: Uint8Array, start: Omit<Tip, 'post'>): Asking =>
  ({ thing: null, program, input: WatchWish.encode({ kind: 'begin', terms, trust, start: { ...start, post: new Uint8Array(32) } }), reads: [WATCH_KEY, STANDS_KEY] })
const ask = (on: Thing, wish: Of<typeof WatchWish>, reads: readonly Uint8Array[], more: Partial<Asking> = {}): Asking => ({ ...on, input: WatchWish.encode(wish), reads: [WATCH_KEY, ...reads], ...more })
const putUp = (on: Thing, w: WatchBook, by: Party, amount: bigint) => amount ? [{ from: { owner: accountOf(by), resourceId: w.terms.asset }, amount, to: on.thing, by }] : []
/** Where it pays out what was put up: to these, and what is lost to nobody. */
const settling = (on: Thing, w: WatchBook, who: readonly Uint8Array[]): Partial<Asking> => w.terms.bond + w.terms.fee === 0n ? {}
  : { rows: [{ owner: on.thing, resourceId: w.terms.asset }, { supply: w.terms.asset }], pays: who.map(to => ({ of: w.terms.asset, to })) }

/** Post a state that its committee signed. `claim` comes from the ledger's history (`History.claim`); `after`: the name of a post it goes on from that hasn't stood yet. */
export function post(on: Thing, w: WatchBook, p: { readonly name: Uint8Array; readonly claim: Claim; readonly signed: Certified; readonly by: Party; readonly after?: Uint8Array }): IntentPlan {
  const { claim, signed, after = null } = p, { log, domain, bond } = w.terms
  return { asks: [ask(on, { kind: 'post', name: p.name, after, claim, poster: accountOf(p.by) }, [postKey(p.name), ...after ? [postKey(after)] : []])], takes: putUp(on, w, p.by, 2n * bond), signers: p.by instanceof Uint8Array ? [p.by] : [],
    findings: [{ finding: { kind: 'signed', logId: log, domainId: domain, committee: w.trust, root: claim.to, throughMs: claim.throughMs }, evidence: { kind: 'signed', certified: signed } }] }
}
/** Ask about a post. `gate`: who speaks for that, where there is one. */
export function askAbout(on: Thing, w: WatchBook, q: { readonly name: Uint8Array; readonly question: Uint8Array; readonly wants: Asks; readonly by: Party; readonly gate?: Speaking }): IntentPlan {
  const reads = [postKey(q.name), askKey(q.question), ...q.wants.kind === 'omitted' ? [wantKey(q.wants.input)] : []]
  return { asks: [ask(on, { kind: 'ask', name: q.name, asker: accountOf(q.by), wants: q.wants, question: q.question }, reads, { signers: q.gate?.signers ?? [], after: q.gate?.accounts ?? [] })],
    takes: putUp(on, w, q.by, 2n * w.terms.fee), signers: q.by instanceof Uint8Array ? [q.by] : [] }
}
interface Of2 { readonly name: Uint8Array; readonly post: Posted; readonly question: Uint8Array; readonly asked: Asked }
/** Answer with what the history shows (`showStep`, `showData`, `showRefused`); nothing where all steps were shown before. Anybody may; the fee is the poster's. */
export const answerQuestion = (on: Thing, w: WatchBook, q: Of2, shown: Shown | null): IntentPlan =>
  ({ asks: [ask(on, { kind: 'answer', name: q.name, question: q.question }, [postKey(q.name), askKey(q.question)], settling(on, w, [q.post.by, q.asked.by]))], findings: shown ? [shown] : [] })
/** Strike a post by a question that nobody answered in time. Anybody may; half of what was put up for it goes to whoever asked. */
export const strike = (on: Thing, w: WatchBook, q: Of2): IntentPlan =>
  ({ asks: [ask(on, { kind: 'strike', name: q.name, question: q.question }, [postKey(q.name), askKey(q.question)], settling(on, w, [q.asked.by]))] })
/** Give back what was put up for a question whose post fell by another. */
export const closeQuestion = (on: Thing, w: WatchBook, question: Uint8Array, asked: Asked): IntentPlan =>
  ({ asks: [ask(on, { kind: 'over', name: asked.name, question }, [postKey(asked.name), askKey(question)], settling(on, w, [asked.by]))] })
/** Let a post stand whose time is up. Anybody may. */
export const stand = (on: Thing, w: WatchBook, name: Uint8Array, p: Posted): IntentPlan => ({ asks: [ask(on, { kind: 'stand', name }, [postKey(name), STANDS_KEY], settling(on, w, [p.by]))] })
/** Take back a post about which nothing is open, on the word of whoever made it. */
export const withdraw = (on: Thing, w: WatchBook, name: Uint8Array, p: Posted, by: Speaking): IntentPlan =>
  ({ asks: [ask(on, { kind: 'withdraw', name }, [postKey(name)], { ...settling(on, w, [p.by]), signers: by.signers ?? [], after: by.accounts ?? [] })] })
/**
 * Ask here for a transaction to be carried out over there. A post made `includeMs` later can be asked what became of it (`omitted`), and falls if its state would
 * still take it. That is a promise only for what nobody but its signers can make refusable, such as leaving with their own; it must have no time limits.
 */
export function request(on: Thing, t: Transaction): IntentPlan {
  const transaction = Transaction.encode(t), input = transactionHash(transaction)
  return { asks: [{ ...on, input: WatchWish.encode({ kind: 'request', input }), reads: [wantKey(input)] }], findings: [{ finding: { kind: 'carried', input }, evidence: { kind: 'carried', transaction } }] }
}
/** In the state that stands, the ledger's keeper says who signs next (`committeeRow`). Posts that the old one signed don't stand any more. */
export function followWatch(on: Thing, from: LedgerImport): IntentPlan {
  const to = ask(on, { kind: 'follow' }, [])
  return { asks: [to], imports: [{ from, to }] }
}
