import { BookInput, Carried, carriedHash, Claim, codec, compareBytes, concatBytes, Evidence, fromPathSteps, stateRowOf, StepInput, toHex, utf8, type Of, type ShownPart, type StateKey } from '@chronolog-ledger/core'
import type { Speaking } from './account.js'
import { accountOf } from './accounts.js'
import { newContract, bookInput, type Asking, type IntentPlan, type Party, type SignedEntry, type Contract } from './intent.js'

/**
 * What another ledger did, checked here step by step (`crates/contracts/watch`, Spec 07), so that a vault needn't take its signers' word: it goes by the state
 * that stands here (`Word` of kind `account`). Whoever posts a state says which steps lead there, with Chronolog's `shown` vouching that the source signed that root.
 * Others ask, and this ledger itself runs what is shown for an answer. A question that nobody answers in time strikes the post, and one with no open question once
 * its time is up stands.
 *
 * A vault that goes by it has to give people enough time (`leastWait`).
 */
const { amount, choice, flag, id, list, nullable, record, str, u32, u64 } = codec
export const WatchTerms = record({
  /** The Chronolog source name on this domain that vouches for the other ledger's signed roots, and the money book there that is checked (`bookOfDigest`). */
  source: str, book: id,
  /** What this ledger is called over there, where it is shown something of here (`Home.source`). */
  homeSource: nullable(str),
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
export const Tip = record({ post: id, root: id, throughMs: u64 })
export type Tip = Of<typeof Tip>
export const WatchBook = record({ tip: Tip, terms: WatchTerms })
export type WatchBook = Of<typeof WatchBook>
export const Posted = record({ tx: id, by: id, atMs: u64, base: id, open: u64, claim: Claim, shown: flag, madeMs: u64 })
export type Posted = Of<typeof Posted>
/** All steps, one of them, or what became of a transaction that was asked for here. */
export const Asks = choice({ data: {}, step: { index: u64 }, omitted: { input: id } })
export type Asks = Of<typeof Asks>
export const Asked = record({ by: id, asks: Asks, atMs: u64, name: id, post: id })
export type Asked = Of<typeof Asked>
const at = { name: id, question: id }
const WatchOpening = record({ terms: WatchTerms, start: Tip })
const WatchWish = choice({
  post: { name: id, after: nullable(id), claim: Claim, poster: id }, ask: { name: id, asker: id, wants: Asks, question: id },
  answer: { ...at, signers: list(id) }, strike: at, over: at, stand: { name: id }, withdraw: { name: id }, request: { input: id, signers: list(id), programs: u32 },
})
export const WATCH_KEY = utf8('watch')
const under = (kind: string) => (name: Uint8Array) => concatBytes(utf8(kind + '/'), name)
export const postKey = under('post'), askKey = under('ask'), wantKey = under('want')
export const WATCH_ERRORS: Readonly<Record<number, string>> = { 1: 'watch:not_named', 2: 'watch:malformed', 3: 'watch:not_known', 4: 'watch:not_there', 7: 'watch:not_yours', 8: 'watch:other_row', 9: 'watch:bad_post', 10: 'watch:too_late', 11: 'watch:too_early', 12: 'watch:not_found', 13: 'watch:can_be_frozen' }

/** How long a vault that goes by this has to wait at least, so that a state from after closing began can stand in time, even if all its steps are asked for first. */
export const leastWait = (t: WatchTerms): bigint => t.includeMs + 2n * (t.askMs + t.answerMs)

/**
 * How long a change of a contract's program must stand announced over there (`BookConfig.noticeMs`, which the watch pins), so that whoever looks after their money is out before it holds,
 * though all who sign there keep it back as long as they can. `patienceMs`: how long people wait while nothing stands before they ask for their exit and begin to close the vault. They
 * need it twice: the signers can hide the announcement behind a state from before it, and gain as much again with a post made just before the request is due (`formal/tla/BookAlone.tla`).
 */
export const leastNotice = (t: WatchTerms, patienceMs: bigint): bigint => 2n * (leastWait(t) + patienceMs)

/** `start`: a state of the other ledger that everybody can work out, such as its first. */
export const newWatch = (program: Uint8Array, terms: WatchTerms, start: Omit<Tip, 'post'>): Asking =>
  newContract(program, WatchOpening.encode({ terms, start: { ...start, post: new Uint8Array(32) } }))
const ask = (on: Contract, wish: Of<typeof WatchWish>, more: Partial<Asking> = {}): Asking => ({ ...on, input: WatchWish.encode(wish), ...more })
const putUp = (on: Contract, w: WatchBook, by: Party, amount: bigint) => amount ? [{ from: { owner: by, resourceId: w.terms.asset }, amount, to: on.at }] : []
/** Where it pays out what was put up: to these, and what is lost to nobody. */
const settling = (on: Contract, w: WatchBook, who: readonly Uint8Array[]): Partial<Asking> => w.terms.bond + w.terms.fee === 0n ? {}
  : { from: [{ owner: on.at, resourceId: w.terms.asset }, { supply: w.terms.asset }], pays: who.map(to => ({ of: w.terms.asset, to })) }

/** Post a state that its source vouched for via Chronolog `shown`. `claim` comes from the ledger's history (`History.claim`); `after`: the name of a post it goes on from that hasn't stood yet. */
export function post(on: Contract, w: WatchBook, p: { readonly name: Uint8Array; readonly claim: Claim; readonly by: Party; readonly after?: Uint8Array; readonly shown?: ShownPart }): IntentPlan {
  const { claim, after = null } = p, { bond } = w.terms
  return {
    asks: [ask(on, { kind: 'post', name: p.name, after, claim, poster: accountOf(p.by) })],
    gives: putUp(on, w, p.by, 2n * bond), signers: p.by instanceof Uint8Array ? [p.by] : [],
    ...(p.shown ? { shown: [p.shown] } : {}),
  }
}
/** Ask about a post. `gate`: who speaks for that, where there is one. */
export function askAbout(on: Contract, w: WatchBook, q: { readonly name: Uint8Array; readonly question: Uint8Array; readonly wants: Asks; readonly by: Party; readonly gate?: Speaking }): IntentPlan {
  return { asks: [ask(on, { kind: 'ask', name: q.name, asker: accountOf(q.by), wants: q.wants, question: q.question }, { signers: q.gate?.signers ?? [], after: q.gate?.accounts ?? [] })],
    gives: putUp(on, w, q.by, 2n * w.terms.fee), signers: q.by instanceof Uint8Array ? [q.by] : [] }
}
interface Of2 { readonly name: Uint8Array; readonly post: Posted; readonly question: Uint8Array; readonly asked: Asked }
/** Answer with what the history shows (`showStep`, `showData`, `showRefused`), or null where all steps were shown before. Anybody may; the fee is the poster's. */
export const answerQuestion = (on: Contract, w: WatchBook, q: Of2, shown: Evidence | null): IntentPlan => {
  const { signers, content, reads } = shown ? judged(shown) : { signers: [], content: [], reads: [] }
  return { asks: [ask(on, { kind: 'answer', name: q.name, signers, question: q.question }, { ...settling(on, w, [q.post.by, q.asked.by]), brings: shown && Evidence.encode(shown), content, reads })] }
}
/** Whose signatures the step rests on, which home looks at itself, the programs that it runs, and the rows of accounts here that it went by. */
function judged(shown: Evidence): { readonly signers: Uint8Array[]; readonly content: readonly Uint8Array[]; readonly reads: readonly StateKey[] } {
  if (shown.kind === 'data') return { signers: [], content: [], reads: [] }
  const step = shown.kind === 'step' ? StepInput.decode(shown.input) : { ...Carried.decode(shown.carried), shown: [] }
  return { signers: signersOf(step.input), content: [shown.bookOf.program, ...step.content],
    // Each row once, though two parts may show it: the book takes an ask that names a row twice for malformed, and the step could then never be answered
    reads: [...new Map(step.shown.flatMap(part => part.of.kind === 'none' ? [] : part.rows.flatMap(row => stateRowOf(fromPathSteps(row.path)) ?? []))
      .map(read => [`${toHex(read.at)}/${toHex(read.key)}`, read])).values()] }
}
/** All whose signatures the money book looks at for this. */
function signersOf(input: Uint8Array): Uint8Array[] {
  const { deal, statements, needs } = BookInput.decode(input), all = [...deal.signers, ...statements.flatMap(s => s.core.signers), ...needs.flatMap(t => t.signers)]
  return [...new Map(all.map(s => [toHex(s), s])).values()].sort(compareBytes)
}
/** Strike a post by a question that nobody answered in time. Anybody may; half of what was put up for it goes to whoever asked. */
export const strike = (on: Contract, w: WatchBook, q: Of2): IntentPlan =>
  ({ asks: [ask(on, { kind: 'strike', name: q.name, question: q.question }, settling(on, w, [q.asked.by]))] })
/** Give back what was put up for a question whose post fell by another. */
export const closeQuestion = (on: Contract, w: WatchBook, question: Uint8Array, asked: Asked): IntentPlan =>
  ({ asks: [ask(on, { kind: 'over', name: asked.name, question }, settling(on, w, [asked.by]))] })
/** Let a post stand whose time is up. Anybody may. */
export const stand = (on: Contract, w: WatchBook, name: Uint8Array, p: Posted): IntentPlan => ({ asks: [ask(on, { kind: 'stand', name }, settling(on, w, [p.by]))] })
/** Take back a post about which nothing is open, on the word of whoever made it. */
export const withdraw = (on: Contract, w: WatchBook, name: Uint8Array, p: Posted, by: Speaking): IntentPlan =>
  ({ asks: [ask(on, { kind: 'withdraw', name }, { ...settling(on, w, [p.by]), signers: by.signers ?? [], after: by.accounts ?? [] })] })
/** What a signed entry of the other ledger is called where somebody asks here that it be carried out over there. */
export const carried = (entry: SignedEntry): Uint8Array => Carried.encode({
  content: [...entry.content], input: bookInput(entry), signatures: entry.signatures.map(s => { if (!s) throw new TypeError('watch: here nobody sees who wrote the entry over there'); return s }),
})
/**
 * Ask here for that. A post made `includeMs` later can be asked what became of it (`omitted`), and falls if its state would still take it. That is a promise only for
 * what nobody but its signers can make refusable, such as leaving with their own. So it must have no time limits, nothing in it that the rules over there decide, and nothing in an
 * asset that somebody can freeze. This log has to have the programs that it asks, or gets them with this entry, and looks for each: that costs
 * 200,000 of fuel a program.
 */
export function request(on: Contract, what: Uint8Array): IntentPlan {
  const { input, content } = Carried.decode(what)
  return { asks: [{ ...on, input: WatchWish.encode({ kind: 'request', input: carriedHash(what), signers: signersOf(input), programs: content.length }), brings: what, content }] }
}
