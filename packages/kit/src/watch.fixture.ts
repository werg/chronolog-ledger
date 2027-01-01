import { bookOfDigest, encodeBalance, equalBytes, sha256, stateKey, stepsRoot, utf8, type Claim, type Evidence, type RowKey, type ShownPart } from '@chronolog-ledger/core'
import { balanceKey, bookOfRules, stepLeaf, type HeldStep, type LedgerState } from '@chronolog-ledger/ledger-program/world'
import { answerFor, beginClaims, claimAsset, CLAIMS_KEY, ClaimsBook, deposit, enterClaims, inKey, leaveClaims, newVault, outKey, peerOf, sourceBy, STANDS_KEY, ShownState, VAULT_KEY, VaultBook } from './bridge.js'
import type { IntentPlan, Contract } from './intent.js'
import { program, TEST_LEDGER, TestLedger, testSigner } from './testing.js'
import { answerQuestion, askAbout, Asked, askKey, leastWait, newWatch, post, Posted, postKey, stand, strike, WATCH_KEY, WatchBook, type Asks, type WatchTerms } from './watch.js'

/** Everybody the tests of a checked ledger have, and two ledgers of theirs. `conformance/judge-parity.test.ts` has them too. */
export type Person = ReturnType<typeof testSigner>
export const [alice, bob, carol, poster] = ['alice', 'bob', 'carol', 'poster'].map(testSigner) as [Person, Person, Person, Person], A = alice.principalId, B = bob.principalId, C = carol.principalId, P = poster.principalId
export const [vault, claims, account, watch] = ['vault', 'claims', 'account', 'watch'].map(program) as [ReturnType<typeof program>, ReturnType<typeof program>, ReturnType<typeof program>, ReturnType<typeof program>]
export const everybody = [alice, bob, carol, poster]
export const AWAY = { logId: sha256(utf8('away')), domainId: 'l2' }
export const HOUR = 3_600_000n, DAY = 24n * HOUR, name = (n: number) => new Uint8Array(32).fill(n)
export const BOND = 50n, FEE = 2n

/** A home that checks another ledger's money book, on which bob has let in 300 and left with 100. */
export class World {
  readonly home: TestLedger; readonly away: TestLedger
  readonly usd; readonly claim
  readonly watch: Contract; readonly vault: Contract; readonly claims: Contract
  /** The step from which the next post goes on. */
  from = 0
  constructor(more: Partial<WatchTerms> = {}) {
    const usd = this.usd = new TestLedger(everybody).asset(carol, 'usd')
    this.home = new TestLedger(everybody, { assets: [usd], accounts: [A, B, P].map(owner => ({ owner, resourceId: usd.resourceId, amount: 1_000n })) })
    this.away = new TestLedger(everybody, {}, AWAY)
    this.home.now = this.away.now = 100n * DAY
    const checked = this.away.checkable(this.home, 'home')
    const start = { root: this.away.state.bookRoot, throughMs: this.away.now }
    const terms: WatchTerms = {
      source: 'away',
      book: bookOfDigest(bookOfRules(checked)),
      homeSource: 'home',
      asset: usd.resourceId,
      bond: BOND,
      fee: FEE,
      askMs: 3n * DAY,
      answerMs: DAY,
      includeMs: DAY,
      gate: null,
      ...more,
    }
    const [at] = this.home.apply({ asks: [newWatch(watch.id, terms, start)], signers: [C] })
    this.watch = { at: at!, program: watch.id }
    const [v] = this.home.apply({ asks: [newVault(vault.id, { peer: peerOf(AWAY, { kind: 'account', account: at! }), asset: usd.resourceId, limit: 900n, waitMs: leastWait(terms), founder: C, accounts: account.id })], signers: [C] })
    this.vault = { at: v!, program: vault.id }
    this.claim = claimAsset(AWAY, C, { name: 'usd at home', limit: 900n })
    const [c] = this.away.apply(beginClaims(claims.id, this.claim, { peer: peerOf(TEST_LEDGER, sourceBy('home')), vault: v! }, C))
    this.claims = { at: c!, program: claims.id }
    this.home.apply(answerFor(this.vault, this.v, { asset: this.claim.resourceId, at: c! }, { signers: [C] }))
    this.home.apply(deposit(this.vault, this.v, { name: name(1), from: A, to: B, amount: 300n }))
    this.away.apply(enterClaims(this.claims, this.b, name(1), B, this.home.show([stateKey(v!, inKey(name(1)))], { as: 'home' })))
    this.leaves(1, 100n)
  }
  get w(): WatchBook { return WatchBook.decode(this.home.state.said(this.watch.at, WATCH_KEY)!) }
  get v(): VaultBook { return VaultBook.decode(this.home.state.said(this.vault.at, VAULT_KEY)!) }
  get b(): ClaimsBook { return ClaimsBook.decode(this.away.state.said(this.claims.at, CLAIMS_KEY)!) }
  get stands(): ShownState { return ShownState.decode(this.home.state.said(this.watch.at, STANDS_KEY)!) }
  get history() { return this.away.history! }
  posted(n: number): Posted { return Posted.decode(this.home.state.said(this.watch.at, postKey(name(n)))!) }
  asked(n: number): Asked { return Asked.decode(this.home.state.said(this.watch.at, askKey(name(n)))!) }
  has(who: Uint8Array) { return this.home.balance(who, this.usd) }
  leaves(n: number, amount: bigint) { this.away.apply(leaveClaims(this.claims, this.b, { name: name(n), from: B, to: B, amount })) }
  wait(ms: bigint) { this.home.now += ms; this.away.now += ms }
  /** `fromMs`: up to when the state it goes on from has everything; by default the one that stands. */
  claimed(from = this.from, more: Partial<Claim> = {}): Claim { return { ...this.history.claim(from, this.history.steps.length, this.w.tip.throughMs, this.away.now), ...more } }
  vouched(root: Uint8Array, throughMs: bigint, source: string | null = 'away'): ShownPart {
    return { of: source === null ? { kind: 'none' } : { kind: 'source', name: source }, root, throughMs: source === null ? null : throughMs, rows: [] }
  }
  post(n: number, claim = this.claimed(), more: { after?: number; by?: Uint8Array; shown?: ShownPart | null } = {}): IntentPlan {
    const shown = more.shown === undefined ? this.vouched(claim.to, claim.throughMs) : more.shown
    return post(this.watch, this.w, { name: name(n), claim, by: more.by ?? P, ...(more.after === undefined ? {} : { after: name(more.after) }), ...(shown ? { shown } : {}) })
  }
  ask(n: number, question: number, wants: Asks, by = A): IntentPlan { return askAbout(this.watch, this.w, { name: name(n), question: name(question), wants, by }) }
  private of(n: number, question: number) { return { name: name(n), post: this.posted(n), question: name(question), asked: this.asked(question) } }
  answer(n: number, question: number, evidence: Evidence | null): IntentPlan { return { ...answerQuestion(this.watch, this.w, this.of(n, question), evidence), signers: [C] } }
  strike(n: number, question: number): IntentPlan { return { ...strike(this.watch, this.w, this.of(n, question)), signers: [C] } }
  stand(n: number): IntentPlan { return { ...stand(this.watch, this.w, name(n), this.posted(n)), signers: [C] } }
  step = (n: number, index: bigint): Evidence => this.history.showStep(this.posted(n).claim, Number(index))
  /** Rows over there as of a state of its history, against `bookRoot` (`of: null` since `watch` vouches for the root). */
  shows(rows: readonly RowKey[], at: LedgerState = this.history.states.find(s => equalBytes(s.bookRoot, this.stands.root))!, throughMs = this.stands.throughMs): ShownPart {
    return this.away.show(rows, { as: null, book: true, state: at, throughMs })
  }
  exitKey(n: number) { return stateKey(this.claims.at, outKey(name(n))) }
  enteredKey(n: number) { return stateKey(this.claims.at, inKey(name(n))) }
  code(plan: IntentPlan) { return this.home.outcome(plan) }
  /** What dishonest signers sign: all as it is, but bob has 200 more, and one of the steps is said to lead there. */
  lie(): { claim: Claim; steps: HeldStep[]; state: LedgerState } {
    const state = this.away.state.with([...balanceKey(B, this.claim.resourceId), encodeBalance(400n)])
    const steps = this.history.steps.slice(this.from).map((s, i, all) => i === all.length - 1 ? { ...s, after: state.bookRoot } : s)
    return { state, steps, claim: this.claimed(this.from, { to: state.bookRoot, steps: stepsRoot(steps.map(stepLeaf)) }) }
  }
}
