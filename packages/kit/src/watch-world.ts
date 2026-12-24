import { attestationHash, certificateOf, committeeConfigHash, committeeOf, encodeBalance, equalBytes, rulesHash, sha256, stepsRoot, utf8, type Certified, type Claim, type CommitteeConfig, type ImportedRow } from '@chronolog-ledger/core'
import { balanceKey, stepLeaf, type HeldStep, type LedgerState } from '@chronolog-ledger/ledger-program/world'
import { group, newAccount, rules } from './account.js'
import { answerFor, beginClaims, claimAsset, CLAIMS_KEY, ClaimsBook, deposit, depositRow, enterClaims, exitRow, leaveClaims, newVault, peerOf, signedBy, STANDS_KEY, ShownState, VAULT_KEY, VaultBook } from './bridge.js'
import type { IntentPlan, Shown, Thing } from './intent.js'
import { program, TEST_LEDGER, TestLedger, testSigner } from './testing.js'
import { answerQuestion, askAbout, Asked, askKey, leastWait, newWatch, post, Posted, postKey, stand, strike, WATCH_KEY, WatchBook, type Asks, type WatchTerms } from './watch.js'

/** Everybody the tests of a checked ledger have, and two ledgers of theirs. `conformance/judge-parity.test.ts` has them too. */
export type Person = ReturnType<typeof testSigner>
export const [alice, bob, carol, poster] = ['alice', 'bob', 'carol', 'poster'].map(testSigner) as [Person, Person, Person, Person], A = alice.principalId, B = bob.principalId, C = carol.principalId, P = poster.principalId
const people = (from: number) => [0, 1, 2, 3].map(i => testSigner('member ' + (from + i)))
export const first = people(1), second = people(5), homes = people(9)
export const old = committeeOf(first), next = committeeOf(second), homeCommittee = committeeOf(homes)
export const [vault, claims, account, watch] = ['vault', 'claims', 'account', 'watch'].map(program) as [ReturnType<typeof program>, ReturnType<typeof program>, ReturnType<typeof program>, ReturnType<typeof program>]
export const everybody = [alice, bob, carol, poster, ...first, ...second, ...homes]
export const AWAY = { logId: sha256(utf8('away')), domainId: 'l2' }
export const HOUR = 3_600_000n, DAY = 24n * HOUR, name = (n: number) => new Uint8Array(32).fill(n)
export const BOND = 50n, FEE = 2n

/** A home that checks another ledger, on which bob has let in 300 and left with 100. */
export class World {
  readonly home: TestLedger; readonly away: TestLedger
  readonly usd; readonly claim
  readonly watch: Thing; readonly vault: Thing; readonly claims: Thing; readonly keeper: Uint8Array
  /** The step from which the next post goes on. */
  from = 0
  constructor(more: Partial<WatchTerms> = {}) {
    const usd = this.usd = new TestLedger(everybody).asset(carol, 'usd'), bytes = [vault, claims, account, watch].map(p => p.bytes)
    this.home = new TestLedger(everybody, { programs: bytes, assets: [usd], accounts: [A, B, P].map(owner => ({ owner, resourceId: usd.resourceId, amount: 1_000n })) })
    this.away = new TestLedger(everybody, { programs: [claims.bytes, account.bytes] }, AWAY)
    this.home.now = this.away.now = 100n * DAY
    const checked = this.away.checkable(this.home), start = { root: this.away.state.root, clockMs: this.away.now, throughMs: this.away.now }
    const [keeper] = this.away.apply({ asks: [newAccount(account.id, rules(group(3, ...first.map(m => m.principalId))))], signers: [first[0]!.principalId] })
    this.keeper = keeper!
    const terms: WatchTerms = { log: AWAY.logId, domain: AWAY.domainId, rules: rulesHash(checked), keeper: keeper!, asset: usd.resourceId, bond: BOND, fee: FEE, askMs: 3n * DAY, answerMs: DAY, includeMs: DAY, gate: null, ...more }
    const [at] = this.home.apply({ asks: [newWatch(watch.id, terms, committeeConfigHash(old), start)], signers: [C] })
    this.watch = { thing: at!, program: watch.id }
    const [v] = this.home.apply({ asks: [newVault(vault.id, { peer: peerOf(AWAY, { kind: 'thing', thing: at! }), asset: usd.resourceId, limit: 900n, waitMs: leastWait(terms), founder: C })], signers: [C] })
    this.vault = { thing: v!, program: vault.id }
    this.claim = claimAsset(AWAY, C, { name: 'usd at home', limit: 900n })
    const [c] = this.away.apply(beginClaims(claims.id, this.claim, { peer: peerOf(TEST_LEDGER, signedBy(homeCommittee)), vault: v! }, C))
    this.claims = { thing: c!, program: claims.id }
    this.home.apply(answerFor(this.vault, this.v, { asset: this.claim.resourceId, thing: c! }, { signers: [C] }))
    this.home.apply(deposit(this.vault, this.v, { name: name(1), from: A, to: B, amount: 300n }))
    this.away.apply(enterClaims(this.claims, this.b, this.home.export(depositRow(v!, name(1), { to: B, back: A, amount: 300n }), homeCommittee, homes)))
    this.leaves(1, 100n)
  }
  get w(): WatchBook { return WatchBook.decode(this.home.state.said(this.watch.thing, WATCH_KEY)!) }
  get v(): VaultBook { return VaultBook.decode(this.home.state.said(this.vault.thing, VAULT_KEY)!) }
  get b(): ClaimsBook { return ClaimsBook.decode(this.away.state.said(this.claims.thing, CLAIMS_KEY)!) }
  get stands(): ShownState { return ShownState.decode(this.home.state.said(this.watch.thing, STANDS_KEY)!) }
  get history() { return this.away.history! }
  posted(n: number): Posted { return Posted.decode(this.home.state.said(this.watch.thing, postKey(name(n)))!) }
  asked(n: number): Asked { return Asked.decode(this.home.state.said(this.watch.thing, askKey(name(n)))!) }
  has(who: Uint8Array) { return this.home.balance(who, this.usd) }
  leaves(n: number, amount: bigint) { this.away.apply(leaveClaims(this.claims, this.b, { name: name(n), from: B, to: B, amount })) }
  wait(ms: bigint) { this.home.now += ms; this.away.now += ms }
  claimed(from = this.from, more: Partial<Claim> = {}): Claim { return { ...this.history.claim(from, this.history.steps.length, this.away.now), ...more } }
  signed(root: Uint8Array, throughMs: bigint, committee: CommitteeConfig = old, signers: readonly Person[] = first): Certified {
    const attestation = { ...AWAY, contractHash: new Uint8Array(32), committeeConfigHash: committeeConfigHash(committee), executedThroughMs: throughMs, domainStateRoot: root }
    return { attestation, committee, certificate: certificateOf(committee, m => signers.find(s => equalBytes(s.principalId, m.principalId))?.sign(attestationHash(attestation))) }
  }
  post(n: number, claim = this.claimed(), more: { after?: number; by?: Uint8Array; signed?: Certified } = {}): IntentPlan {
    return post(this.watch, this.w, { name: name(n), claim, signed: more.signed ?? this.signed(claim.to, claim.throughMs), by: more.by ?? P, ...more.after === undefined ? {} : { after: name(more.after) } })
  }
  ask(n: number, question: number, wants: Asks, by = A): IntentPlan { return askAbout(this.watch, this.w, { name: name(n), question: name(question), wants, by }) }
  private of(n: number, question: number) { return { name: name(n), post: this.posted(n), question: name(question), asked: this.asked(question) } }
  answer(n: number, question: number, shown: Shown | null): IntentPlan { return { ...answerQuestion(this.watch, this.w, this.of(n, question), shown), signers: [C] } }
  strike(n: number, question: number): IntentPlan { return { ...strike(this.watch, this.w, this.of(n, question)), signers: [C] } }
  stand(n: number): IntentPlan { return { ...stand(this.watch, this.w, name(n), this.posted(n)), signers: [C] } }
  step = (n: number, index: bigint) => this.history.showStep(this.posted(n).claim, Number(index))
  /** A row over there as of a state of its history, or of any. */
  shows(row: ImportedRow, at: LedgerState = this.history.states.find(s => equalBytes(s.root, this.stands.root))!, throughMs = this.stands.throughMs) {
    const now = this.away.state
    this.away.state = at
    try { return this.away.export(row, old, first, { executedThroughMs: throughMs }) } finally { this.away.state = now }
  }
  exit(n: number, amount: bigint) { return exitRow(this.claims.thing, name(n), { to: B, amount }) }
  code(plan: IntentPlan) { return this.home.outcome(plan) }
  /** What a dishonest committee signs: all as it is, but bob has 200 more, and one of the steps is said to lead there. */
  lie(): { claim: Claim; steps: HeldStep[]; state: LedgerState } {
    const state = this.away.state.with([...balanceKey(B, this.claim.resourceId), encodeBalance(400n)]), steps = this.history.steps.slice(this.from).map((s, i, all) => i === all.length - 1 ? { ...s, after: state.root } : s)
    return { state, steps, claim: this.claimed(this.from, { to: state.root, steps: stepsRoot(steps.map(stepLeaf)) }) }
  }
}
