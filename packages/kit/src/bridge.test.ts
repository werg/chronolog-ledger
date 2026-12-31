import { describe, expect, it } from 'vitest'
import { balanceKey, sha256, stateKey, utf8, type RowKey } from '@chronolog-ledger/core'
import { acting, group, newAccount, noteKey, rules } from './account.js'
import { pay } from './accounts.js'
import {
  answerFor, arrived, beginClaims, bridgeSource, claimAsset, CLAIMS_KEY, ClaimsBook, closeVault, deposit, enterClaims, exitPaid, inKey, isBridge, leaveClaims,
  newVault, outKey, payExit, peerOf, randomBridgeName, returnDeposit, showState, sourceBy, STANDS_KEY, ShownState, takeClaim, VAULT_KEY, VaultBook, type Deposit, type Word,
} from './bridge.js'
import type { Contract } from './intent.js'
import { program, TEST_LEDGER, TestLedger, testSigner } from './testing.js'
import { asAPrice } from './payouts.fixture.js'

type Person = ReturnType<typeof testSigner>
const [alice, bob, carol] = ['alice', 'bob', 'carol'].map(testSigner) as [Person, Person, Person], A = alice.principalId, B = bob.principalId, C = carol.principalId
const programs = ['vault', 'claims', 'account'].map(program), [vaultProgram, claimsProgram, accountProgram] = programs as [ReturnType<typeof program>, ReturnType<typeof program>, ReturnType<typeof program>]
const everybody = [alice, bob, carol], AWAY = { logId: sha256(utf8('away')), domainId: 'l2' }, DAY = 86_400_000n
const name = (n: number) => new Uint8Array(32).fill(n)

class World {
  readonly home: TestLedger; readonly away: TestLedger
  readonly usd; readonly claim
  readonly vault: Contract; readonly claims: Contract
  constructor(limit = 1_000n, by?: Word) {
    const plain = new TestLedger(everybody), usd = this.usd = plain.asset(carol, 'usd')
    this.home = new TestLedger(everybody, { assets: [usd], accounts: [{ owner: A, resourceId: usd.resourceId, amount: 5_000n }, { owner: B, resourceId: usd.resourceId, amount: 100n }] })
    this.away = new TestLedger(everybody, {}, AWAY)
    const [vault] = this.home.apply({ asks: [newVault(vaultProgram.id, { peer: peerOf(AWAY, by ?? sourceBy('away')), asset: usd.resourceId, limit, waitMs: 7n * DAY, founder: C, accounts: program('account').id })], signers: [C] })
    this.vault = { at: vault!, program: vaultProgram.id }
    this.claim = claimAsset(AWAY, C, { name: 'usd at home', limit })
    const [claims] = this.away.apply(beginClaims(claimsProgram.id, this.claim, { peer: peerOf(TEST_LEDGER, sourceBy('home')), vault: vault! }, C))
    this.claims = { at: claims!, program: claimsProgram.id }
  }
  open(): this { this.home.apply(answerFor(this.vault, this.v, { asset: this.claim.resourceId, at: this.claims.at }, { signers: [C] })); return this }
  get v(): VaultBook { return VaultBook.decode(this.home.state.said(this.vault.at, VAULT_KEY)!) }
  get b(): ClaimsBook { return ClaimsBook.decode(this.away.state.said(this.claims.at, CLAIMS_KEY)!) }
  of = (n: number, amount: bigint, to = B, back = A): Deposit => ({ to, back, amount })
  pays(n: number, amount: bigint, to = B) { this.home.apply(deposit(this.vault, this.v, { name: name(n), from: A, to, amount })) }
  atHome(rows: readonly RowKey[], as: string | null = 'home') { return this.home.show(rows, { as }) }
  overThere(rows: readonly RowKey[], as: string | null = 'away', ledger = this.away, throughMs?: bigint) { return ledger.show(rows, { as, ...(throughMs === undefined ? {} : { throughMs }) }) }
  enters(n: number, amount: bigint, to = B) {
    this.away.apply(enterClaims(this.claims, this.b, name(n), to, this.atHome([stateKey(this.vault.at, inKey(name(n)))])))
  }
  leaves(n: number, amount: bigint, from = B, to = B) { this.away.apply(leaveClaims(this.claims, this.b, { name: name(n), from, to, amount })) }
  exitKey(n: number) { return stateKey(this.claims.at, outKey(name(n))) }
  enteredKey(n: number) { return stateKey(this.claims.at, inKey(name(n))) }
  has(who: Uint8Array) { return this.home.balance(who, this.usd) }
  holds(who: Uint8Array) { return this.away.balance(who, this.claim) }
  /** Everything there is over there, from now on, as somebody kept it. */
  copy(): TestLedger { const l = new TestLedger(everybody, {}, AWAY); l.state = this.away.state; l.now = this.away.now; return l }
}
const both = (w: World, now: bigint) => { w.home.now = now; w.away.now = now }

describe('a bridge', () => {
  it('defaults bridgeSource stronger to stop and generates 32-byte random names', () => {
    expect(bridgeSource(AWAY)).toMatchObject({ domain: 'l2', stronger: 'stop', at: [['tree']] })
    expect(bridgeSource(AWAY, { stronger: 'follow' }).stronger).toBe('follow')
    const n1 = randomBridgeName(), n2 = randomBridgeName()
    expect([n1.length, n2.length]).toEqual([32, 32])
    expect(Buffer.from(n1).equals(Buffer.from(n2))).toBe(false)
  })
  it('lets in what was deposited, and pays what was given back', () => {
    const w = new World()
    expect(w.home.outcome(deposit(w.vault, w.v, { name: name(1), from: A, to: B, amount: 1n }))).toBe('no:4')
    w.open()
    expect(isBridge({ ...TEST_LEDGER, vault: w.vault.at, book: w.v }, { ...AWAY, claims: w.claims.at, book: w.b })).toBe(true)
    w.pays(1, 600n)
    // Nor is what arrives for a claim that somebody else carried over
    expect(asAPrice(w.away, enterClaims(w.claims, w.b, name(1), B, w.atHome([stateKey(w.vault.at, inKey(name(1)))])), bob, w.claim.resourceId)).toEqual(['accepted', 'deal:underpaid'])
    w.enters(1, 600n)
    expect([w.holds(B), w.has(w.vault.at)]).toEqual([600n, 600n])
    w.leaves(1, 250n, B, C)
    // Anybody can carry the exit over, so what it pays is no price of anything
    expect(asAPrice(w.home, payExit(w.vault, w.v, name(1), C, w.overThere([w.exitKey(1)])), carol, w.usd.resourceId)).toEqual(['accepted', 'deal:underpaid'])
    w.home.apply(payExit(w.vault, w.v, name(1), C, w.overThere([w.exitKey(1)])))
    expect([w.holds(B), w.has(w.vault.at), w.has(C), w.holds(w.claims.at)]).toEqual([350n, 350n, 250n, 650n])
  })
  it('goes by each row once, whichever state shows it, and by no other row', () => {
    const w = new World().open()
    w.pays(1, 100n)
    const row = w.atHome([stateKey(w.vault.at, inKey(name(1)))])
    w.enters(1, 100n)
    both(w, 2_000n)
    expect(w.away.outcome(enterClaims(w.claims, w.b, name(1), B, row))).toBe('no:2')
    expect(w.away.outcome(enterClaims(w.claims, w.b, name(1), B, w.atHome([stateKey(w.vault.at, inKey(name(1)))])))).toBe('no:2')
    w.leaves(1, 40n)
    w.home.apply(payExit(w.vault, w.v, name(1), B, w.overThere([w.exitKey(1)])))
    expect(w.home.outcome(payExit(w.vault, w.v, name(1), B, w.overThere([w.exitKey(1)])))).toBe('no:2')
    // Neither end takes a row of its own kind of another vault, nor one that says something else
    const [other] = w.home.apply({ asks: [newVault(vaultProgram.id, { ...w.v, founder: A })], signers: [A] }), second = { at: other!, program: vaultProgram.id }
    w.home.apply(answerFor(second, VaultBook.decode(w.home.state.said(other!, VAULT_KEY)!), w.v.claims!, { signers: [A] }))
    w.home.apply(deposit(second, w.v, { name: name(2), from: A, to: B, amount: 7n }))
    expect(w.away.outcome(enterClaims(w.claims, w.b, name(2), B, w.atHome([stateKey(other!, inKey(name(2)))])))).toBe('no:8')
    const [note] = w.away.apply({ asks: [newAccount(accountProgram.id, rules(group(1, B)), { notes: { x: new Uint8Array([1]) } })], signers: [B] })
    const wrong = w.overThere([stateKey(note!, noteKey('x'))])
    expect(w.home.outcome(payExit(w.vault, w.v, name(2), B, wrong))).toBe('no:8')
    expect(w.home.outcome(payExit(w.vault, w.v, name(2), B))).toBe('no:1')
  })
  it('shrinks a row to a mark once the other side is shown to have taken it, refuses name reuse, and never pays it twice', () => {
    const w = new World().open(), key = stateKey(w.vault.at, outKey(name(1)))
    w.pays(1, 100n)
    expect(w.home.outcome(arrived(w.vault, w.v, name(1), w.overThere([w.enteredKey(1)])))).toBe('no:8')
    const row = w.atHome([stateKey(w.vault.at, inKey(name(1)))])
    w.enters(1, 100n)
    expect(w.home.outcome(arrived(w.vault, w.v, name(1), w.overThere([w.enteredKey(1)], null)))).toBe('no:3')
    w.home.apply(arrived(w.vault, w.v, name(1), w.overThere([w.enteredKey(1)])))
    expect([w.home.state.said(w.vault.at, inKey(name(1))), w.v.latest!.throughMs]).toEqual([new Uint8Array([1]), w.away.now])
    // The name is used up on both sides, so neither a replay over there nor a fresh deposit under the same name at home is accepted
    expect(w.away.outcome(enterClaims(w.claims, w.b, name(1), B, row))).toBe('no:2')
    expect(w.home.outcome(deposit(w.vault, w.v, { name: name(1), from: A, to: B, amount: 5n }))).toBe('no:2')
    both(w, 2_000n)
    w.leaves(1, 40n)
    const exit = w.overThere([w.exitKey(1)]), last = w.copy()
    expect(w.away.outcome(exitPaid(w.claims, w.b, name(1), w.atHome([key])))).toBe('no:8')
    w.home.apply(payExit(w.vault, w.v, name(1), B, exit))
    w.away.apply(exitPaid(w.claims, w.b, name(1), w.atHome([key])))
    expect(w.away.state.said(w.claims.at, outKey(name(1)))).toEqual(new Uint8Array([1]))
    expect([w.home.outcome(payExit(w.vault, w.v, name(1), B, exit)), w.away.outcome(exitPaid(w.claims, w.b, name(1), w.atHome([key])))]).toEqual(['no:2', 'no:2'])
    expect(w.away.outcome(leaveClaims(w.claims, w.b, { name: name(1), from: B, to: B, amount: 5n }))).toBe('no:2')
    // And a vault that closes later still has enough for everybody
    w.home.now += DAY
    w.home.apply(closeVault(w.vault, w.v))
    w.home.now += 7n * DAY
    w.home.apply(takeClaim(w.vault, w.v, B, B, { signers: [B] }, w.overThere([balanceKey(B, w.claim.resourceId)], null, last)))
    expect(w.has(w.vault.at)).toBe(0n)
  })
  it('believes only the source it names, and no state from the future', () => {
    const w = new World().open()
    w.pays(1, 100n)
    w.enters(1, 100n)
    w.leaves(1, 40n)
    expect(w.home.outcome(payExit(w.vault, w.v, name(1), B, w.overThere([w.exitKey(1)], 'other')))).toBe('no:3')
    expect(w.home.outcome(payExit(w.vault, w.v, name(1), B, w.overThere([w.exitKey(1)], null)))).toBe('no:3')
    expect(w.home.outcome(payExit(w.vault, w.v, name(1), B, w.overThere([w.exitKey(1)], 'away', w.away, w.home.now + 1n)))).toBe('no:4')
    expect(w.home.outcome(payExit(w.vault, w.v, name(1), B, w.overThere([w.exitKey(1)])))).toBe('accepted')
  })
  it('never has more about than the vault holds, and holds no more than its limit', () => {
    const w = new World().open()
    w.pays(1, 1_000n)
    expect(w.home.outcome(deposit(w.vault, w.v, { name: name(2), from: A, to: B, amount: 1n }))).toBe('no:6')
    expect(w.home.outcome(deposit(w.vault, w.v, { name: name(1), from: A, to: B, amount: 0n }))).not.toBe('accepted')
    w.enters(1, 1_000n)
    w.leaves(1, 1_000n)
    w.home.apply(payExit(w.vault, w.v, name(1), B, w.overThere([w.exitKey(1)])))
    // A name is used once
    expect(w.home.outcome(deposit(w.vault, w.v, { name: name(1), from: A, to: B, amount: 5n }))).toBe('no:2')
    w.pays(2, 1_000n, C)
    w.enters(2, 1_000n, C)
    expect(w.away.outcome(leaveClaims(w.claims, w.b, { name: name(1), from: C, to: C, amount: 5n }))).toBe('no:2')
    // Whoever defined the claim can't make any, nor begin with more than it says
    expect(w.away.outcome({ gives: [{ from: { supply: w.claim.resourceId, by: C }, amount: 1n, to: C }] })).toBe('supply:fixed')
    const more = claimAsset(AWAY, C, { name: 'more', limit: 100n }), plan = beginClaims(claimsProgram.id, more, { peer: w.b.peer, vault: w.vault.at }, C)
    expect(w.away.outcome({ ...plan, gives: [...plan.gives!, { from: { supply: more.resourceId, by: C }, amount: 1n, to: C }] })).toBe('supply:too_large')
    expect(w.away.outcome({ ...plan, gives: [{ ...plan.gives![0]!, amount: 99n }, { from: { supply: more.resourceId, by: C }, amount: 1n, to: C }] })).toBe('deal:underpaid')
    const open = w.away.asset(carol, 'open'), begun = beginClaims(claimsProgram.id, { ...open, definition: { ...open.definition, maxSupply: 5n } }, { peer: w.b.peer, vault: w.vault.at }, C)
    expect(w.away.outcome(begun)).not.toBe('accepted')
  })
  it('has its claims named once, by its founder', () => {
    const w = new World(), c = { asset: w.claim.resourceId, at: w.claims.at }
    expect(w.home.outcome(answerFor(w.vault, w.v, c, { signers: [A] }))).toBe('no:7')
    w.open()
    expect(w.home.outcome(answerFor(w.vault, w.v, c, { signers: [C] }))).toBe('no:2')
  })
  it('is left by an account whose members agree', () => {
    const w = new World().open(), [joint] = w.away.apply({ asks: [newAccount(accountProgram.id, rules(group(2, B, C)))], signers: [B] }), second = { at: joint!, program: accountProgram.id }
    w.pays(1, 100n, joint!)
    w.enters(1, 100n, joint!)
    expect(w.away.outcome(leaveClaims(w.claims, w.b, { name: name(1), from: acting(second, { signers: [B] }), to: A, amount: 30n }))).toBe('no:3')
    w.away.apply(leaveClaims(w.claims, w.b, { name: name(1), from: acting(second, { signers: [B, C] }), to: A, amount: 30n }))
    const before = w.has(A)
    w.home.apply(payExit(w.vault, w.v, name(1), A, w.overThere([w.exitKey(1)])))
    expect(w.has(A) - before).toBe(30n)
  })
})

describe('the way out', () => {
  /** 600 let in for bob, of which 100 on the way back, and 50 that never arrived. */
  const silent = () => {
    const w = new World().open()
    w.pays(1, 600n)
    w.enters(1, 600n)
    w.leaves(1, 100n)
    w.pays(2, 50n, C)
    both(w, DAY)
    return w
  }
  it('pays everybody from the last state (even with of: null), and nobody twice', () => {
    const w = silent(), last = w.overThere([balanceKey(B, w.claim.resourceId)], null), d = w.of(2, 50n, C), missing = w.overThere([w.enteredKey(2)], null)
    w.home.apply(closeVault(w.vault, w.v))
    w.home.apply(showState(w.vault, w.v, w.overThere([])))
    expect(w.v.closing).toBe(null) // it is as late as the closing
    w.home.now += 1n
    w.home.apply(closeVault(w.vault, w.v))
    expect(w.home.outcome(closeVault(w.vault, w.v))).toBe('no:4')
    w.home.now += 7n * DAY - 1n
    expect(w.home.outcome(takeClaim(w.vault, w.v, B, B, { signers: [B] }, last))).toBe('no:5')
    expect(w.home.outcome(returnDeposit(w.vault, w.v, name(2), d, missing))).toBe('no:5')
    w.home.now += 1n
    expect(w.home.outcome(deposit(w.vault, w.v, { name: name(3), from: A, to: B, amount: 1n }))).toBe('no:4')
    expect(w.home.outcome(takeClaim(w.vault, w.v, B, C, { signers: [C] }, last))).toBe('no:7')
    const before = w.has(A)
    w.home.apply(takeClaim(w.vault, w.v, B, C, { signers: [B] }, last))
    w.home.apply(payExit(w.vault, w.v, name(1), B, w.overThere([w.exitKey(1)], null)))
    w.home.apply(returnDeposit(w.vault, w.v, name(2), d, missing))
    expect([w.has(C), w.has(B), w.has(A) - before, w.has(w.vault.at)]).toEqual([500n, 200n, 50n, 0n])
    w.home.apply(pay({ from: A, to: w.vault.at, resourceId: w.usd.resourceId, amount: 900n }))
    expect(w.home.outcome(takeClaim(w.vault, w.v, B, C, { signers: [B] }, last))).toBe('no:2')
    expect(w.home.outcome(payExit(w.vault, w.v, name(1), B, w.overThere([w.exitKey(1)], null)))).toBe('no:2')
    expect(w.home.outcome(returnDeposit(w.vault, w.v, name(2), d, missing))).toBe('no:2')
    // A deposit that arrived doesn't go back
    expect(w.home.outcome(returnDeposit(w.vault, w.v, name(1), w.of(1, 600n), w.overThere([w.enteredKey(1)], null)))).toBe('no:8')
  })
  it('takes a signature: the word of an account that is begun here is not enough, since who it is over there is not looked at', () => {
    const w = new World().open(), joint = newAccount(accountProgram.id, rules(group(2, B, C)))
    w.away.apply({ asks: [joint], signers: [B] })
    w.pays(1, 100n, joint.at)
    w.enters(1, 100n, joint.at)
    both(w, DAY)
    w.home.apply(closeVault(w.vault, w.v))
    w.home.apply(showState(w.vault, w.v, w.overThere([])))
    w.home.now += 1n
    w.home.apply(closeVault(w.vault, w.v))
    w.home.now += 7n * DAY
    // Whoever has its first words can begin it here, and its first members speak for it, whatever they changed over there
    const plan = takeClaim(w.vault, w.v, joint.at, A, { signers: [B, C] }, w.overThere([balanceKey(joint.at, w.claim.resourceId)], null))
    expect(w.home.outcome({ ...plan, asks: [acting(joint, { signers: [B, C] }), ...plan.asks!] })).toBe('no:7')
  })
  it('goes by the latest state anybody shows, and never by one older than any it paid from', () => {
    const w = silent(), was = w.copy()
    w.leaves(2, 500n)
    both(w, 2n * DAY)
    w.home.apply(payExit(w.vault, w.v, name(2), B, w.overThere([w.exitKey(2)])))
    w.home.now += 1n
    w.home.apply(closeVault(w.vault, w.v))
    // In the older one bob still has what he was just paid
    const older = w.overThere([balanceKey(B, w.claim.resourceId)], null, was)
    w.home.apply(showState(w.vault, w.v, w.overThere([], 'away', was)))
    expect(w.v.latest!.throughMs).toBe(2n * DAY)
    w.home.now += 7n * DAY
    expect(w.home.outcome(takeClaim(w.vault, w.v, B, B, { signers: [B] }, older))).toBe('no:3')
    expect(w.home.outcome(showState(w.vault, w.v, w.overThere([])))).toBe('no:4')
    // Exit 2 was already paid while open — cannot be paid again after close with of: null!
    expect(w.home.outcome(payExit(w.vault, w.v, name(2), B, w.overThere([w.exitKey(2)], null)))).toBe('no:2')
    w.home.apply(payExit(w.vault, w.v, name(1), B, w.overThere([w.exitKey(1)], null)))
    expect(w.has(w.vault.at)).toBe(50n)
  })
  it('opens again when the other ledger turns out to be alive', () => {
    const w = silent()
    w.home.apply(closeVault(w.vault, w.v))
    w.home.now += 6n * DAY
    w.away.now = w.home.now
    w.home.apply(payExit(w.vault, w.v, name(1), B, w.overThere([w.exitKey(1)])))
    expect(w.v.closing).toBe(null)
    w.home.now += 7n * DAY
    w.pays(3, 1n)
  })
  it('gives deposits back when it never signed a state', () => {
    const w = new World().open()
    w.pays(1, 60n)
    w.home.apply(closeVault(w.vault, w.v))
    expect(w.home.outcome(returnDeposit(w.vault, w.v, name(1), w.of(1, 60n), null))).toBe('no:5')
    w.home.now += 7n * DAY
    w.home.apply(returnDeposit(w.vault, w.v, name(1), w.of(1, 60n), null))
    expect([w.has(A), w.home.state.said(w.vault.at, inKey(name(1)))]).toEqual([5_000n, null])
    expect(w.home.outcome(returnDeposit(w.vault, w.v, name(1), w.of(1, 60n), null))).toBe('no:2')
  })
})

describe('whose word counts', () => {
  it('can be that of an account on the same ledger, which no signature replaces', () => {
    // An account stands in for one that checks steps
    const w0 = new World(), [watch] = w0.home.apply({ asks: [newAccount(accountProgram.id, rules(group(1, C)))], signers: [C] })
    const w = new World(1_000n, { kind: 'account', account: watch! }).open(), says = (s: ShownState) => { w.home.state = w.home.state.with([...stateKey(watch!, STANDS_KEY), ShownState.encode(s)]) }
    w.pays(1, 100n)
    w.enters(1, 100n)
    w.leaves(1, 40n)
    // What it says is the root of the money book over there, and not of all that the log has
    const ofBook = (n: number) => w.away.show([w.exitKey(n)], { as: null, book: true }), x = ofBook(1)
    expect(w.home.outcome(payExit(w.vault, w.v, name(1), B, x))).toBe('no:3')
    says({ root: x.root, throughMs: w.away.now })
    // Its root says all that is in it, so whoever signed the proof is no matter
    w.home.apply(payExit(w.vault, w.v, name(1), B, x))
    w.leaves(2, 60n)
    expect(w.home.outcome(payExit(w.vault, w.v, name(2), B, ofBook(2)))).toBe('no:3')
  })
})
