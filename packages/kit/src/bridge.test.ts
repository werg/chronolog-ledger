import { describe, expect, it } from 'vitest'
import { committeeOf, sha256, utf8, type ImportedRow } from '@chronolog-ledger/core'
import { acting, decide, group, newAccount, noteKey, rules } from './account.js'
import { pay } from './accounts.js'
import {
  answerFor, beginClaims, claimAsset, CLAIMS_KEY, ClaimsBook, closeVault, committeeRow, deposit, depositRow, enterClaims, exitRow, followClaims, followVault, handOver, inKey, isBridge, leaveClaims,
  missingRow, newVault, payExit, peerOf, returnDeposit, showState, signedBy, STANDS_KEY, ShownState, takeClaim, VAULT_KEY, VaultBook, type Deposit, type Word,
} from './bridge.js'
import type { Thing } from './intent.js'
import { program, TEST_LEDGER, TestLedger, testSigner } from './testing.js'

type Person = ReturnType<typeof testSigner>
const [alice, bob, carol] = ['alice', 'bob', 'carol'].map(testSigner) as [Person, Person, Person], A = alice.principalId, B = bob.principalId, C = carol.principalId
const people = (from: number) => [0, 1, 2, 3].map(i => testSigner('member ' + (from + i)))
const [first, second, homes] = [people(1), people(5), people(9)] as [Person[], Person[], Person[]], old = committeeOf(first), next = committeeOf(second), homeCommittee = committeeOf(homes)
const programs = ['vault', 'claims', 'account'].map(program), [vaultProgram, claimsProgram, accountProgram] = programs as [ReturnType<typeof program>, ReturnType<typeof program>, ReturnType<typeof program>]
const everybody = [alice, bob, carol, ...first, ...second, ...homes], AWAY = { logId: sha256(utf8('away')), domainId: 'l2' }, DAY = 86_400_000n
const name = (n: number) => new Uint8Array(32).fill(n)

class World {
  readonly home: TestLedger; readonly away: TestLedger
  readonly usd; readonly claim
  readonly vault: Thing; readonly claims: Thing; readonly keeper: Thing
  constructor(limit = 1_000n, by?: Word) {
    const plain = new TestLedger(everybody), usd = this.usd = plain.asset(carol, 'usd')
    this.home = new TestLedger(everybody, { programs: programs.map(p => p.bytes), assets: [usd], accounts: [{ owner: A, resourceId: usd.resourceId, amount: 5_000n }, { owner: B, resourceId: usd.resourceId, amount: 100n }] })
    this.away = new TestLedger(everybody, { programs: programs.map(p => p.bytes) }, AWAY)
    const [keeper] = this.away.apply({ asks: [newAccount(accountProgram.id, rules(group(3, ...first.map(m => m.principalId))))], signers: [first[0]!.principalId] })
    this.keeper = { thing: keeper!, program: accountProgram.id }
    const [vault] = this.home.apply({ asks: [newVault(vaultProgram.id, { peer: peerOf(AWAY, by ?? signedBy(old, keeper!)), asset: usd.resourceId, limit, waitMs: 7n * DAY, founder: C })], signers: [C] })
    this.vault = { thing: vault!, program: vaultProgram.id }
    this.claim = claimAsset(AWAY, C, { name: 'usd at home', limit })
    const [claims] = this.away.apply(beginClaims(claimsProgram.id, this.claim, { peer: peerOf(TEST_LEDGER, signedBy(homeCommittee)), vault: vault! }, C))
    this.claims = { thing: claims!, program: claimsProgram.id }
  }
  open(): this { this.home.apply(answerFor(this.vault, this.v, { asset: this.claim.resourceId, thing: this.claims.thing }, { signers: [C] })); return this }
  get v(): VaultBook { return VaultBook.decode(this.home.state.said(this.vault.thing, VAULT_KEY)!) }
  get b(): ClaimsBook { return ClaimsBook.decode(this.away.state.said(this.claims.thing, CLAIMS_KEY)!) }
  of = (n: number, amount: bigint, to = B, back = A): Deposit => ({ to, back, amount })
  pays(n: number, amount: bigint, to = B) { this.home.apply(deposit(this.vault, this.v, { name: name(n), from: A, to, amount })) }
  atHome(row: ImportedRow) { return this.home.export(row, homeCommittee, homes) }
  overThere(row: ImportedRow, by = old, signers = first, at = this.away) { return at.export(row, by, signers) }
  enters(n: number, amount: bigint, to = B) { this.away.apply(enterClaims(this.claims, this.b, this.atHome(depositRow(this.vault.thing, name(n), this.of(n, amount, to))))) }
  leaves(n: number, amount: bigint, from = B, to = B) { this.away.apply(leaveClaims(this.claims, this.b, { name: name(n), from, to, amount })) }
  exit(n: number, amount: bigint, to = B) { return exitRow(this.claims.thing, name(n), { to, amount }) }
  /** What always shows a state: that something is missing in it. */
  readonly nothing = (): ImportedRow => ({ kind: 'unused', actor: this.claims.thing, importId: name(99) })
  has(who: Uint8Array) { return this.home.balance(who, this.usd) }
  holds(who: Uint8Array) { return this.away.balance(who, this.claim) }
  /** Everything there is over there, from now on, as somebody kept it. */
  copy(): TestLedger { const l = new TestLedger(everybody, {}, AWAY); l.state = this.away.state; l.now = this.away.now; return l }
}
const both = (w: World, now: bigint) => { w.home.now = now; w.away.now = now }

describe('a bridge', () => {
  it('lets in what was deposited, and pays what was given back', () => {
    const w = new World()
    expect(w.home.outcome(deposit(w.vault, w.v, { name: name(1), from: A, to: B, amount: 1n }))).toBe('ask:no(4)')
    w.open()
    expect(isBridge({ ...TEST_LEDGER, vault: w.vault.thing, book: w.v }, { ...AWAY, claims: w.claims.thing, book: w.b })).toBe(true)
    w.pays(1, 600n)
    w.enters(1, 600n)
    expect([w.holds(B), w.has(w.vault.thing)]).toEqual([600n, 600n])
    w.leaves(1, 250n, B, C)
    w.home.apply(payExit(w.vault, w.v, w.overThere(w.exit(1, 250n, C))))
    expect([w.holds(B), w.has(w.vault.thing), w.has(C), w.holds(w.claims.thing)]).toEqual([350n, 350n, 250n, 650n])
  })
  it('goes by each row once, whichever state shows it, and by no other row', () => {
    const w = new World().open()
    w.pays(1, 100n)
    const row = w.atHome(depositRow(w.vault.thing, name(1), w.of(1, 100n)))
    w.enters(1, 100n)
    both(w, 2_000n)
    expect(w.away.outcome(enterClaims(w.claims, w.b, row))).toBe('import:already_used')
    expect(w.away.outcome(enterClaims(w.claims, w.b, w.atHome(depositRow(w.vault.thing, name(1), w.of(1, 100n)))))).toBe('import:already_used')
    w.leaves(1, 40n)
    w.home.apply(payExit(w.vault, w.v, w.overThere(w.exit(1, 40n))))
    expect(w.home.outcome(payExit(w.vault, w.v, w.overThere(w.exit(1, 40n))))).toBe('import:already_used')
    // Neither end takes a row of its own kind of another thing, nor one that says something else
    const [other] = w.home.apply({ asks: [newVault(vaultProgram.id, { ...w.v, founder: A })], signers: [A] }), at = { thing: other!, program: vaultProgram.id }
    w.home.apply(answerFor(at, VaultBook.decode(w.home.state.said(other!, VAULT_KEY)!), w.v.claims!, { signers: [A] }))
    w.home.apply(deposit(at, w.v, { name: name(1), from: A, to: B, amount: 7n }))
    expect(w.away.outcome(enterClaims(w.claims, w.b, w.atHome(depositRow(other!, name(1), w.of(1, 7n)))))).toBe('ask:no(8)')
    const [note] = w.away.apply({ asks: [newAccount(accountProgram.id, rules(group(1, B)), { notes: { x: new Uint8Array([1]) } })], signers: [B] })
    const x = w.overThere({ kind: 'state', thing: note!, rowKey: noteKey('x'), value: new Uint8Array([1]) }), ask = payExit(w.vault, w.v, w.overThere(w.exit(1, 40n))).asks![0]!
    expect(w.home.outcome({ asks: [ask], imports: [{ from: x, to: ask }] })).toBe('ask:no(8)')
    expect(w.home.outcome({ asks: [ask] })).toBe('ask:no(1)')
  })
  it('believes only the committee it names, about that ledger', () => {
    const w = new World().open()
    w.pays(1, 100n)
    w.enters(1, 100n)
    w.leaves(1, 40n)
    expect(w.home.outcome(payExit(w.vault, w.v, w.overThere(w.exit(1, 40n), next, second)))).toBe('ask:no(3)')
    expect(w.home.outcome(payExit(w.vault, w.v, w.away.export(w.exit(1, 40n), old, first, { domainId: 'l3' })))).toBe('ask:no(3)')
    expect(w.home.outcome(payExit(w.vault, w.v, w.away.export(w.exit(1, 40n), old, first, { executedThroughMs: w.home.now + 1n })))).toBe('ask:no(4)')
    expect(w.home.outcome(payExit(w.vault, w.v, w.overThere(w.exit(1, 40n))))).toBe('accepted')
  })
  it('never has more about than the vault holds, and holds no more than its limit', () => {
    const w = new World().open()
    w.pays(1, 1_000n)
    expect(w.home.outcome(deposit(w.vault, w.v, { name: name(2), from: A, to: B, amount: 1n }))).toBe('ask:no(6)')
    expect(w.home.outcome(deposit(w.vault, w.v, { name: name(1), from: A, to: B, amount: 0n }))).not.toBe('accepted')
    w.enters(1, 1_000n)
    w.leaves(1, 1_000n)
    w.home.apply(payExit(w.vault, w.v, w.overThere(w.exit(1, 1_000n))))
    // A name is used once
    expect(w.home.outcome(deposit(w.vault, w.v, { name: name(1), from: A, to: B, amount: 5n }))).toBe('ask:no(2)')
    w.pays(2, 1_000n, C)
    w.enters(2, 1_000n, C)
    expect(w.away.outcome(leaveClaims(w.claims, w.b, { name: name(1), from: C, to: C, amount: 5n }))).toBe('ask:no(2)')
    // Whoever defined the claim can't make any, nor begin with more than it says
    expect(w.away.outcome({ takes: [{ from: { supply: w.claim.resourceId }, amount: 1n, to: C, by: C }] })).toBe('supply:fixed')
    const more = claimAsset(AWAY, C, { name: 'more', limit: 100n }), plan = beginClaims(claimsProgram.id, more, { peer: w.b.peer, vault: w.vault.thing }, C)
    expect(w.away.outcome({ ...plan, takes: [...plan.takes!, { from: { supply: more.resourceId }, amount: 1n, to: C, by: C }] })).toBe('supply:too_large')
    expect(w.away.outcome({ ...plan, takes: [{ ...plan.takes![0]!, amount: 99n }, { from: { supply: more.resourceId }, amount: 1n, to: C, by: C }] })).toBe('row:underpaid')
    const open = w.away.asset(carol, 'open'), begun = beginClaims(claimsProgram.id, { ...open, definition: { ...open.definition, maxSupply: 5n } }, { peer: w.b.peer, vault: w.vault.thing }, C)
    expect(w.away.outcome(begun)).not.toBe('accepted')
  })
  it('has its claims named once, by its founder', () => {
    const w = new World(), c = { asset: w.claim.resourceId, thing: w.claims.thing }
    expect(w.home.outcome(answerFor(w.vault, w.v, c, { signers: [A] }))).toBe('ask:no(7)')
    w.open()
    expect(w.home.outcome(answerFor(w.vault, w.v, c, { signers: [C] }))).toBe('ask:no(2)')
  })
  it('is left by an account whose members agree', () => {
    const w = new World().open(), [joint] = w.away.apply({ asks: [newAccount(accountProgram.id, rules(group(2, B, C)))], signers: [B] }), at = { thing: joint!, program: accountProgram.id }
    w.pays(1, 100n, joint!)
    w.enters(1, 100n, joint!)
    expect(w.away.outcome(leaveClaims(w.claims, w.b, { name: name(1), from: acting(at, { signers: [B] }), to: A, amount: 30n }))).toBe('ask:no(3)')
    w.away.apply(leaveClaims(w.claims, w.b, { name: name(1), from: acting(at, { signers: [B, C] }), to: A, amount: 30n }))
    const before = w.has(A)
    w.home.apply(payExit(w.vault, w.v, w.overThere(w.exit(1, 30n, A))))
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
  it('pays everybody from the last state, and nobody twice', () => {
    const w = silent(), last = w.overThere({ kind: 'account', principalId: B, resourceId: w.claim.resourceId, balance: 500n }), d = w.of(2, 50n, C), missing = w.overThere(missingRow(w.home.ref, w.vault, w.v.claims!, name(2), d))
    w.home.apply(closeVault(w.vault, w.v))
    w.home.apply(showState(w.vault, w.v, w.overThere(w.nothing())))
    expect(w.v.closing).toBe(null) // it is as late as the closing
    w.home.now += 1n
    w.home.apply(closeVault(w.vault, w.v))
    expect(w.home.outcome(closeVault(w.vault, w.v))).toBe('ask:no(4)')
    w.home.now += 7n * DAY - 1n
    expect(w.home.outcome(takeClaim(w.vault, w.v, last, B, { signers: [B] }))).toBe('ask:no(5)')
    expect(w.home.outcome(returnDeposit(w.vault, w.v, name(2), d, missing))).toBe('ask:no(5)')
    w.home.now += 1n
    expect(w.home.outcome(deposit(w.vault, w.v, { name: name(3), from: A, to: B, amount: 1n }))).toBe('ask:no(4)')
    expect(w.home.outcome(takeClaim(w.vault, w.v, last, C, { signers: [C] }))).toBe('ask:no(7)')
    const before = w.has(A)
    w.home.apply(takeClaim(w.vault, w.v, last, C, { signers: [B] }))
    w.home.apply(payExit(w.vault, w.v, w.overThere(w.exit(1, 100n))))
    w.home.apply(returnDeposit(w.vault, w.v, name(2), d, missing))
    expect([w.has(C), w.has(B), w.has(A) - before, w.has(w.vault.thing)]).toEqual([500n, 200n, 50n, 0n])
    w.home.apply(pay({ from: A, to: w.vault.thing, resourceId: w.usd.resourceId, amount: 900n }))
    expect(w.home.outcome(takeClaim(w.vault, w.v, last, C, { signers: [B] }))).toBe('import:already_used')
    expect(w.home.outcome(returnDeposit(w.vault, w.v, name(2), d, missing))).toMatch(/ask:no\(2\)|import:already_used/)
    // A deposit that arrived doesn't go back
    expect(() => w.overThere(missingRow(w.home.ref, w.vault, w.v.claims!, name(1), w.of(1, 600n)))).toThrow('ROW_IN_STATE')
    expect(w.home.outcome(returnDeposit(w.vault, w.v, name(1), w.of(1, 600n), w.overThere({ kind: 'unused', actor: w.claims.thing, importId: name(98) })))).toBe('ask:no(8)')
  })
  it('goes by the latest state anybody shows, and never by one older than any it paid from', () => {
    const w = silent(), was = w.copy()
    w.leaves(2, 500n)
    both(w, 2n * DAY)
    w.home.apply(payExit(w.vault, w.v, w.overThere(w.exit(2, 500n))))
    w.home.now += 1n
    w.home.apply(closeVault(w.vault, w.v))
    // In the older one bob still has what he was just paid
    const older = w.overThere({ kind: 'account', principalId: B, resourceId: w.claim.resourceId, balance: 500n }, old, first, was)
    w.home.apply(showState(w.vault, w.v, w.overThere(w.nothing(), old, first, was)))
    expect(w.v.latest!.throughMs).toBe(2n * DAY)
    w.home.now += 7n * DAY
    expect(w.home.outcome(takeClaim(w.vault, w.v, older, B, { signers: [B] }))).toBe('ask:no(3)')
    expect(w.home.outcome(showState(w.vault, w.v, w.overThere(w.nothing())))).toBe('ask:no(4)')
    w.home.apply(payExit(w.vault, w.v, w.overThere(w.exit(1, 100n))))
    expect(w.has(w.vault.thing)).toBe(50n)
  })
  it('opens again when the other ledger turns out to be alive', () => {
    const w = silent()
    w.home.apply(closeVault(w.vault, w.v))
    w.home.now += 6n * DAY
    w.away.now = w.home.now
    w.home.apply(payExit(w.vault, w.v, w.overThere(w.exit(1, 100n))))
    expect(w.v.closing).toBe(null)
    w.home.now += 7n * DAY
    w.pays(3, 1n)
  })
  it('gives deposits back when it never signed a state', () => {
    const w = new World().open()
    w.pays(1, 60n)
    w.home.apply(closeVault(w.vault, w.v))
    expect(w.home.outcome(returnDeposit(w.vault, w.v, name(1), w.of(1, 60n), null))).toBe('ask:no(5)')
    w.home.now += 7n * DAY
    w.home.apply(returnDeposit(w.vault, w.v, name(1), w.of(1, 60n), null))
    expect([w.has(A), w.home.state.said(w.vault.thing, inKey(name(1)))]).toEqual([5_000n, null])
    expect(w.home.outcome(returnDeposit(w.vault, w.v, name(1), w.of(1, 60n), null))).toBe('ask:no(2)')
  })
})

describe('whose word counts', () => {
  const change = (w: World, to: typeof next, number: bigint, members: readonly Person[]) => {
    const said = handOver(to, number)
    w.away.apply(decide(w.keeper, { signers: members.map(m => m.principalId) }, said))
    return committeeRow(w.keeper.thing, said.notes!.committee!)
  }
  it('is followed to the next committee, and then nothing else counts that the old one signed', () => {
    const w = new World().open()
    w.pays(1, 600n)
    w.enters(1, 600n)
    w.leaves(1, 100n)
    both(w, DAY)
    const three = first.slice(0, 3), row = change(w, next, 1n, three), said = w.overThere(row)
    expect(w.home.outcome(followVault(w.vault, w.v, w.overThere(row, next, second)))).toBe('ask:no(3)')
    w.home.apply(followVault(w.vault, w.v, said))
    // From the very state that showed it anything can still be shown; from a later one the old committee signed, nothing
    const paid = w.overThere(w.exit(1, 100n))
    both(w, 2n * DAY)
    w.leaves(2, 500n)
    expect(w.home.outcome(payExit(w.vault, w.v, w.overThere(w.exit(2, 500n))))).toBe('ask:no(3)')
    w.home.apply(payExit(w.vault, w.v, paid))
    w.home.apply(payExit(w.vault, w.v, w.overThere(w.exit(2, 500n), next, second)))
    expect(w.has(B)).toBe(700n)
    // It can hand back, by a state of its own and not by the old row
    both(w, 3n * DAY)
    const back = change(w, old, 2n, three)
    expect(w.home.outcome(followVault(w.vault, w.v, w.overThere(back)))).toBe('ask:no(3)')
    w.home.apply(followVault(w.vault, w.v, w.overThere(back, next, second)))
    expect(w.v.peer.by).toMatchObject({ kind: 'signed', trust: (signedBy(old) as { trust: Uint8Array }).trust })
    expect(w.home.outcome(followVault(w.vault, w.v, said))).toBe('import:already_used')
  })
  it('is followed from no state older than one it was shown, and by nobody without a keeper', () => {
    const w = new World().open(), row = change(w, next, 1n, first), then = w.copy()
    both(w, DAY)
    w.home.apply(showState(w.vault, w.v, w.overThere(w.nothing())))
    expect(w.home.outcome(followVault(w.vault, w.v, w.overThere(row, old, first, then)))).toBe('ask:no(3)')
    expect(w.home.outcome(followVault(w.vault, w.v, w.overThere(row)))).toBe('accepted')
    const said = handOver(next, 1n), [k] = w.home.apply({ asks: [newAccount(accountProgram.id, rules(group(1, A)), { notes: said.notes! })], signers: [A] })
    expect(w.away.outcome(followClaims(w.claims, w.b, w.atHome(committeeRow(k!, said.notes!.committee!))))).toBe('ask:no(8)')
  })
  it('can be that of a thing on the same ledger, which no signature replaces', () => {
    // An account stands in for one that checks steps
    const w0 = new World(), [watch] = w0.home.apply({ asks: [newAccount(accountProgram.id, rules(group(1, C)))], signers: [C] })
    const w = new World(1_000n, { kind: 'thing', thing: watch! }).open(), says = (s: ShownState) => { w.home.state = w.home.state.with(['account/' + Buffer.from(watch!).toString('hex'), 'state', STANDS_KEY, ShownState.encode(s)]) }
    w.pays(1, 100n)
    w.enters(1, 100n)
    w.leaves(1, 40n)
    const x = w.overThere(w.exit(1, 40n), next, second)
    expect(w.home.outcome(payExit(w.vault, w.v, x))).toBe('ask:no(3)')
    says({ root: x.certified.attestation.domainStateRoot, throughMs: w.away.now })
    // Its root says all that is in it, so whoever signed the proof is no matter
    w.home.apply(payExit(w.vault, w.v, x))
    w.leaves(2, 60n)
    expect(w.home.outcome(payExit(w.vault, w.v, w.overThere(w.exit(2, 60n))))).toBe('ask:no(3)')
  })
})
