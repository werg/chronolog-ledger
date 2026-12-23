import { afterEach, describe, expect, it } from 'vitest'
import { committeeConfigHash, committeeOf, encodePayload, encodeTransaction, onceId, sha256, transactionHash, toHex, utf8, type ImportedRow, type ObjectRef, type ResourceEntry, type Transaction, type VersionedObject } from '@chronolog-ledger/core'
import {
  accountOf, addDevices, allow, approve, asPerson, asset, asTreasury, beginVault, Bridge, buildIntent, cancelVesting, carryMotion, changeNow, claimVested, consent, defineAsset, deposit, finishChange, followHandover, makeOffer, makeOrder, motion,
  moveThat, offer, openVault, order, pay, payAll, payExit, peerObject, person, personOf, proposeChange, returnDeposit, returnMotion, revoke, showState, signHandover, spendTreasury, startClosing, stopChange, takeClaim, takeOffer, takeOrder, treasury,
  treasuryOf, vault, vest, vesting, withdrawOffer, type IntentPlan, type LedgerRef, type Signer,
} from '@chronolog-ledger/kit'
import { owned, startRows, TEST_LEDGER, TestLedger, type Start, type TestResult } from '@chronolog-ledger/kit/testing'
import { outputsOf, verifying, type LedgerState } from '@chronolog-ledger/ledger-program/world'
import { alice, bob, carol, encode, fixtureSigner, fixtureVerify, oracle } from './ledger-fixtures.js'

/**
 * Each way that something of the kit is spent, once as it should be and once not: the model in Lean decides these as the rules in Rust do, on the whole
 * state they meet, for the same count and to the same root. Escrows, holds and offices are among the scenarios (`ledger-scenarios.ts`).
 */
const [a, b, c] = [alice, bob, carol].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array]

/** A ledger that remembers how it came to each of its states, for the model to go the same way. */
class Recorded extends TestLedger {
  private readonly past = new Map([[this.state, [] as readonly unknown[]]])
  constructor(signers: Signer[], private readonly from: Start, ref?: LedgerRef) { super(signers, from, ref) }
  /** What the last transaction met, as a request, whether or not it was accepted. */
  asked: Uint8Array = new Uint8Array()
  override run(transaction: Transaction, evidence: readonly Uint8Array[] = []): TestResult {
    const { ref: { logId, domainId, maxFuel }, state, programs, sources, now: atMs } = this, encoded = encodeTransaction(transaction), id = transactionHash(encoded)
    const steps = [...this.past.get(state)!, [encodePayload(encoded, evidence), atMs, id, id, 0n, [], [], programs === 'open', maxFuel, sources.map(x => [x.logId, x.domainId, x.committeeConfigHash])]]
    const r = state.run(this.rules, { transaction: encoded, atMs, factId: id, request: id }, evidence)
    this.asked = encode([logId, domainId, false, startRows(this.from), steps])
    if (r.ok) this.past.set(r.state, steps)
    return { ...r, outputs: r.ok ? outputsOf(transaction, r.state) : [] }
  }
}
/** A plan for a ledger as it is just then, and what the rules say to it. */
interface Case { readonly name: string; readonly ledger: Recorded; readonly state: LedgerState; readonly now: bigint; readonly plan: IntentPlan; readonly outcome: string }
/** One accepted plan and one refused plan for each way a kit object is spent. */
function plans(): Case[] {
  const l = new Recorded([alice, bob, carol], { programs: [vesting, treasury, person, motion, offer, order] })
  const usd = asset(TEST_LEDGER, a, { name: 'usd' }), eur = asset(TEST_LEDGER, b, { name: 'eur' })
  const $ = (amount: bigint): ResourceEntry => ({ resourceId: usd.resourceId, amount }), e = (amount: bigint): ResourceEntry => ({ resourceId: eur.resourceId, amount })
  const [money, more] = l.apply(defineAsset(usd, [{ to: a, entry: $(500n) }, { to: a, entry: $(60n) }])) as [VersionedObject, VersionedObject], [euros] = l.apply(defineAsset(eur, [{ to: b, entry: e(100n) }])) as [VersionedObject]
  const vt = { beneficiary: b, canceller: a, resourceId: usd.resourceId, total: 100n, startMs: 2000n, cliffMs: 2100n, endMs: 3000n }
  const group = { threshold: 2n, members: [a, b, c].map(who => ({ who, weight: 1n })) }, mt = { ...group, payee: b, returnTo: a, closesMs: 4000n }
  const ot = { maker: a, price: e(40n), expiresMs: 4000n }, rt = { maker: a, sells: usd.resourceId, payIn: eur.resourceId, num: 2n, den: 3n, expiresMs: 4000n }
  const [v, t, m, f, r] = l.apply({ signers: [a], inputs: [{ object: money }], outputs: [vest(vt), treasuryOf(group, { resources: [$(100n)] }),
    moveThat(mt, [$(100n)]), makeOffer(ot, [$(100n)]), makeOrder(rt, 100n)] }) as [VersionedObject, VersionedObject, VersionedObject, VersionedObject, VersionedObject]
  l.apply(deposit(more, a))
  l.apply(pay({ from: a, to: accountOf(t), resourceId: usd.resourceId, amount: 60n }))
  const [self] = l.apply({ signers: [a], outputs: [personOf({ devices: [a, b], recovery: { threshold: 1n, members: [{ who: c, weight: 1n }] }, waitMs: 500n })] }) as [VersionedObject]
  l.apply(pay({ from: asTreasury(t, [a, b]), to: accountOf(self), resourceId: usd.resourceId, amount: 1n }))
  const purse = (who: Uint8Array) => allow({ from: asPerson(self, who), to: c, resourceIds: [usd.resourceId], limits: { total: 1n } }), spare = allow({ from: asTreasury(t, [a, c]), to: b, resourceIds: [usd.resourceId] })
  const [given] = l.apply(purse(a)) as [VersionedObject], [lost] = l.apply(proposeChange(self, { devices: [c] }, 2600n, [c])) as [VersionedObject]
  const payOut = (...signers: Uint8Array[]) => payAll(asTreasury(t, signers), [{ to: c, resourceId: usd.resourceId, amount: 45n }])
  const spend = (...signers: Uint8Array[]): IntentPlan => ({ signers, inputs: [spendTreasury(t)], outputs: [{ ownership: owned(carol), resources: [$(100n)] }] })
  const carry = carryMotion(m, mt, [bob, carol].map(s => consent(TEST_LEDGER, m, s)), a), fill = takeOrder(r, rt, 10n, b, { from: [euros], change: [e(93n)] })
  // Approvals of paying Carol, on an intent that pays her or, in the second case, Bob
  const once = { at: accountOf(t), id: onceId(null, new Uint8Array(28)) }
  const approved = (n: 1 | 2, ...who: Signer[]): IntentPlan => ({ ...spend(), once, outputs: [{ ownership: owned(n === 1 ? carol : bob), resources: [$(100n)] }],
    statements: who.map(m => approve(buildIntent(TEST_LEDGER, { ...spend(), once }), m)) })
  return ([
    ['vesting claim', claimVested(v, vt, 2333n), 2333n, 'accepted'], ['vesting claim, another signer', { ...claimVested(v, vt, 2333n), signers: [c] }, 2333n, 'predicate:rejected(1202)'],
    ['vesting cancel', cancelVesting(v, vt, 2500n), 2500n, 'accepted'], ['vesting cancel, another signer', { ...cancelVesting(v, vt, 2500n), signers: [c] }, 2500n, 'predicate:rejected(1204)'],
    ['treasury', spend(a, c), 2000n, 'accepted'], ['treasury, one signer', spend(a), 2000n, 'predicate:rejected(1302)'],
    ['treasury, approved apart', approved(1, bob, carol), 2000n, 'accepted'], ['treasury, approved for something else', approved(2, bob, carol), 2000n, 'predicate:rejected(1302)'],
    ['treasury, from its account', payOut(a, c), 2000n, 'accepted'], ['treasury, from its account, one signer', payOut(c), 2000n, 'predicate:rejected(1302)'],
    ['treasury, an allowance', spare, 2000n, 'accepted'], ['treasury, an allowance by one signer', { ...spare, signers: [a] }, 2000n, 'predicate:rejected(1302)'],
    ['person, a device pays', pay({ from: asPerson(lost, b), to: c, resourceId: usd.resourceId, amount: 1n }), 2000n, 'accepted'],
    ['person, another allowance', { ...allow({ from: asPerson(lost, b), to: b, resourceIds: [usd.resourceId] }) }, 2000n, 'accepted'], ['person, an allowance by someone else', allow({ from: asPerson(lost, c), to: b, resourceIds: [usd.resourceId] }), 2000n, 'predicate:rejected(1332)'],
    ['person, allowance revoked', revoke(asPerson(lost, b), given), 2000n, 'accepted'], ['person, allowance revoked by someone else', revoke(asPerson(lost, c), given), 2000n, 'predicate:rejected(1332)'],
    ['person, change stopped', stopChange(lost, [a]), 2700n, 'accepted'],
    ['person, another change proposed', proposeChange(lost, { recovery: null }, 2500n, [b]), 2000n, 'accepted'], ['person, device added', addDevices(lost, [c], b), 2000n, 'accepted'], ['person, device added by a friend', addDevices(lost, [c], c), 2000n, 'predicate:rejected(1332)'],
    ['person, changed at once', changeNow(lost, { devices: [b] }, [b, c]), 2000n, 'accepted'], ['person, changed at once by devices only', changeNow(lost, { devices: [b] }, [a, b]), 2000n, 'predicate:rejected(1333)'],
    ['person, change with too short a wait', proposeChange(lost, { devices: [c] }, 2499n, [c]), 2000n, 'predicate:rejected(1334)'],
    ['person, change finished', finishChange(lost, a), 2600n, 'accepted'], ['person, change finished early', finishChange(lost, a), 2599n, 'predicate:rejected(1334)'],
    ['motion', { ...carry, signers: [c] }, 2000n, 'accepted'], ['motion, one consent', { ...carry, statements: carry.statements!.slice(1), signers: [c] }, 2000n, 'predicate:rejected(1313)'],
    ['motion returned', returnMotion(m, mt, c), 4000n, 'accepted'], ['motion returned early', returnMotion(m, mt, c), 2000n, 'predicate:rejected(1315)'],
    ['offer', takeOffer(f, ot, b, { from: [euros], change: [e(60n)] }), 2000n, 'accepted'], ['offer, expired', takeOffer(f, ot, b, { from: [euros], change: [e(60n)] }), 4000n, 'predicate:rejected(1402)'],
    ['offer withdrawn', withdrawOffer(f, a), 4000n, 'accepted'], ['order in part', fill, 2000n, 'accepted'],
    ['order, short', { ...fill, outputs: [{ ...fill.outputs![0]!, resources: [e(6n)] }, ...fill.outputs!.slice(1, -1), { ownership: owned(bob), resources: [e(94n)] }] }, 2000n, 'predicate:rejected(1403)'],
  ] as [string, IntentPlan, bigint, string][]).map(([name, plan, now, outcome]) => ({ name, ledger: l, state: l.state, now, plan, outcome }))
}

/** The same for a vault and the claims on it, and the state of the ledger each plan is for. */
function vaultPlans(): Case[] {
  const [members, heirs] = [[11, 12, 13, 14], [15, 16, 17, 18]].map(g => g.map(fixtureSigner)) as [Signer[], Signer[]], everyone = [alice, bob, carol, ...members, ...heirs]
  const committee = committeeOf(members), trust = committeeConfigHash(committee), wait = 3_600_000n
  const there = { logId: sha256(utf8('other-log')), domainId: 'market', issuer: c, name: 'usd from home' }, usd = asset(TEST_LEDGER, a, { name: 'usd' })
  const home = new Recorded(everyone, { programs: [vault] }), cases: Case[] = []
  const add = (ledger: Recorded, name: string, plan: IntentPlan, outcome = 'accepted') => { cases.push({ name, ledger, state: ledger.state, now: ledger.now, plan, outcome }); return plan }
  const shows = (l: Recorded, what: ObjectRef | ImportedRow) => l.export(what, committee, members)
  home.apply(defineAsset(usd, [{ to: a, entry: { resourceId: usd.resourceId, amount: 1000n }, toAccount: true }]))
  const [opened] = home.apply(add(home, 'vault opened', openVault({ resourceId: usd.resourceId, away: there, trust, limit: 500n, waitMs: wait }, a))) as [VersionedObject]
  const start = peerObject(there, 0, { home: TEST_LEDGER, trust }), bridge = new Bridge({ home: { ...TEST_LEDGER, resourceId: usd.resourceId, vault: opened.objectId }, away: there, peer: start.objectId }), claim = bridge.claim.resourceId
  const [open] = home.apply(add(home, 'vault begun', beginVault(opened, claim))) as [VersionedObject]
  const away = new Recorded(everyone, { programs: [vault, bridge.policy.program], resources: [bridge.claim], objects: [start] }, { ...there, authorityCutMs: 0n })
  add(home, 'deposit over the limit', bridge.deposit(open, { from: a, to: b, amount: 501n }), 'predicate:rejected(1505)')
  const [first] = home.apply(add(home, 'deposit', bridge.deposit(open, { from: a, to: b, amount: 100n }))) as [VersionedObject]
  const receive = bridge.receive(start, shows(home, first), c)
  add(away, 'claims minted for another', { ...receive, outputs: [{ ...receive.outputs![0]!, ownership: owned(carol) }] }, 'predicate:rejected(1508)')
  away.apply(add(away, 'claims minted', receive))
  const [leaving] = away.apply(bridge.exit({ from: b, to: b, amount: 30n })) as [VersionedObject], [late] = home.apply(bridge.deposit(open, { from: a, to: c, amount: 40n })) as [VersionedObject]
  const exit = shows(away, leaving), held = shows(away, { kind: 'account', principalId: b, resourceId: claim, balance: 70n })
  add(home, 'exit paid', payExit(open, exit, c))
  add(home, 'exit paid to another', { ...payExit(open, exit, c), outputs: [{ ...payExit(open, exit, c).outputs![0]!, ownership: owned(carol) }] }, 'predicate:rejected(1508)')
  home.now += 50n
  const openState = home.state
  add(home, 'closing begun by someone else', { ...startClosing(open, held, b, home.now), signers: [c] }, 'predicate:rejected(1511)')
  const [closing] = home.apply(add(home, 'closing begun', startClosing(open, held, b, home.now))) as [VersionedObject]
  add(home, 'claim taken early', takeClaim(closing, held, b), 'predicate:rejected(1510)')
  away.now += 10n
  const [shown] = home.apply(add(home, 'a later state shown', showState(closing, shows(away, bridge.unminted(late)), c))) as [VersionedObject]
  add(home, 'an earlier state shown', showState(shown, exit, c), 'predicate:rejected(1511)')
  home.now += wait
  add(home, 'claim taken', takeClaim(shown, shows(away, { kind: 'account', principalId: b, resourceId: claim, balance: 70n }), b))
  add(home, 'claim taken by the state before', takeClaim(shown, held, b), 'predicate:rejected(1508)')
  add(home, 'deposit returned', returnDeposit(shown, late, shows(away, bridge.unminted(late)), c))

  // Each ledger's committee is followed by another, with the vault open and, from the state it was in, closing
  const next = committeeOf(heirs)
  const hands = (l: Recorded, of: Recorded, contract: Uint8Array, by = members) => signHandover(l.ref, { contract, era: 0n, from: committee, last: { root: of.state.root, throughMs: of.now }, to: next }, by)
  home.now -= wait
  away.now += 10n
  const told = hands(home, away, open.objectId)
  add(home, 'handover while closing', followHandover(shown, told, b))
  home.state = openState
  add(home, 'handover signed by the new committee', followHandover(open, hands(home, away, open.objectId, heirs), b), 'predicate:rejected(1512)')
  add(home, 'handover signed by half', followHandover(open, hands(home, away, open.objectId, members.slice(0, 2)), b), 'predicate:rejected(1512)')
  add(home, 'handover signed one by one', followHandover(open, members.slice(0, 3).flatMap(m => hands(home, away, open.objectId, [m])), b))
  add(home, 'handover of another vault', followHandover(open, hands(home, away, start.objectId), b), 'predicate:rejected(1512)')
  const [followed] = home.apply(add(home, 'handover', followHandover(open, told, b))) as [VersionedObject]
  add(home, 'exit paid by the state the handover names', payExit(followed, shows(away, leaving), c))
  away.now += 10n
  add(home, 'exit proven by the old committee', payExit(followed, shows(away, leaving), c), 'predicate:rejected(1508)')
  add(home, 'exit proven by the new committee', payExit(followed, away.export(leaving, next, heirs), c))
  add(home, 'closing begun with a deposit', startClosing(followed, { deposit: late }, a, home.now))
  // Home is ahead by the clock there, and nothing is taken over from the future
  const heard = followHandover(start, hands(away, home, start.objectId), b)
  away.now = home.now - 1n
  add(away, 'peer handover, a moment early', heard, 'predicate:rejected(1512)')
  away.now = home.now
  add(away, 'peer handover', heard)
  return cases
}
afterEach(() => new Promise<void>(done => { setImmediate(done) }))
describe('what is spent by the contracts of the kit', () => {
  it.each([['objects of one ledger', plans], ['vaults and claims', vaultPlans]] as const)('Lean decides as Rust and the module do: %s', (_, make) => {
    const { cases, requests, module } = verifying(fixtureVerify, () => {
      const cases = make(), requests: Uint8Array[] = []
      const module = cases.map(({ ledger, state, now, plan }) => {
        Object.assign(ledger, { state, now })
        const { code, fuel, state: after } = ledger.try(plan)
        requests.push(ledger.asked)
        return { code, fuel: Number(fuel), root: toHex(after.root) }
      })
      return { cases, requests, module }
    })
    expect(module.map(({ code }, i) => [cases[i]!.name, code])).toEqual(cases.map(x => [x.name, x.outcome]))
    const lean = oracle(['run'], requests) as { code: string; root: string; fuel: number }[][]
    expect(lean.map((rows, i) => { const { code, fuel, root } = rows.at(-1)!; return { name: cases[i]!.name, code, fuel, root } })).toEqual(module.map((x, i) => ({ name: cases[i]!.name, ...x })))
  }, 120_000)
})
