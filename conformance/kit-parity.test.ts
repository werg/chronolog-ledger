import { describe, expect, it } from 'vitest'
import { committeeConfigHash, committeeOf, sha256, utf8, type ImportedRow, type ObjectRef, type ResourceEntry, type VersionedObject } from '@chronolog-ledger/core'
import { evalProgram, staticMaxSteps } from '@chronolog-ledger/crl-ref'
import {
  accountOf, approve, asset, Bridge, deposit, buildIntent, cancelVesting, carryMotion, claimVested, consent, defineAsset, followHandover, makeOffer, makeOrder, motion, moveThat, allow, asPerson, addDevices, changeNow, finishChange, person, personOf, proposeChange, revoke, stopChange, offer, office, officeOf, openVault, order, pay, payExit, asTreasury, payAll, returnDeposit, returnMotion,
  showState, signHandover, spendTreasury, startClosing, takeClaim, takeOffer, takeOrder, treasury, treasuryOf, vault, vest, vesting, withdrawOffer, type IntentPlan, type Signer,
} from '@chronolog-ledger/kit'
import { owned, TEST_LEDGER, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import { ledgerStateRoot } from '@chronolog-ledger/ledger-program'
import { CRL_INTERPRETER_SHA256, CrlWasmInterpreter } from '@chronolog-ledger/runtime'
import { binary, invocations, leanEvaluations, type Invocation } from './interpreter-fixture.js'

const wasm = new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)
const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol')
const [a, b, c] = [alice, bob, carol].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array]

type Case = [name: string, plan: IntentPlan, at: bigint, outcome: string]
/** `runs` is how many predicates the plan runs: two when it consumes an object and creates or draws on another. */
interface Run { ledger: TestLedger; state: TestLedger['state']; plan: Case; runs: number }
/** One accepted plan and one refused plan for each way a kit object is spent. */
function plans(): { ledger: TestLedger; cases: Case[] } {
  const l = new TestLedger([alice, bob, carol], { programs: [vesting, treasury, office, person, motion, offer, order] })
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
  l.roles = [[a, 'administrator'], [c, 'administrator'], [b, 'writer']]
  const [seat] = l.apply({ signers: [a], outputs: [officeOf({ role: 'administrator', threshold: 2n }, { resources: [] })] }) as [VersionedObject]
  const [self] = l.apply({ signers: [a], outputs: [personOf({ devices: [a, b], recovery: { threshold: 1n, members: [{ who: c, weight: 1n }] }, waitMs: 500n })] }) as [VersionedObject]
  l.apply(pay({ from: asTreasury(t, [a, b]), to: accountOf(self), resourceId: usd.resourceId, amount: 1n }))
  const purse = (who: Uint8Array) => allow({ from: asPerson(self, who), to: c, resourceIds: [usd.resourceId], limits: { total: 1n } }), spare = allow({ from: asTreasury(t, [a, c]), to: b, resourceIds: [usd.resourceId] })
  const [given] = l.apply(purse(a)) as [VersionedObject], [lost] = l.apply(proposeChange(self, { devices: [c] }, 2600n, [c])) as [VersionedObject]
  const payOut = (...signers: Uint8Array[]) => payAll(asTreasury(t, signers), [{ to: c, resourceId: usd.resourceId, amount: 45n }])
  const spend = (...signers: Uint8Array[]): IntentPlan => ({ signers, inputs: [spendTreasury(t)], outputs: [{ ownership: owned(carol), resources: [$(100n)] }] })
  const move = (...signers: Uint8Array[]): IntentPlan => ({ signers, inputs: [spendTreasury(seat)], outputs: [{ ...officeOf({ role: 'administrator', threshold: 1n }, {}), successorOf: seat }] })
  const carry = carryMotion(m, mt, [bob, carol].map(s => consent(TEST_LEDGER, m, s)), a), fill = takeOrder(r, rt, 10n, b, { from: [euros], change: [e(93n)] })
  // Approvals of paying Carol, on an intent that pays her or, in the second case, Bob
  const approved = (n: 1 | 2, ...who: (typeof bob)[]): IntentPlan => ({ ...spend(), outputs: [{ ownership: owned(n === 1 ? carol : bob), resources: [$(100n)] }],
    statements: who.map(m => approve(buildIntent(TEST_LEDGER, spend()), m)) })
  return { ledger: l, cases: [
    ['vesting claim', claimVested(v, vt, 2333n), 2333n, 'accepted'], ['vesting claim, another signer', { ...claimVested(v, vt, 2333n), signers: [c] }, 2333n, 'predicate:rejected(1202)'],
    ['vesting cancel', cancelVesting(v, vt, 2500n), 2500n, 'accepted'], ['vesting cancel, another signer', { ...cancelVesting(v, vt, 2500n), signers: [c] }, 2500n, 'predicate:rejected(1204)'],
    ['treasury', spend(a, c), 2000n, 'accepted'], ['treasury, one signer', spend(a), 2000n, 'predicate:rejected(1302)'],
    ['treasury, approved apart', approved(1, bob, carol), 2000n, 'accepted'], ['treasury, approved for something else', approved(2, bob, carol), 2000n, 'predicate:rejected(1302)'],
    ['treasury, from its account', payOut(a, c), 2000n, 'accepted'], ['treasury, from its account, one signer', payOut(c), 2000n, 'predicate:rejected(1302)'],
    ['office', move(a, c), 2000n, 'accepted'], ['office, one without the role', move(a, b), 2000n, 'predicate:rejected(1323)'],
    ['office, one approved apart', { ...move(c), statements: [approve(buildIntent(TEST_LEDGER, move(c)), alice)] }, 2000n, 'accepted'],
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
  ] }
}

/** The same for a vault and the claims on it, and the state of the ledger each plan is for. */
async function vaultPlans(): Promise<Run[]> {
  const [members, heirs] = [[1, 2, 3, 4], [5, 6, 7, 8]].map(g => g.map(n => testSigner('member ' + n))) as [Signer[], Signer[]], everyone = [alice, bob, carol, ...members, ...heirs]
  const committee = committeeOf(members), trust = committeeConfigHash(committee), wait = 3_600_000n
  const there = { logId: sha256(utf8('other-log')), domainId: 'market', issuer: c, name: 'usd from home' }, usd = asset(TEST_LEDGER, a, { name: 'usd' })
  const home = new TestLedger(everyone, { programs: [vault] }), cases: Run[] = []
  const add = (ledger: TestLedger, name: string, plan: IntentPlan, outcome = 'accepted', runs = 1) => { cases.push({ ledger, state: ledger.state, plan: [name, plan, ledger.now, outcome], runs }); return plan }
  const shows = (l: TestLedger, what: ObjectRef | ImportedRow) => l.export(what, committee, members)
  home.apply(defineAsset(usd, [{ to: a, entry: { resourceId: usd.resourceId, amount: 1000n }, toAccount: true }]))
  const [open] = home.apply(add(home, 'vault opened', openVault({ resourceId: usd.resourceId, away: there, trust, limit: 500n, waitMs: wait }, a))) as [VersionedObject]
  const bridge = new Bridge({ home: { ...TEST_LEDGER, resourceId: usd.resourceId, vault: open.objectId }, away: there, trust }), claim = bridge.claim.resourceId
  const away = new TestLedger(everyone, { programs: [vault, bridge.policy.program], resources: [bridge.claim], objects: [bridge.peer] }, { ...there, authorityCutMs: 1n })
  add(home, 'deposit over the limit', bridge.deposit(open, { from: a, to: b, amount: 501n }), 'predicate:rejected(1505)')
  const [first] = home.apply(add(home, 'deposit', bridge.deposit(open, { from: a, to: b, amount: 100n }))) as [VersionedObject]
  const receive = bridge.receive(bridge.peer, await shows(home, first), c)
  add(away, 'claims minted for another', { ...receive, outputs: [{ ...receive.outputs![0]!, ownership: owned(carol) }] }, 'predicate:rejected(1508)')
  away.apply(add(away, 'claims minted', receive))
  const [leaving] = away.apply(bridge.exit({ from: b, to: b, amount: 30n })) as [VersionedObject], [late] = home.apply(bridge.deposit(open, { from: a, to: c, amount: 40n })) as [VersionedObject]
  const exit = await shows(away, leaving), held = await shows(away, { kind: 'account', principalId: b, resourceId: claim, balance: 70n })
  add(home, 'exit paid', payExit(open, exit, c))
  add(home, 'exit paid to another', { ...payExit(open, exit, c), outputs: [{ ...payExit(open, exit, c).outputs![0]!, ownership: owned(carol) }] }, 'predicate:rejected(1508)')
  home.now += 50n
  const openState = home.state
  add(home, 'closing begun by someone else', { ...startClosing(open, held, b, home.now), signers: [c] }, 'predicate:rejected(1511)')
  const [closing] = home.apply(add(home, 'closing begun', startClosing(open, held, b, home.now), 'accepted', 2)) as [VersionedObject]
  add(home, 'claim taken early', takeClaim(closing, held, b), 'predicate:rejected(1510)')
  away.now += 10n
  const [shown] = home.apply(add(home, 'a later state shown', showState(closing, await shows(away, bridge.unminted(late)), c), 'accepted', 2)) as [VersionedObject]
  add(home, 'an earlier state shown', showState(shown, exit, c), 'predicate:rejected(1511)')
  home.now += wait
  add(home, 'claim taken', takeClaim(shown, await shows(away, { kind: 'account', principalId: b, resourceId: claim, balance: 70n }), b))
  add(home, 'claim taken by the state before', takeClaim(shown, held, b), 'predicate:rejected(1508)')
  add(home, 'deposit returned', returnDeposit(shown, late, await shows(away, bridge.unminted(late)), c), 'accepted', 2)

  // Each ledger's committee is followed by another, with the vault open and, from the state it was in, closing
  const next = committeeOf(heirs)
  const hands = (l: TestLedger, of: TestLedger, contract: Uint8Array, by = members) => signHandover(l.ref, { contract, era: 0n, from: committee, last: { root: ledgerStateRoot(of.state), throughMs: of.now }, to: next }, by)
  home.now -= wait
  away.now += 10n
  const told = hands(home, away, open.objectId)
  add(home, 'handover while closing', followHandover(shown, told, b), 'accepted', 2)
  home.state = openState
  add(home, 'handover signed by the new committee', followHandover(open, hands(home, away, open.objectId, heirs), b), 'predicate:rejected(1512)')
  add(home, 'handover signed by half', followHandover(open, hands(home, away, open.objectId, members.slice(0, 2)), b), 'predicate:rejected(1512)')
  add(home, 'handover signed one by one', followHandover(open, members.slice(0, 3).flatMap(m => hands(home, away, open.objectId, [m])), b), 'accepted', 2)
  add(home, 'handover of another vault', followHandover(open, hands(home, away, bridge.peer.objectId), b), 'predicate:rejected(1512)')
  const [followed] = home.apply(add(home, 'handover', followHandover(open, told, b), 'accepted', 2)) as [VersionedObject]
  add(home, 'exit paid by the state the handover names', payExit(followed, await shows(away, leaving), c))
  away.now += 10n
  add(home, 'exit proven by the old committee', payExit(followed, await shows(away, leaving), c), 'predicate:rejected(1508)')
  add(home, 'exit proven by the new committee', payExit(followed, await away.export(leaving, next, heirs), c))
  add(home, 'closing begun with a deposit', startClosing(followed, { deposit: late }, a, home.now), 'accepted', 2)
  // Home is ahead by the clock there, and nothing is taken over from the future
  const heard = followHandover(bridge.peer, hands(away, home, bridge.peer.objectId), b)
  away.now = home.now - 1n
  add(away, 'peer handover, a moment early', heard, 'predicate:rejected(1512)')
  away.now = home.now
  add(away, 'peer handover', heard, 'accepted', 2)
  return cases
}
const vaults = await vaultPlans()

describe('kit predicates in Lean and on the pinned interpreter', () => {
  const { ledger, cases } = plans()
  const all: Run[] = [...cases.map(plan => ({ ledger, state: ledger.state, plan, runs: 1 })), ...vaults]
  // Every run below, for one call of Lean's evaluator at the end
  const ran: { x: Invocation; expected: ReturnType<typeof evalProgram> }[] = []
  const same = (x: Invocation) => {
    const expected = evalProgram(x.program, x.view, x.redeemer, x.limit)
    expect(wasm.evalProgram(x.program, x.view, x.redeemer, x.limit)).toEqual(expected)
    expect(expected.fuelUsed).toBeLessThanOrEqual(staticMaxSteps(x.program))
    ran.push({ x, expected })
    return expected
  }
  it.each(all.map(x => [x.plan[0], x] as const))('decides alike, and at exact fuel limits: %s', (_name, { ledger, state, plan: [, plan, at, outcome], runs }) => {
    ledger.now = at
    ledger.state = state
    expect(ledger.outcome(plan)).toBe(outcome)
    const seen = invocations(ledger, plan)
    expect(seen).toHaveLength(runs)
    for (const x of seen) {
      const { fuelUsed } = same(x)
      expect(same({ ...x, limit: fuelUsed }).fuelUsed).toBe(fuelUsed)
      expect(same({ ...x, limit: fuelUsed - 1n }).ok).toBe(false)
    }
  })
  it('decides all of them as Lean does, for the same fuel', async () => {
    expect(ran).toHaveLength(3 * all.reduce((n, x) => n + x.runs, 0))
    expect(await leanEvaluations(ran.map(r => r.x))).toEqual(ran.map(r => r.expected))
  }, 240_000)
})
