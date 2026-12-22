import { describe, expect, it } from 'vitest'
import type { ResourceEntry, VersionedObject } from '@chronolog-ledger/core'
import { evalProgram, staticMaxSteps } from '@chronolog-ledger/crl-ref'
import {
  accountOf, approve, asset, deposit, buildIntent, cancelVesting, carryMotion, claimVested, consent, defineAsset, makeOffer, makeOrder, motion, moveThat, offer, order, pay, payFromTreasury, returnMotion,
  spendTreasury, takeOffer, takeOrder, treasury, treasuryOf, vest, vesting, withdrawOffer, type IntentPlan,
} from '@chronolog-ledger/kit'
import { owned, TEST_LEDGER, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import { CRL_INTERPRETER_SHA256, CrlWasmInterpreter } from '@chronolog-ledger/runtime'
import { binary, invocations, leanEvaluations, type Invocation } from './interpreter-fixture.js'

const wasm = new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)
const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol')
const [a, b, c] = [alice, bob, carol].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array]

/** One accepted plan and one refused plan for each way a kit object is spent. */
function plans(): { ledger: TestLedger; cases: [name: string, plan: IntentPlan, at: bigint, outcome: string][] } {
  const l = new TestLedger([alice, bob, carol], { programs: [vesting, treasury, motion, offer, order] })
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
  const payOut = (...signers: Uint8Array[]) => payFromTreasury(t, [{ to: c, resourceId: usd.resourceId, amount: 45n }], signers)
  const spend = (...signers: Uint8Array[]): IntentPlan => ({ signers, inputs: [spendTreasury(t)], outputs: [{ ownership: owned(carol), resources: [$(100n)] }] })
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
    ['motion', { ...carry, signers: [c] }, 2000n, 'accepted'], ['motion, one consent', { ...carry, statements: carry.statements!.slice(1), signers: [c] }, 2000n, 'predicate:rejected(1313)'],
    ['motion returned', returnMotion(m, mt, c), 4000n, 'accepted'], ['motion returned early', returnMotion(m, mt, c), 2000n, 'predicate:rejected(1315)'],
    ['offer', takeOffer(f, ot, b, { from: [euros], change: [e(60n)] }), 2000n, 'accepted'], ['offer, expired', takeOffer(f, ot, b, { from: [euros], change: [e(60n)] }), 4000n, 'predicate:rejected(1402)'],
    ['offer withdrawn', withdrawOffer(f, a), 4000n, 'accepted'], ['order in part', fill, 2000n, 'accepted'],
    ['order, short', { ...fill, outputs: [{ ...fill.outputs![0]!, resources: [e(6n)] }, ...fill.outputs!.slice(1, -1), { ownership: owned(bob), resources: [e(94n)] }] }, 2000n, 'predicate:rejected(1403)'],
  ] }
}

describe('kit predicates in Lean and on the pinned interpreter', () => {
  const { ledger, cases } = plans()
  // Every run below, for one call of Lean's evaluator at the end
  const ran: { x: Invocation; expected: ReturnType<typeof evalProgram> }[] = []
  const same = (x: Invocation) => {
    const expected = evalProgram(x.program, x.view, x.redeemer, x.limit)
    expect(wasm.evalProgram(x.program, x.view, x.redeemer, x.limit)).toEqual(expected)
    expect(expected.fuelUsed).toBeLessThanOrEqual(staticMaxSteps(x.program))
    ran.push({ x, expected })
    return expected
  }
  it.each(cases)('decides alike, and at exact fuel limits: %s', (_name, plan, at, outcome) => {
    ledger.now = at
    expect(ledger.outcome(plan)).toBe(outcome)
    const seen = invocations(ledger, plan)
    expect(seen).toHaveLength(1)
    const { fuelUsed } = same(seen[0]!)
    expect(same({ ...seen[0]!, limit: fuelUsed }).fuelUsed).toBe(fuelUsed)
    expect(same({ ...seen[0]!, limit: fuelUsed - 1n }).ok).toBe(false)
  })
  it('decides all of them as Lean does, for the same fuel', () => {
    expect(ran).toHaveLength(3 * cases.length)
    expect(leanEvaluations(ran.map(r => r.x))).toEqual(ran.map(r => r.expected))
  })
})
