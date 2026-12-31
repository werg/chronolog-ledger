import { expect, it } from 'vitest'
import { sha256, utf8 } from '@chronolog-ledger/core'
import type { IntentPlan, Party, Signer } from './intent.js'
import { BOOK_KEY, newPool, openPool, PoolBook, trade } from './market.js'
import { endJob, JOB_KEY, MAX_OFFERS, newJob, offerTo, openOffer, settleJob, SolverJob, turnAt, turnsOf } from './solvers.js'
import { program, TestLedger, testSigner } from './testing.js'
import { asAPrice } from './payouts.fixture.js'
import { fresh, tell } from '../../../conformance/ledger-fixtures.js'

const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol'), dan = testSigner('dan')
const A = alice.principalId, B = bob.principalId, C = carol.principalId, D = dan.principalId
const solvers = program('solvers'), market = program('market'), name = (s: string) => sha256(utf8(s))
/** Alice has 100 tok and wants usd. `bondOf`: bonds in the asset she wants, or in one of their own. */
function start(bonds: 'usd' | 'bond' = 'bond', more: readonly Signer[] = []) {
  const signers = [alice, bob, carol, dan, ...more], seed = new TestLedger(signers), tok = seed.asset(alice, 'tok'), usd = seed.asset(alice, 'usd'), bond = seed.asset(alice, 'bond')
  const l = new TestLedger(signers, { assets: [tok, usd, bond], accounts: [
    { owner: A, resourceId: tok.resourceId, amount: 1_000n },
    ...signers.slice(1).flatMap(s => [usd, bond].map(a => ({ owner: s.principalId, resourceId: a.resourceId, amount: 1_000n }))),
  ] })
  const terms = { sell: tok.resourceId, amount: 100n, want: usd.resourceId, least: 150n, bondOf: (bonds === 'usd' ? usd : bond).resourceId, leastBond: 20n, offersEndMs: 2_000n, openEndMs: 3_000n, turnMs: 500n }
  const [made] = l.apply(newJob(solvers.id, A, terms)), jobAt = { at: made!, program: solvers.id }
  const job = () => SolverJob.decode(l.state.said(jobAt.at, JOB_KEY)!)
  const offer = (who: Party, amount: bigint, bond?: bigint) => { const o = { amount, salt: name(`salt ${amount}`) }; l.apply(offerTo(jobAt, job(), who, o, bond)); return () => l.apply(openOffer(jobAt, who, o)) }
  const has = (who: Uint8Array) => [tok, usd, bond].map(a => l.balance(who, a))
  return { l, tok, usd, bond, terms, jobAt, job, offer, has }
}

it('goes to whoever offers most, who pays just that, and gives everybody their bonds back', () => {
  for (const bonds of ['usd', 'bond'] as const) {
    const { l, usd, bond, jobAt, job, offer, has } = start(bonds), b = offer(B, 160n), c = offer(C, 170n)
    expect(has(A)[0]).toBe(900n)
    // What is offered can't be opened while others may still offer
    expect(b).toThrow('no:4')
    l.now = 2_000n
    expect(() => offer(D, 180n)).toThrow('no:4')
    // Only as it was sealed
    expect(l.outcome(openOffer(jobAt, B, { amount: 165n, salt: name('salt 160') }))).toBe('no:9')
    b(); c()
    expect(turnAt(job(), l.now)).toBe(null)
    expect(l.outcome(settleJob(jobAt, job(), C))).toBe('no:4')
    l.now = 3_000n
    expect(turnsOf(job()).map(o => o.amount)).toEqual([170n, 160n])
    expect(turnAt(job(), l.now)!.solver).toEqual(C)
    expect(l.outcome(settleJob(jobAt, job(), B))).toBe('no:12')
    expect(l.outcome(endJob(jobAt, job(), D))).toBe('no:4')
    l.apply(settleJob(jobAt, job(), C))
    expect(l.outcome(settleJob(jobAt, job(), C))).toBe('no:13')
    // Ending it pays back what is held for others, on anybody's word
    expect(asAPrice(l, endJob(jobAt, job(), D), bob, (bonds === 'usd' ? usd : bond).resourceId)).toEqual(['accepted', 'deal:underpaid'])
    l.apply(endJob(jobAt, job(), D))
    expect([has(A), has(B), has(C)]).toEqual([[900n, 170n, 0n], [0n, 1_000n, 1_000n], [100n, 830n, 1_000n]])
    expect(has(jobAt.at)).toEqual([0n, 0n, 0n])
  }
})

it('gives the next one a turn, and the owner the bonds of those who kept no word', () => {
  const { l, jobAt, job, offer, has } = start(), b = offer(B, 160n), c = offer(C, 500n, 50n)
  offer(D, 400n, 30n)
  l.now = 2_500n
  b(); c()
  // Carol lets her turn go by
  l.now = 3_500n
  expect(turnAt(job(), l.now)!.solver).toEqual(B)
  expect(l.outcome(settleJob(jobAt, job(), C))).toBe('no:12')
  l.apply(settleJob(jobAt, job(), B))
  l.apply(endJob(jobAt, job(), B))
  expect([has(A), has(B), has(C), has(D)]).toEqual([[900n, 160n, 80n], [100n, 840n, 1_000n], [0n, 1_000n, 950n], [0n, 1_000n, 970n]])
  expect(has(jobAt.at)).toEqual([0n, 0n, 0n])
})

it('gives the owner their own back when nobody does it, and at once while nobody has offered', () => {
  const { l, jobAt, job, offer, has } = start(), b = offer(B, 160n)
  expect(l.outcome(endJob(jobAt, job(), A))).toBe('no:4')
  l.now = 2_500n
  b()
  l.now = 3_499n
  expect(l.outcome(endJob(jobAt, job(), A))).toBe('no:4')
  l.now = 3_500n
  expect(turnAt(job(), l.now)).toBe(null)
  l.apply(endJob(jobAt, job(), D))
  expect([has(A), has(B), has(jobAt.at)]).toEqual([[1_000n, 0n, 20n], [0n, 1_000n, 980n], [0n, 0n, 0n]])
  const early = start()
  expect(early.l.outcome(endJob(early.jobAt, early.job(), B))).toBe('no:4')
  early.l.apply(endJob(early.jobAt, early.job(), A))
  expect(early.has(A)).toEqual([1_000n, 0n, 0n])
})

it('has nobody end it who leaves out what lies there', () => {
  const { l, jobAt, job } = start(), whole = endJob(jobAt, job(), A), [ask] = whole.asks!
  expect(l.outcome({ asks: [{ ...ask!, from: ask!.from!.slice(1) }] })).toMatch(/^no:/)
})

it('takes a larger bond in the place of the smallest in a full job', () => {
  const crowd = Array.from({ length: MAX_OFFERS }, (_, i) => testSigner(`crowd-${i}`)), { l, jobAt, job, offer, has } = start('bond', crowd)
  crowd.forEach((s, i) => offer(s.principalId, 200n, BigInt(20 + i)))
  expect(() => offer(B, 201n, 20n)).toThrow('no:6')
  const b = offer(B, 201n, 21n)
  expect([has(crowd[0]!.principalId)[2], job().offers.length]).toEqual([1_000n, MAX_OFFERS])
  l.now = 2_000n
  b()
  l.now = 3_000n
  l.apply(settleJob(jobAt, job(), B))
  l.apply(endJob(jobAt, job(), B))
  // All others never opened theirs: 21 to 31
  expect([has(A), has(B)[2], has(jobAt.at)]).toEqual([[900n, 201n, 286n], 1_000n, [0n, 0n, 0n]])
})

it('is done through two pools in one transaction', () => {
  const { l, tok, usd, jobAt, job, offer, has } = start()
  l.apply({ gives: [{ from: { owner: A, resourceId: tok.resourceId }, amount: 800n, to: B }] })
  const pools = [400n, 300n].map((n, i) => {
    const [made] = l.apply(newPool(market.id, B)), pool = { at: made!, program: market.id }
    l.apply(openPool(pool, l.asset(pool.at, `share ${i}`), B, [{ resourceId: tok.resourceId, amount: n }, { resourceId: usd.resourceId, amount: n + 100n }]))
    return pool
  })
  const c = offer(C, 150n), before = has(C)
  l.now = 2_000n
  c()
  l.now = 3_000n
  // What the owner put in goes straight to the pools, and not from Carol
  const [first, second] = pools.map(p => trade(p, PoolBook.decode(l.state.said(p.at, BOOK_KEY)!), C, 0, 50n, 40n)) as [IntentPlan, IntentPlan]
  const settled = settleJob(jobAt, job(), C, pools.map(p => ({ to: p.at, amount: 50n })))
  const whole: IntentPlan = { asks: [...settled.asks!, ...first.asks!, ...second.asks!], gives: settled.gives!, wants: [...first.wants!, ...second.wants!] }
  // Whoever has nothing can't pay with what the pools are only about to give
  expect(l.outcome({ ...whole, gives: [{ from: { owner: C, resourceId: usd.resourceId }, amount: before[1]!, to: B }, ...whole.gives!] })).toBe('deal:too_little')
  l.apply(whole)
  const after = has(C)
  expect(after[0]).toBe(0n)
  expect(after[1]! - before[1]! + 150n).toBeGreaterThan(80n)
  expect(pools.map(p => l.balance(p.at, tok))).toEqual([450n, 350n])
  l.apply(endJob(jobAt, job(), A))
  expect(has(A)[1]).toBe(150n)
})

it('does not poison expired End with relies when job owner is an earlier-asked contract returning No', () => {
  const { l, tok, usd, bond, terms } = start()
  const silent = fresh()
  l.apply({ asks: [silent] })
  l.apply({ gives: [{ from: { owner: A, resourceId: tok.resourceId }, amount: 100n, to: silent.at }] })
  const [made] = l.apply(newJob(solvers.id, tell(silent.at, { agrees: { kind: 'deal' } }), terms))
  const jobAt = { at: made!, program: solvers.id }, job = () => SolverJob.decode(l.state.said(jobAt.at, JOB_KEY)!)
  // Advance past openEndMs (nobody offered -> job is over)
  l.now = terms.openEndMs
  // `silent` (the job owner) is asked earlier returning `Agrees::No`, while D calls `endJob` -> MUST succeed without `relies` poisoning
  const ending = endJob(jobAt, job(), D)
  l.apply({ asks: [tell(silent.at, {}), ...ending.asks!], signers: [D] })
  expect([l.balance(silent.at, tok), l.balance(jobAt.at, tok), l.balance(jobAt.at, usd), l.balance(jobAt.at, bond)]).toEqual([100n, 0n, 0n, 0n])
})
