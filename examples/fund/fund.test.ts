import { compareBytes, onceId } from '@chronolog-ledger/core'
import { expect, it } from 'vitest'
import { acting, admitLawModule, checkAndPrepareLawClaim, convictLawModule, group, lawsSpecHash, newAccount, pay, rules, signLawRefutation, wayOut } from '@chronolog-ledger/kit'
import { program, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import { changeStrategy, dealWithFund, FUND_KEY, FundTerms, newFund, withdrawFromFund } from './fund.js'
import { provedFund } from './strategies.js'

const [alice, bob, carol, dave] = ['alice', 'bob', 'carol', 'dave'].map(testSigner) as [ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>]
const A = alice.principalId, B = bob.principalId, C = carol.principalId
/** Buys corn for 10 ku, never has more than 40, and sells it for 13. The law: at most 10, at least 12. */
const strategy = provedFund('strategy'), account = program('account'), exit = program('fund_exit')
const [NO_DEAL, TOO_LITTLE, NOT_YOURS, NOT_THERE] = [3, 4, 5, 6].map(n => `ask:no(${n})`) as [string, string, string, string]

function start(has = 500n, owner = A) {
  const l0 = new TestLedger([alice, bob, carol, dave]), ku = l0.asset(alice, 'ku'), corn = l0.asset(alice, 'corn')
  const l = new TestLedger([alice, bob, carol, dave], { programs: [strategy.bytes, account.bytes, exit.bytes], assets: [ku, corn], accounts: [{ owner: A, resourceId: ku.resourceId, amount: 1_000n }, { owner: B, resourceId: corn.resourceId, amount: 100n }, { owner: B, resourceId: ku.resourceId, amount: 1_000n }] })
  const terms: FundTerms = { of: [ku.resourceId, corn.resourceId], owner }, [thing] = l.apply(newFund(strategy.id, null, terms, A)), at = { thing: thing!, program: strategy.id }
  l.apply(pay({ from: A, to: at.thing, resourceId: ku.resourceId, amount: has }))
  return { l, ku, corn, terms, at, held: (who: Uint8Array) => [l.balance(who, ku), l.balance(who, corn)] }
}

it('trades by its strategy, and pays whoever brings something', () => {
  const { l, terms, at, held } = start()
  l.apply(dealWithFund(at, null, terms, B, 1, 30n, 300n))
  expect([held(B), held(at.thing)]).toEqual([[1_300n, 70n], [200n, 30n]])
  // It never has more than 40
  expect(l.outcome(dealWithFund(at, null, terms, B, 1, 11n, 1n))).toBe(NO_DEAL)
  l.apply(dealWithFund(at, null, terms, B, 0, 26n, 2n))
  expect([held(B), held(at.thing)]).toEqual([[1_274n, 72n], [226n, 28n]])
  expect(l.outcome(dealWithFund(at, null, terms, B, 0, 12n, 0n))).toBe(NO_DEAL)
  expect(l.outcome(dealWithFund(at, null, terms, B, 0, 26n, 3n))).toBe(TOO_LITTLE)
})
it('never pays what it doesn\'t have, and only its owner takes anything out', () => {
  const { l, terms, at, held } = start(50n)
  expect(l.outcome(dealWithFund(at, null, terms, B, 1, 6n, 1n))).toBe(NOT_THERE)
  expect(l.outcome(withdrawFromFund(at, null, terms, { signers: [B] }, 0, 10n, B))).toBe(NOT_YOURS)
  expect(l.outcome(withdrawFromFund(at, null, terms, { signers: [A] }, 0, 51n, A))).toBe(NOT_THERE)
  l.apply(withdrawFromFund(at, null, terms, { signers: [A] }, 0, 10n, C))
  expect([held(C), held(at.thing)]).toEqual([[10n, 0n], [40n, 0n]])
  expect(l.outcome({ ...newFund(strategy.id, null, terms, A), asks: [{ ...newFund(strategy.id, null, terms, A).asks![0]!, thing: at.thing }] })).toBe('ask:no(2)')
})
it('has an account as its owner, whose members decide', () => {
  const { l, ku, corn } = start(), [board] = l.apply({ asks: [newAccount(account.id, rules(group(2, A, C)))], signers: [A] }), boardAt = { thing: board!, program: account.id }
  const terms: FundTerms = { of: [ku.resourceId, corn.resourceId], owner: board! }, [thing] = l.apply(newFund(strategy.id, null, terms, A)), at = { thing: thing!, program: strategy.id }
  l.apply(pay({ from: A, to: at.thing, resourceId: ku.resourceId, amount: 100n }))
  expect(l.outcome(withdrawFromFund(at, null, terms, { signers: [A, C] }, 0, 10n, C))).toBe(NOT_YOURS)
  expect(l.outcome(withdrawFromFund(at, null, terms, { accounts: [acting(boardAt, { signers: [A] })] }, 0, 10n, C))).toBe('ask:no(3)')
  l.apply(withdrawFromFund(at, null, terms, { accounts: [acting(boardAt, { signers: [A, C] })] }, 0, 10n, C))
  expect(l.balance(carol, ku)).toBe(10n)
  expect(FundTerms.decode(l.state.said(at.thing, FUND_KEY)!)).toEqual(terms)
})
it('lets only a strategy trade that enough checkers have admitted under its law, and stops one that they convict', async () => {
  const checkers = [bob, carol, dave].sort((a, b) => compareBytes(a.principalId, b.principalId)), other = provedFund('heap_terms')
  // The law and the verdicts are real: Chronolog Rattle's checker gave them for these very contracts
  const laws = lawsSpecHash(strategy.law), { ku, corn, l: l0 } = start(), terms: FundTerms = { of: [ku.resourceId, corn.resourceId], owner: A }
  expect(lawsSpecHash(other.law)).toEqual(laws)
  const l = new TestLedger(l0.signers, l0.start.from)
  l.programs = 'open'
  l.admission = { liars: 1, checkers: checkers.map(c => c.principalId) }
  const once = (n: number) => ({ id: onceId(null, new Uint8Array(28).fill(n)) })
  const admit = async ({ id: module, law, verdict }: typeof strategy) => {
    const bundle = { laws: lawsSpecHash(law), module, proof: verdict.proof }
    const two = await Promise.all(checkers.slice(0, 2).map(c => checkAndPrepareLawClaim(l.ref, c, law, bundle, () => verdict)))
    const claims = two.map(r => { if (r.verdict !== 'passed') throw new Error(r.reason); l.apply(r.commitPlan); return r.claim })
    l.apply(admitLawModule(bundle, claims, { submitter: A }))
  }
  expect(l.outcome(newFund(strategy.id, laws, terms, A))).toBe('program:not_admitted')
  await admit(strategy)
  const [thing] = l.apply(newFund(strategy.id, laws, terms, A)), at = { thing: thing!, program: strategy.id }
  l.apply(pay({ from: A, to: at.thing, resourceId: ku.resourceId, amount: 500n }))
  l.apply(dealWithFund(at, laws, terms, B, 1, 3n, 30n))
  // Nobody leaves the law out, and no other strategy comes in without having been checked, whatever the owner says
  expect(l.outcome(dealWithFund(at, null, terms, B, 1, 3n, 30n))).toBe('ask:other_laws')
  expect(l.outcome(changeStrategy(at, laws, { signers: [A] }, other))).toBe('program:not_admitted')
  await admit(other)
  expect(l.outcome(changeStrategy(at, laws, { signers: [B] }, other))).toBe(NOT_YOURS)
  l.apply(changeStrategy(at, laws, { signers: [A] }, other))
  const now = { thing: at.thing, program: other.id }
  l.apply(dealWithFund(now, laws, terms, B, 1, 2n, 0n))
  l.apply(convictLawModule({ laws, module: other.id }, signLawRefutation(l.ref, checkers.slice(1), { laws, module: other.id, proof: other.verdict.proof, reason: 'status 1' }), { submitter: A, once: once(9) }))
  expect(l.outcome(dealWithFund(now, laws, terms, B, 1, 2n, 0n))).toBe('program:convicted')
  // Nor does the owner get anything out through it. The way out that the law has named from the beginning answers for the fund, and does all but trade
  expect(l.outcome(withdrawFromFund(now, laws, terms, { signers: [A] }, 0, 1n, A))).toBe('program:convicted')
  const out = wayOut(other.law, now)
  expect(l.outcome(dealWithFund(out, laws, terms, B, 1, 2n, 0n))).toBe(NO_DEAL)
  expect(l.outcome(withdrawFromFund(out, laws, terms, { signers: [B] }, 0, 1n, B))).toBe(NOT_YOURS)
  l.apply(withdrawFromFund(out, laws, terms, { signers: [A] }, 0, 1n, A))
  // Nobody can put in another in its place, not even one that was let in under the same law
  expect(l.outcome(dealWithFund({ ...out, program: strategy.id }, laws, terms, B, 1, 2n, 0n))).toBe('ask:malformed')
  // Another strategy, and it trades again. While nothing is convicted there is no way round it
  l.apply(changeStrategy(out, laws, { signers: [A] }, strategy))
  l.apply(dealWithFund(at, laws, terms, B, 1, 2n, 0n))
  expect(l.outcome(withdrawFromFund(out, laws, terms, { signers: [A] }, 0, 1n, A))).toBe('ask:other_program')
  expect(l.outcome(withdrawFromFund(wayOut(strategy.law, at), laws, terms, { signers: [A] }, 0, 1n, A))).toBe('program:not_convicted')

  // Other laws: the same promise with more fuel for the check, so the same runs pass. The strategy has to be let in under these too, and the owner has to say so
  const wider = { ...strategy.law, maxFuel: strategy.law.maxFuel * 2n }, next = lawsSpecHash(wider), over = (from: typeof at, by = A) => changeStrategy(from, laws, { signers: [by] }, strategy, next)
  expect(l.outcome(over(at))).toBe('program:not_admitted')
  await admit({ ...strategy, law: wider })
  expect(l.outcome(over(at, B))).toBe(NOT_YOURS)
  // The entry has to name them beside the wish, and nobody names some without need
  const [asking] = over(at).asks!
  expect(l.outcome({ ...over(at), asks: [{ ...asking!, nextLaws: null }] })).toBe('ask:beyond')
  expect(l.outcome({ ...over(at), asks: [{ ...asking!, nextLaws: laws }] })).toBe('ask:malformed')
  l.apply(over(at))
  expect(l.outcome(dealWithFund(at, laws, terms, B, 1, 1n, 0n))).toBe('ask:other_laws')
  l.apply(dealWithFund(at, next, terms, B, 1, 1n, 0n))
  // From there the way out leads on too, once the strategy is convicted under the new laws
  l.apply(convictLawModule({ laws: next, module: strategy.id }, signLawRefutation(l.ref, checkers.slice(1), { laws: next, module: strategy.id, proof: strategy.verdict.proof, reason: 'status 1' }), { submitter: A, once: once(10) }))
  l.apply(changeStrategy(wayOut(wider, at), next, { signers: [A] }, strategy, laws))
  l.apply(dealWithFund(at, laws, terms, B, 1, 1n, 0n))
})
