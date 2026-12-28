import { compareBytes } from '@chronolog-ledger/core'
import { expect, it } from 'vitest'
import { acting, group, newAccount, pay, rules } from '@chronolog-ledger/kit'
import { program, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import { declareProgram } from '@chronolog-ledger/ledger-program/world'
import { dealWithFund, FUND_KEY, FundTerms, keepsLaw, letTrade, newFund, putIntoFund, putUnder, stopStrategy, withdrawFromFund, type FundLaw } from './fund.js'
import { provedStrategy } from './strategies.js'

type Person = ReturnType<typeof testSigner>
const people = ['alice', 'bob', 'carol', 'dave'].map(testSigner) as [Person, Person, Person, Person], [alice, bob, carol] = people
const A = alice.principalId, B = bob.principalId, C = carol.principalId
/** Buys corn for 10 ku, never has more than 40, and sells it for 13. The law: at most 10, at least 12. */
const strategy = provedStrategy('strategy'), other = provedStrategy('heap_terms'), S = strategy.module, account = program('account'), fund = program('fund')
await Promise.all([strategy, other].map(it => declareProgram(it.bytes)))
const [NO_DEAL, TOO_LITTLE, NOT_YOURS, NOT_THERE, NOT_CHECKED] = [3, 4, 5, 6, 7].map(n => `no:${n}`) as [string, string, string, string, string]

function start(has = 500n, owner = A, law: FundLaw | null = null) {
  const l0 = new TestLedger(people), ku = l0.asset(alice, 'ku'), corn = l0.asset(alice, 'corn')
  const l = new TestLedger(people, { assets: [ku, corn], accounts: [{ owner: A, resourceId: ku.resourceId, amount: 1_000n }, { owner: B, resourceId: corn.resourceId, amount: 100n }, { owner: B, resourceId: ku.resourceId, amount: 1_000n }] })
  const terms: FundTerms = { of: [ku.resourceId, corn.resourceId], law, owner }, begins = newFund(fund.id, terms, A), [made] = l.apply(begins), at = { at: made!, program: fund.id }
  l.apply(putIntoFund(at, terms, A, 0, has))
  if (!law && owner === A) l.apply(letTrade(at, { signers: [A] }, S))
  return { l, ku, corn, terms, at, begins, held: (who: Uint8Array) => [l.balance(who, ku), l.balance(who, corn)] }
}

it('trades by its strategy, and pays whoever brings something', () => {
  const { l, terms, at, held } = start(), deal = (side: 0 | 1, brings: bigint, least: bigint) => dealWithFund(at, terms, S, B, side, brings, least)
  l.apply(deal(1, 30n, 300n))
  expect([held(B), held(at.at)]).toEqual([[1_300n, 70n], [200n, 30n]])
  // It never has more than 40
  expect(l.outcome(deal(1, 11n, 1n))).toBe(NO_DEAL)
  l.apply(deal(0, 26n, 2n))
  expect([held(B), held(at.at)]).toEqual([[1_274n, 72n], [226n, 28n]])
  expect(l.outcome(deal(0, 12n, 0n))).toBe(NO_DEAL)
  expect(l.outcome(deal(0, 26n, 3n))).toBe(TOO_LITTLE)
})
it('never pays what it doesn\'t have, and only its owner takes anything out', () => {
  const { l, terms, at, begins, held } = start(50n)
  expect(l.outcome(dealWithFund(at, terms, S, B, 1, 6n, 1n))).toBe(NOT_THERE)
  expect(l.outcome(withdrawFromFund(at, terms, { signers: [B] }, 0, 10n, B))).toBe(NOT_YOURS)
  expect(l.outcome(withdrawFromFund(at, terms, { signers: [A] }, 0, 51n, A))).toBe(NOT_THERE)
  l.apply(withdrawFromFund(at, terms, { signers: [A] }, 0, 10n, C))
  expect([held(C), held(at.at)]).toEqual([[10n, 0n], [40n, 0n]])
  // Nobody sets the fund up anew, and nobody else could have set it up for themselves: its id says what it began with
  expect(l.outcome(begins)).toBe('program:begun')
  const theirs = newFund(fund.id, { ...terms, owner: B }, B)
  expect(l.outcome({ ...theirs, asks: [{ ...theirs.asks![0]!, at: at.at }] })).toBe('ask:malformed')
})
it('has an account as its owner, whose members decide', () => {
  const { l, ku, corn } = start(), [board] = l.apply({ asks: [newAccount(account.id, rules(group(2, A, C)))], signers: [A] }), boardAt = { at: board!, program: account.id }
  const terms: FundTerms = { of: [ku.resourceId, corn.resourceId], law: null, owner: board! }, [made] = l.apply(newFund(fund.id, terms, A)), at = { at: made!, program: fund.id }
  // Money that somebody sent is the fund's to trade with once it is asked to count it, and no more than lies there
  l.apply(pay({ from: A, to: at.at, resourceId: ku.resourceId, amount: 100n }))
  expect([l.outcome(putIntoFund(at, terms, null, 0, 101n)), l.outcome(putIntoFund(at, terms, null, 0, 100n))]).toEqual(['deal:not_kept', 'accepted'])
  l.apply(putIntoFund(at, terms, null, 0, 100n))
  expect(l.outcome(withdrawFromFund(at, terms, { signers: [A, C] }, 0, 10n, C))).toBe(NOT_YOURS)
  expect(l.outcome(withdrawFromFund(at, terms, { accounts: [acting(boardAt, { signers: [A] })] }, 0, 10n, C))).toBe('no:3')
  l.apply(withdrawFromFund(at, terms, { accounts: [acting(boardAt, { signers: [A, C] })] }, 0, 10n, C))
  expect(l.balance(carol, ku)).toBe(10n)
  expect(FundTerms.decode(l.state.said(at.at, FUND_KEY)!)).toEqual(terms)
})
it('lets only a strategy trade that enough checkers found to keep its law, and stops one for good that they find to break it', () => {
  // The law and the verdicts are real: Chronolog Rattle's checker gave them for these very programs
  const checkers = people.slice(1).sort((a, b) => compareBytes(a.principalId, b.principalId)), law: FundLaw = { law: strategy.law, liars: 1, checkers: checkers.map(c => c.principalId) }
  const { l, terms, at } = start(500n, A, law), deal = (program = S) => dealWithFund(at, terms, program, B, 1, 2n, 0n), two = checkers.slice(0, 2), mine = { signers: [A] }
  const trades = (it: typeof strategy, who = two, begins = true, under = it.law) => letTrade(at, mine, it.module, { begins, word: keepsLaw(l.ref, under, it, who) })
  expect(other.law).toEqual(strategy.law)
  // Nobody's word but that of so many counts, whatever the owner says, and only about this program and this law
  expect(l.outcome(letTrade(at, mine, S))).toBe(NOT_CHECKED)
  expect(l.outcome(trades(strategy, checkers.slice(0, 1)))).toBe(NOT_CHECKED)
  expect(l.outcome(trades(strategy, [checkers[0]!, alice].sort((a, b) => compareBytes(a.principalId, b.principalId))))).toBe(NOT_CHECKED)
  expect(l.outcome(letTrade(at, mine, S, { word: keepsLaw(l.ref, law.law, other, two) }))).toBe(NOT_CHECKED)
  expect(l.outcome(trades(strategy, two, true, C))).toBe(NOT_CHECKED)
  expect(l.outcome({ ...letTrade(at, { signers: [B] }, S, { word: keepsLaw(l.ref, law.law, strategy, two) }) })).toBe(NOT_YOURS)
  l.apply(trades(strategy))
  l.apply(deal())
  expect(l.outcome(deal(other.module))).toBe(NO_DEAL)
  l.apply(trades(other))
  l.apply(deal(other.module))
  expect(l.outcome(deal())).toBe(NO_DEAL)

  const stop = (program: Uint8Array, who: readonly Person[]) => stopStrategy(at, l.ref, law.law, program, who, B)
  expect(l.outcome(stop(other.module, checkers.slice(0, 1)))).toBe(NOT_CHECKED)
  l.apply(stop(other.module, checkers.slice(1)))
  expect(l.outcome(deal(other.module))).toBe(NO_DEAL)
  expect(l.outcome(trades(other, two, false))).toBe(NOT_CHECKED)
  // The owner needs no strategy to get the money out, and takes another one that trades again
  l.apply(withdrawFromFund(at, terms, mine, 0, 1n, A))
  l.apply(trades(strategy, two, false))
  l.apply(deal())

  // Another law: nothing trades until a strategy is found to keep that one
  const wider = { ...law, law: C }
  expect(l.outcome(putUnder(at, { signers: [B] }, wider))).toBe(NOT_YOURS)
  expect(l.outcome(putUnder(at, mine, { ...wider, liars: 3 }))).toBe('no:2')
  l.apply(putUnder(at, mine, wider))
  expect(l.outcome(deal())).toBe(NO_DEAL)
  expect(l.outcome(trades(strategy, two, false))).toBe(NOT_CHECKED)
  l.apply(trades(strategy, two, false, C))
  l.apply(deal())
})
