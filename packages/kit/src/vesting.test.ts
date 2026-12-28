import { expect, it } from 'vitest'
import { acting, byRight, decide, group, newAccount, right, rules } from './account.js'
import { pay } from './accounts.js'
import { program, TestLedger, testSigner } from './testing.js'
import { asAPrice } from './payouts.fixture.js'
import { cancelVesting, claimVested, unvestedAt, vest, Vesting, VESTING_KEY, VestingTerms } from './vesting.js'

const [alice, bob, carol] = ['alice', 'bob', 'carol'].map(testSigner) as [ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>]
const A = alice.principalId, B = bob.principalId, C = carol.principalId, vesting = program('vesting'), account = program('account')
const NOTHING = 'no:3', NOT_YOURS = 'no:4'
function start(more: Partial<VestingTerms> = {}, amount = 1_000n) {
  const l = new TestLedger([alice, bob, carol]), usd = l.asset(alice, 'usd'), s = new TestLedger([alice, bob, carol], { assets: [usd], accounts: [{ owner: A, resourceId: usd.resourceId, amount: 3n * amount }] })
  const terms: VestingTerms = { beneficiary: B, canceller: A, resourceId: usd.resourceId, total: amount, startMs: 2_000n, cliffMs: 4_000n, endMs: 12_000n, ...more }, [thing] = s.apply(vest(vesting.id, A, terms))
  return { l: s, usd, terms, at: { thing: thing!, program: vesting.id } }
}

it('pays what has become theirs, whoever asks, and all of it at the end', () => {
  const { l, usd, terms, at } = start(), has = () => l.balance(bob, usd)
  l.now = 3_999n
  expect(l.outcome(claimVested(at, terms, B))).toBe(NOTHING)
  l.now = 4_000n
  // Anybody may send it, and it is theirs: no price of anything
  expect(asAPrice(l, claimVested(at, terms, C), bob, usd.resourceId)).toEqual(['accepted', 'row:underpaid'])
  l.apply(claimVested(at, terms, C))
  expect(has()).toBe(200n)
  expect(l.outcome(claimVested(at, terms, B))).toBe(NOTHING)
  // What comes in beside is theirs at once, and no more than what really is beside what was locked
  l.apply(pay({ from: A, to: at.thing, resourceId: usd.resourceId, amount: 7n }))
  l.now = 4_019n
  expect(l.outcome(claimVested(at, terms, B, 8n))).toBe('deal:not_kept')
  l.apply(claimVested(at, terms, B, 7n))
  expect([has(), 1_000n - unvestedAt(terms, l.now)]).toEqual([208n, 201n])
  l.now = 12_000n
  l.apply(claimVested(at, terms, B))
  expect([has(), l.balance(at.thing, usd)]).toEqual([1_007n, 0n])
})
it('is stopped by its canceller alone, once, and leaves what had vested', () => {
  const { l, usd, terms, at } = start()
  l.now = 7_000n
  expect(l.outcome(cancelVesting(at, terms, { signers: [B] }))).toBe(NOT_YOURS)
  l.apply(cancelVesting(at, terms, { signers: [A] }))
  expect([l.balance(alice, usd), l.balance(at.thing, usd)]).toEqual([2_500n, 500n])
  expect(l.outcome(cancelVesting(at, terms, { signers: [A] }))).toBe(NOT_YOURS)
  l.apply(claimVested(at, terms, B))
  expect(l.balance(bob, usd)).toBe(500n)
  expect(Vesting.decode(l.state.said(at.thing, VESTING_KEY)!)).toMatchObject({ paid: 500n, terms: { total: 500n, canceller: null } })
})
it('is stopped by an account when its members agree, and not by somebody who has a right there', () => {
  const l0 = start(), [board] = l0.l.apply({ asks: [newAccount(account.id, rules(group(2, A, C)))], signers: [A] }), boardAt = { thing: board!, program: account.id }
  const { l, usd } = l0, terms = { ...l0.terms, canceller: board! }, [thing] = l.apply(vest(vesting.id, A, terms)), at = { thing: thing!, program: vesting.id }, spend = new Uint8Array(32).fill(1)
  l.now = 7_000n
  expect(l.outcome(cancelVesting(at, terms, { signers: [A, C] }))).toBe(NOT_YOURS)
  expect(l.outcome(cancelVesting(at, terms, { accounts: [acting(boardAt, { signers: [A] })] }))).toBe('no:3')
  l.apply(decide(boardAt, { signers: [A, C] }, { rights: [right(spend, usd.resourceId, B)] }))
  // The account is asked, but what somebody does there by a right is not its word
  expect(l.outcome(cancelVesting(at, terms, { accounts: [byRight(boardAt, { signers: [B] }, usd.resourceId, spend)] }))).toBe('word:not_agreed')
  l.apply(cancelVesting(at, terms, { accounts: [acting(boardAt, { signers: [A, C] })] }))
  expect(l.balance(board!, usd)).toBe(500n)
})
it('has room for any amount, and refuses terms that make no sense', () => {
  const most = (1n << 126n) - 1n, { l, usd, terms, at } = start({ endMs: 12_003n }, most)
  l.now = 9_999n
  l.apply(claimVested(at, terms, B))
  expect(l.balance(bob, usd)).toBe(most * 7_999n / 10_003n)
  for (const bad of [{ cliffMs: 1_999n }, { cliffMs: 12_004n }]) expect(l.outcome(vest(vesting.id, A, { ...terms, ...bad }))).toBe('no:2')
})
