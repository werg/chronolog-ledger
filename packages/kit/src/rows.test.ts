import { expect, it } from 'vitest'
import { toHex, type LaidRow } from '@chronolog-ledger/core'
import { idOf } from './intent.js'
import { forDays, laneIds, priceOf, sell, takeAcross, takeFrom, type LyingRow } from './rows.js'
import { TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), A = alice.principalId, B = bob.principalId

/** Alice has `n` apples up in lanes, at 5 for each begun 3, and Bob has the money for them. */
function shelf(n: bigint, lanes: number) {
  const l = new TestLedger([alice, bob]), apples = l.asset(alice, 'apples'), usd = l.asset(bob, 'usd')
  l.apply({ definitions: [apples.definition], takes: [{ from: { supply: apples.resourceId }, amount: n, to: A, by: A }], signers: [A] })
  l.apply({ definitions: [usd.definition], takes: [{ from: { supply: usd.resourceId }, amount: 10_000n, to: B, by: B }], signers: [B] })
  const laying = l.sign(sell({ from: A, sum: { resourceId: apples.resourceId, amount: n }, price: { resourceId: usd.resourceId, amount: 5n }, per: 3n, until: forDays(9), lanes }))
  l.submit(laying)
  const ids = laneIds(idOf(laying), 0, lanes)
  const there = (): LyingRow[] => ids.flatMap(rowId => { const row: LaidRow | null = l.state.lying(rowId); return row ? [{ rowId, row }] : [] })
  const has = (who: Uint8Array, what: Uint8Array) => l.state.askBook(l.rules, [{ kind: 'balance', owner: who, resourceId: what }])[0]
  return { l, there, apples: () => has(B, apples.resourceId), paid: () => has(A, usd.resourceId) }
}

it('lays an offer in 64 lanes, and sells out of one of them', () => {
  const s = shelf(1_000n, 64), lanes = s.there()
  expect(lanes).toHaveLength(64)
  expect(lanes.reduce((n, x) => n + x.row.amount, 0n)).toBe(1_000n)
  // The one that the draw says, among those that have enough
  const asked: number[] = [], plan = takeAcross(lanes, 6n, B, undefined, n => { asked.push(n); return 7 })
  expect(asked).toEqual([64])
  s.l.apply({ ...plan, signers: [B] })
  expect([s.apples(), s.paid()]).toEqual([6n, 10n])
  expect(s.there().map(x => x.row.amount).filter((n, i) => n !== lanes[i]!.row.amount)).toEqual([lanes[7]!.row.amount - 6n])
})
it('goes through as few lanes as it has to, for the price of one row', () => {
  const s = shelf(30n, 4), lanes = s.there(), whole = { ...lanes[0]!, row: { ...lanes[0]!.row, amount: 30n } }
  expect(lanes.map(x => x.row.amount)).toEqual([9n, 9n, 6n, 6n])
  const plan = takeAcross(lanes, 20n, B)
  // Two that are full, what is still wanted, and one payment
  expect(plan.takes!.map(t => t.amount)).toEqual([9n, 9n, 2n, priceOf(whole.row, 20n)])
  s.l.apply({ ...plan, signers: [B] })
  expect([s.apples(), s.paid(), s.there().map(x => x.row.amount)]).toEqual([20n, 35n, [4n, 6n]])
  // All that is left, and then nothing is
  s.l.apply({ ...takeAcross(s.there(), 10n, B), signers: [B] })
  expect([s.apples(), s.there()]).toEqual([30n, []])
})
it('has no effect where somebody was quicker in one lane, unless each is an entry of its own', () => {
  const s = shelf(30n, 4), seen = s.there(), late = takeAcross(seen, 20n, B)
  s.l.apply({ ...takeFrom(seen[0]!, 9n, B), signers: [B] })
  const before = s.there().map(x => toHex(x.rowId))
  expect(() => s.l.apply({ ...late, signers: [B] })).toThrow(/row:absent/)
  expect(s.there().map(x => toHex(x.rowId))).toEqual(before)
  const one = seen.slice(0, 2).map(x => { try { s.l.apply({ ...takeFrom(x, 9n, B), signers: [B] }); return true } catch { return false } })
  expect([one, s.apples()]).toEqual([[false, true], 18n])
})
it('takes nothing for one offer that is several, and no more than there is', () => {
  const s = shelf(30n, 4), lanes = s.there(), other = { ...lanes[1]!, row: { ...lanes[1]!.row, owner: B } }
  expect(() => takeAcross(lanes, 31n, B)).toThrow('there is less')
  expect(() => takeAcross([lanes[0]!, other], 1n, B)).toThrow('not the lanes of one offer')
  expect(() => takeAcross([], 1n, B)).toThrow('not the lanes of one offer')
  expect(() => takeAcross(lanes, 0n, B)).toThrow('amount')
})
