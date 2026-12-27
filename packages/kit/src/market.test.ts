import { sha256, utf8 } from '@chronolog-ledger/core'
import { beforeEach, expect, it } from 'vitest'
import type { Asset } from './assets.js'
import type { IntentPlan, Thing } from './intent.js'
import { BOOK_KEY, carryProgram, collect, endSay, isReady, keepSay, leavePool, newPool, openPool, PoolBook, PoolTicket, proposeProgram, stopAsNamed, stopTrading, ticketKey, trade, type PoolLimit } from './market.js'
import { pay } from './accounts.js'
import { program, TestLedger, testSigner } from './testing.js'

const [alice, bob, carol, dan] = ['alice', 'bob', 'carol', 'dan'].map(testSigner) as [ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>]
const A = alice.principalId, B = bob.principalId, C = carol.principalId, D = dan.principalId, DAY = 86_400_000n, name = (s: string) => sha256(utf8(s)), market = program('market')
const LIMIT: PoolLimit = { days: 10, oneIn: 10, holdMs: 30n * DAY, stopMs: 3n * DAY, stopper: D, changer: null, noticeMs: 14n * DAY }
const STOPPED = 'ask:no(5)', NO_SAY = 'ask:no(6)', NOT_YET = 'ask:no(7)', NOT_YOURS = 'ask:no(8)', MALFORMED = 'ask:no(2)'

let l: TestLedger, usd: Asset, art: Asset, share: Asset, pool: Thing
const book = () => PoolBook.decode(l.state.said(pool.thing, BOOK_KEY)!)
const waits = (ticket: Uint8Array) => { const row = l.state.said(pool.thing, ticketKey(ticket)); return row ? PoolTicket.decode(row) : null }
const has = (who: Uint8Array) => [l.balance(who, usd), l.balance(who, art)]
/** Collects it, and sees that the kit knew beforehand whether that works. */
const fetches = (ticket: Uint8Array): IntentPlan => {
  const plan = collect(pool, book(), ticket, waits(ticket)!, D)
  expect(isReady(book(), waits(ticket)!, l.now / DAY)).toBe(l.outcome(plan) === 'accepted')
  return plan
}
const put = (limit: PoolLimit | null) => openPool(pool, share, A, [{ resourceId: usd.resourceId, amount: 1_000n }, { resourceId: art.resourceId, amount: 2_000n }], limit)
/** Alice puts in 1,000 of one and 2,000 of the other. Of the 1,000 shares Bob gets 300 and Carol 100. */
beforeEach(() => {
  const first = new TestLedger([alice, bob, carol, dan])
  usd = first.asset(alice, 'usd'); art = first.asset(alice, 'art')
  const accounts = [A, B].flatMap(owner => [usd, art].map(({ resourceId }) => ({ owner, resourceId, amount: 10_000n })))
  l = new TestLedger([alice, bob, carol, dan], { programs: [market.bytes], assets: [usd, art], accounts })
  l.now = 100n * DAY
  const [thing] = l.apply(newPool(market.id, A))
  pool = { thing: thing!, program: market.id }
  share = l.asset(pool.thing, 'share')
})
const open = (limit: PoolLimit | null = LIMIT) => {
  l.apply(put(limit))
  for (const [to, amount] of [[B, 300n], [C, 100n]] as const) l.apply(pay({ from: A, to, resourceId: share.resourceId, amount }))
}

it('lets a tenth go each day, in the order in which people said that they leave', () => {
  open()
  const [first, second] = [name('first'), name('second')], before = has(B)
  // A tenth is through at once: 100 of 300, and none of the 600. It is one place for each asset, so nothing is paid before all of one is through
  l.apply(leavePool(pool, book(), B, 300n, first))
  l.apply(leavePool(pool, book(), A, 600n, second))
  expect(waits(first)).toMatchObject({ day: 110n, gets: [300n, 600n] })
  expect(l.outcome(fetches(first))).toBe(NOT_YET)
  l.now += DAY
  expect(l.outcome(fetches(first))).toBe(NOT_YET)
  l.now += DAY
  expect(l.outcome(fetches(second))).toBe(NOT_YET)
  l.apply(fetches(first))
  expect([has(B), waits(first)]).toEqual([[before[0]! + 300n, before[1]! + 600n], null])
  // Whoever comes later, and with whatever, takes nothing from her turn: 900 are through on the ninth day
  l.now += 5n * DAY
  l.apply(leavePool(pool, book(), C, 50n, name('third')))
  expect(l.outcome(fetches(second))).toBe(NOT_YET)
  l.now += 3n * DAY
  l.apply(fetches(second))
  expect(waits(second)).toBeNull()
  expect(l.outcome(leavePool(pool, book(), C, 50n, name('fourth')))).toBe('accepted')
})

it('pays at once what is within the part of the day, and counts what came in and went out by trades', () => {
  open()
  l.apply(leavePool(pool, book(), C, 100n, name('small')))
  expect([has(C), waits(name('small'))]).toEqual([[100n, 200n], null])
  l.apply(trade(pool, book(), B, 0, 900n, 1n))
  const line = (i: number) => book().limit!.lines[i]!
  expect([line(0).within, line(0).most[100 % 11], line(1).within]).toEqual([1_800n, 1_800n, book().has[1]])
  // What came in today counts for the next day's part, and for the ten after it
  l.now += DAY
  l.apply(leavePool(pool, book(), B, 90n, name('b')))
  expect(waits(name('b'))).toBeNull()
  expect(line(0).left).toBe(180n - 180n)
  // The state holds what the pool's own account does
  expect([l.balance(pool.thing, usd), l.balance(pool.thing, art)]).toEqual([line(0).within, line(1).within])
})

it('never trades away what somebody waits for', () => {
  open()
  l.apply(leavePool(pool, book(), A, 600n, name('a')))
  expect(book().has).toEqual([400n, 800n])
  l.apply(trade(pool, book(), B, 0, 9_000n, 1n))
  const [, art] = book().limit!.lines
  expect(art!.within - (art!.announced - art!.through)).toBe(book().has[1])
  l.now += 10n * DAY
  l.apply(fetches(name('a')))
  expect([l.balance(pool.thing, usd), l.balance(pool.thing, { resourceId: book().of[1]! } as Asset)]).toEqual(book().has)
})

it('is stopped by whoever has laid down a tenth of the shares for a month, and nobody is kept in', () => {
  open()
  l.apply(keepSay(pool, book(), C, 100n))
  l.apply(keepSay(pool, book(), B, 90n))
  const buys = () => l.outcome(trade(pool, book(), B, 0, 100n, 1n))
  expect([l.outcome(stopTrading(pool, [C])), l.outcome(stopTrading(pool, [A]))]).toEqual([NO_SAY, NO_SAY])
  l.now += 30n * DAY
  // Fewer than a tenth is not enough, and each counts once
  expect([l.outcome(stopTrading(pool, [B])), buys()]).toEqual([NO_SAY, 'accepted'])
  l.apply(stopTrading(pool, [C]))
  expect([buys(), l.outcome(stopTrading(pool, [C])), l.outcome(leavePool(pool, book(), A, 10n, name('out')))]).toEqual([STOPPED, NO_SAY, 'accepted'])
  l.now += 3n * DAY
  expect([buys(), l.outcome(stopTrading(pool, [C]))]).toEqual(['accepted', NO_SAY])
  // Taking them back and laying them down again starts the month anew
  l.apply(endSay(pool, book(), C))
  expect(l.balance(C, share)).toBe(100n)
  l.apply(keepSay(pool, book(), C, 100n))
  l.now += 29n * DAY
  expect(l.outcome(stopTrading(pool, [C]))).toBe(NO_SAY)
  l.now += DAY
  expect(l.outcome(stopTrading(pool, [B, C]))).toBe('accepted')
})

it('is stopped by whoever is named, as seldom', () => {
  open()
  expect(l.outcome(stopAsNamed(pool, C))).toBe(NO_SAY)
  l.apply(stopAsNamed(pool, D))
  expect([l.outcome(trade(pool, book(), B, 0, 100n, 1n)), l.outcome(stopAsNamed(pool, D))]).toEqual([STOPPED, NO_SAY])
  l.now += 30n * DAY
  expect(l.outcome(stopAsNamed(pool, D))).toBe('accepted')
})

it('gets another program only after everybody could leave, and all who did have what is theirs', () => {
  l.programs = 'open'
  open({ ...LIMIT, changer: C })
  const other = program('vesting').id, out = name('out'), carries = () => l.outcome(carryProgram(pool, A, program('vesting').bytes)), now = () => l.state.said(pool.thing, new Uint8Array())
  expect([l.outcome(proposeProgram(pool, D, other)), carries()]).toEqual([NOT_YOURS, MALFORMED])
  l.apply(proposeProgram(pool, C, other))
  expect(book().limit!.next).toEqual({ dueMs: l.now + 25n * DAY, program: other })
  l.now += 25n * DAY - 1n
  expect(carries()).toBe(NOT_YET)
  // Somebody leaves at the last moment: it waits until they have all of it, and then anybody carries it out
  l.apply(leavePool(pool, book(), B, 300n, out))
  l.now += 5n * DAY
  expect(carries()).toBe(NOT_YET)
  l.apply(fetches(out))
  l.apply(stopAsNamed(pool, D))
  expect(carries()).toBe(STOPPED)
  l.now += 3n * DAY
  l.apply(carryProgram(pool, A, program('vesting').bytes))
  expect(now()).toEqual(other)
})

it('keeps its program if that is taken back, or if nobody may change it', () => {
  l.programs = 'open'
  open({ ...LIMIT, changer: C })
  l.apply(proposeProgram(pool, C, program('vesting').id))
  l.apply(proposeProgram(pool, C, null))
  l.now += 60n * DAY
  expect([book().limit!.next, l.outcome(carryProgram(pool, C, program('vesting').bytes))]).toEqual([null, MALFORMED])
})

it('has no limit unless its first owner wants one, and none that makes no sense', () => {
  const odd: Partial<PoolLimit>[] = [{ days: 0 }, { days: 31 }, { stopMs: 0n }, { holdMs: LIMIT.stopMs }, { changer: D, noticeMs: 0n }]
  expect(odd.map(more => l.outcome(put({ ...LIMIT, ...more })))).toEqual(odd.map(() => MALFORMED))
  open(null)
  l.apply(leavePool(pool, book(), B, 300n))
  expect([has(B)[0], book().limit]).toEqual([10_300n, null])
  expect([l.outcome(stopAsNamed(pool, D)), l.outcome(leavePool(pool, book(), A, 1n, name('t')))]).toEqual([MALFORMED, MALFORMED])
})
