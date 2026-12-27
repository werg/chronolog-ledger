import { expect, it } from 'vitest'
import { fromHex, toHex, utf8 } from '@chronolog-ledger/core'
import { acting, group, newAccount, rules } from './account.js'
import { Desk, DESK_KEY, jobReference, jobsDone, MAX_DONE, newDesk, openJobKey, openJobs, orderJob, paidFor } from './jobs.js'
import { DAY_MS, forDays, handBack } from './rows.js'
import { program, TestLedger, testSigner } from './testing.js'

type Person = ReturnType<typeof testSigner>
const [alice, bank, carol] = ['alice', 'bank', 'carol'].map(testSigner) as [Person, Person, Person], A = alice.principalId, K = bank.principalId, C = carol.principalId
const jobs = program('jobs'), account = program('account'), NOT_YOURS = 'ask:no(3)', MALFORMED = 'ask:no(2)', name = (n: number) => new Uint8Array(32).fill(n), what = utf8('to account 7')
function start(keeper = K) {
  const l = new TestLedger([alice, bank, carol], { programs: [jobs.bytes, account.bytes] }), usd = l.asset(bank, 'usd')
  const s = new TestLedger([alice, bank, carol], { programs: [jobs.bytes, account.bytes], assets: [usd], accounts: [A, C].map(owner => ({ owner, resourceId: usd.resourceId, amount: 100n })) })
  const [thing] = s.apply(newDesk(jobs.id, keeper)), desk = { thing: thing!, program: jobs.id }
  const held = { get: (id: string) => s.state.lying(fromHex(id)) ?? undefined }
  const open = () => openJobs(new Map([1, 2, 3, 4].flatMap(n => { const row = s.state.said(thing!, openJobKey(name(n))); return row ? [[toHex(openJobKey(name(n))), row] as const] : [] })))
  return { l: s, usd, desk, is: Desk.decode(s.state.said(thing!, DESK_KEY)!), open, held, $: (amount: bigint) => ({ resourceId: usd.resourceId, amount }) }
}

it('keeps a job until its keeper says it is done, with the money that they get for it', () => {
  const { l, usd, desk, is, open, held, $ } = start()
  l.apply(orderJob(desk, is, { from: A, what, name: name(1), pays: { sum: $(60n), until: forDays(7) } }))
  l.apply(orderJob(desk, is, { from: C, what, name: name(2) }))
  const one = open().get(toHex(name(1)))!, two = open().get(toHex(name(2)))!, [money, ...more] = paidFor(one, held)
  expect([one.from, one.what, two.from, l.balance(alice, usd), money!.row.amount, more.length, paidFor(two, held).length]).toEqual([A, what, C, 40n, 60n, 0, 0])
  expect(jobReference(name(1), one)).not.toBe(jobReference(name(1), { ...one, tx: two.tx }))
  // Who asked can't take back what the keeper may be paying out at this moment
  expect(l.outcome(handBack(money!, A))).not.toBe('accepted')
  for (const who of [A, C]) expect(l.outcome(jobsDone(desk, who, [name(1)]))).toBe(NOT_YOURS)
  // One entry for both, and what it cost less than was held goes back
  l.apply(jobsDone(desk, K, [name(1), name(2)], [{ held: money!, amount: 55n }]))
  expect([open().size, l.balance(bank, usd), l.balance(alice, usd)]).toEqual([0, 55n, 45n])
  expect(l.outcome(jobsDone(desk, K, [name(1)]))).toBe(MALFORMED)
})
it('gives everything back for one that the keeper turns down, and after the day also without them', () => {
  const { l, usd, desk, is, open, held, $ } = start()
  for (const n of [1, 2]) l.apply(orderJob(desk, is, { from: A, what, name: name(n), pays: { sum: $(30n), until: forDays(2) } }))
  const money = (n: number) => paidFor(open().get(toHex(name(n)))!, held)[0]!
  l.apply(jobsDone(desk, K, [name(1)], [{ held: money(1), amount: 0n }]))
  expect(l.balance(alice, usd)).toBe(70n)
  l.now += 3n * DAY_MS
  l.apply(handBack(money(2), A))
  expect([l.balance(alice, usd), open().size]).toEqual([100n, 1])
  l.apply(jobsDone(desk, K, [name(2)]))
  expect(open().size).toBe(0)
})
it('says of nobody that they asked who did not, and takes each name once', () => {
  const { l, desk, is } = start(), mine = orderJob(desk, is, { from: A, what, name: name(1) })
  expect(l.outcome({ ...mine, asks: mine.asks!.map(a => ({ ...a, signers: [C] })) })).toBe(NOT_YOURS)
  l.apply(mine)
  expect(l.outcome(orderJob(desk, is, { from: C, what, name: name(1) }))).toBe(MALFORMED)
  for (const size of [0, 1025]) expect(l.outcome(orderJob(desk, is, { from: A, what: new Uint8Array(size), name: name(2) }))).toBe(MALFORMED)
  expect(() => jobsDone(desk, K, Array.from({ length: MAX_DONE + 1 }, (_, i) => name(i)))).toThrow(RangeError)
})
it('is asked by accounts, and kept by one', () => {
  const l = start().l, [office] = l.apply({ asks: [newAccount(account.id, rules(group(2, K, C)))], signers: [K] }), at = { thing: office!, program: account.id }
  const [thing] = l.apply(newDesk(jobs.id, office!)), desk = { thing: thing!, program: jobs.id }, is = Desk.decode(l.state.said(thing!, DESK_KEY)!)
  const from = acting(at, { signers: [K, C] }), few = acting(at, { signers: [K] })
  expect(l.outcome(orderJob(desk, is, { from: few, what, name: name(1) }))).not.toBe('accepted')
  l.apply(orderJob(desk, is, { from, what, name: name(1) }))
  expect(l.outcome(jobsDone(desk, few, [name(1)]))).not.toBe('accepted')
  l.apply(jobsDone(desk, from, [name(1)]))
  expect(l.state.said(thing!, openJobKey(name(1)))).toBeNull()
})
