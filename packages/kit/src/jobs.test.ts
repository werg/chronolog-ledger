import { expect, it } from 'vitest'
import { toHex, utf8 } from '@chronolog-ledger/core'
import { acting, group, newAccount, rules } from './account.js'
import { Desk, DESK_KEY, jobReference, jobsDone, MAX_DONE, newDesk, openJobKey, openJobs, orderJob, paidFor } from './jobs.js'
import type { IntentPlan, Party } from './intent.js'
import * as terms from './terms.js'
import { program, TestLedger, testSigner } from './testing.js'

type Person = ReturnType<typeof testSigner>
const [alice, bank, carol] = ['alice', 'bank', 'carol'].map(testSigner) as [Person, Person, Person], A = alice.principalId, K = bank.principalId, C = carol.principalId
const jobs = program('jobs'), account = program('account'), under = program('terms'), NOT_YOURS = 'no:3', MALFORMED = 'no:2', name = (n: number) => new Uint8Array(32).fill(n), what = utf8('to account 7')
function start(keeper = K) {
  const l = new TestLedger([alice, bank, carol]), usd = l.asset(bank, 'usd')
  const s = new TestLedger([alice, bank, carol], { assets: [usd], accounts: [A, C].map(owner => ({ owner, resourceId: usd.resourceId, amount: 100n })) })
  const [made] = s.apply(newDesk(jobs.id, keeper)), desk = { at: made!, program: jobs.id }
  // What is held for somebody, of all the accounts that the plans here began
  const asides: terms.Aside[] = [], order = (plan: IntentPlan) => { s.apply(plan); asides.push(...plan.asks!.filter((a): a is terms.Aside => 'terms' in a)) }
  const held = () => asides.flatMap(a => { const kept = s.state.said(a.at, terms.TERMS_KEY); return kept ? [terms.lot(a.program, a.at, kept)] : [] })
  const open = () => openJobs(new Map([1, 2, 3, 4].flatMap(n => { const row = s.state.said(made!, openJobKey(name(n))); return row ? [[toHex(openJobKey(name(n))), row] as const] : [] })))
  return { l: s, usd, desk, is: Desk.decode(s.state.said(made!, DESK_KEY)!), open, order, held, $: (amount: bigint) => ({ resourceId: usd.resourceId, amount }) }
}

/** Whoever ordered takes back what was held. */
const back = ({ aside, has }: terms.Lot, from: Party) => terms.takeAside(aside, has, { taker: from as Uint8Array, by: terms.speaking(from) })

it('keeps a job until its keeper says it is done, with the money that they get for it', () => {
  const { l, usd, desk, is, open, order, held, $ } = start()
  order(orderJob(desk, is, { from: A, what, name: name(1), pays: { program: under.id, sum: $(60n), until: terms.forDays(7) } }))
  order(orderJob(desk, is, { from: C, what, name: name(2) }))
  const one = open().get(toHex(name(1)))!, two = open().get(toHex(name(2)))!, [money, ...more] = paidFor(name(1), one, K, held())
  expect([one.from, one.what, two.from, l.balance(alice, usd), money!.has, more.length, paidFor(name(2), two, K, held()).length]).toEqual([A, what, C, 40n, 60n, 0, 0])
  expect(jobReference(name(1), one)).not.toBe(jobReference(name(1), { ...one, tx: two.tx }))
  // Who asked can't take back what the keeper may be paying out at this moment
  expect(l.outcome(back(money!, A))).toBe('no:3')
  for (const who of [A, C]) expect(l.outcome(jobsDone(desk, who, [name(1)]))).toBe(NOT_YOURS)
  // One entry for both, and what it cost less than was held goes back
  l.apply(jobsDone(desk, K, [name(1), name(2)], [{ held: money!, amount: 55n }]))
  expect([open().size, l.balance(bank, usd), l.balance(alice, usd)]).toEqual([0, 55n, 45n])
  expect(l.outcome(jobsDone(desk, K, [name(1)]))).toBe(MALFORMED)
})
it('gives everything back for one that the keeper turns down, and after the day also without them', () => {
  const { l, usd, desk, is, open, order, held, $ } = start()
  for (const n of [1, 2]) order(orderJob(desk, is, { from: A, what, name: name(n), pays: { program: under.id, sum: $(30n), until: terms.forDays(2) } }))
  const money = (n: number) => paidFor(name(n), open().get(toHex(name(n)))!, K, held())[0]!
  l.apply(jobsDone(desk, K, [name(1)], [{ held: money(1), amount: 0n }]))
  expect(l.balance(alice, usd)).toBe(70n)
  l.now += 3n * terms.DAY_MS
  l.apply(back(money(2), A))
  expect([l.balance(alice, usd), open().size]).toEqual([100n, 1])
  l.apply(jobsDone(desk, K, [name(2)]))
  expect(open().size).toBe(0)
})
it('counts nothing as paid that whoever ordered could have back, or that somebody else may take', () => {
  const { l, usd, desk, is, open, order, held, $ } = start()
  order(orderJob(desk, is, { from: A, what, name: name(1) }))
  const made = { owner: A, sum: $(10n), reference: name(1) }, later = terms.forDays(2)
  for (const t of [
    terms.said({ owner: A, of: $(0n).resourceId, amount: 10n, reference: name(1), takers: [K], until: later }),
    terms.hold({ ...made, to: C, until: later }),
    terms.hold({ ...made, to: K, until: later, reference: name(2) })
  ]) order(terms.setAside(terms.aside(under.id, t), A))
  expect([held().length, paidFor(name(1), open().get(toHex(name(1)))!, K, held()).length, l.balance(alice, usd)]).toEqual([3, 0, 70n])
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
  const l = start().l, [office] = l.apply({ asks: [newAccount(account.id, rules(group(2, K, C)))], signers: [K] }), clerks = { at: office!, program: account.id }
  const [made] = l.apply(newDesk(jobs.id, office!)), desk = { at: made!, program: jobs.id }, is = Desk.decode(l.state.said(made!, DESK_KEY)!)
  const from = acting(clerks, { signers: [K, C] }), few = acting(clerks, { signers: [K] })
  expect(l.outcome(orderJob(desk, is, { from: few, what, name: name(1) }))).not.toBe('accepted')
  l.apply(orderJob(desk, is, { from, what, name: name(1) }))
  expect(l.outcome(jobsDone(desk, few, [name(1)]))).not.toBe('accepted')
  l.apply(jobsDone(desk, from, [name(1)]))
  expect(l.state.said(made!, openJobKey(name(1)))).toBeNull()
})
