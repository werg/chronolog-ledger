import { describe, expect, it } from 'vitest'
import { rowId, txId, type RowTerms } from '@chronolog-ledger/core'
import {
  acting, asset, capture, DAY_MS, defineAsset, forDays, group, handBack, hold, newAccount, onceFor, pay, payAll, priceOf, purse, rules, sell, setAside, swap, takeFrom, unitOf,
  type IntentPlan, type LyingRow,
} from './index.js'
import { program, TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol'), all = [alice, bob, carol], [a, b, c] = all.map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array]
const unit = (n: number) => new Uint8Array(32).fill(n), NOT_ALLOWED = 'row:not_allowed', account = program('account')

/** Alice has 1,000 usd and two works, Bob 1,000 eur. */
function world() {
  const l = new TestLedger(all, { programs: [account.bytes] }), usd = asset(TEST_LEDGER, a, { name: 'usd' }), eur = asset(TEST_LEDGER, b, { name: 'eur' }), art = asset(TEST_LEDGER, a, { name: 'art', kind: 'non-fungible' })
  l.apply(defineAsset(usd, a, [{ to: a, amount: 1000n }]))
  l.apply(defineAsset(eur, b, [{ to: b, amount: 1000n }]))
  l.apply(defineAsset(art, a, [1, 2].map(n => ({ to: a, unit: unit(n) }))))
  l.now = 10n * DAY_MS
  const lay = (plan: IntentPlan): LyingRow => { const t = l.transaction(plan); l.submit(t); return again(rowId(txId(t.intent.body), 0))! }
  const again = (id: Uint8Array): LyingRow | null => { const row = l.state.lying(id); return row && { rowId: id, row } }
  return { l, usd, eur, art, lay, again, $: (amount: bigint) => ({ resourceId: usd.resourceId, amount }), e: (amount: bigint) => ({ resourceId: eur.resourceId, amount }), work: (n: number) => unitOf(art.resourceId, unit(n)),
    has: (of: { resourceId: Uint8Array }) => all.map(s => l.balance(s, of)) }
}

describe('what is set aside', () => {
  it('is held for a payee, who keeps a part and gives back the rest, and is the payer\'s again when it ends', () => {
    const { l, usd, $, lay, again, has } = world(), held = lay(hold({ from: a, to: b, sum: $(40n), until: forDays(2) })), id = held.rowId
    expect(has(usd)).toEqual([960n, 0n, 0n])
    // Nobody but the payee may have any, and until then not even the payer
    expect([takeFrom(held, 1n, c), handBack(held, a), takeFrom(held, 1n, b, c)].map(p => l.outcome(p))).toEqual([NOT_ALLOWED, NOT_ALLOWED, NOT_ALLOWED])
    expect(() => capture(held, b, 41n)).toThrow('row: amount')
    // Part of it now and part of it later
    l.apply(takeFrom(held, 5n, b))
    const rest = again(id)!
    expect(rest.row.amount).toBe(35n)
    const { state } = l
    l.apply(capture(rest, b, 20n))
    expect([has(usd), again(id)]).toEqual([[975n, 25n, 0n], null])
    l.state = state
    l.now += 2n * DAY_MS
    expect(l.outcome(takeFrom(rest, 1n, b))).toBe(NOT_ALLOWED)
    l.apply(handBack(rest, a))
    expect(has(usd)).toEqual([995n, 5n, 0n])
  })
  it('is an allowance that its owner may take back at any time', () => {
    const { l, usd, $, lay, again, has } = world(), given = lay(purse({ from: a, to: b, sum: $(100n), until: forDays(30), only: c }))
    // Bob decides, and only Carol gets it
    expect(l.outcome(takeFrom(given, 30n, b))).toBe(NOT_ALLOWED)
    l.apply(takeFrom(given, 30n, b, c))
    l.apply(handBack(again(given.rowId)!, a))
    expect(has(usd)).toEqual([970n, 0n, 30n])
  })
  it('is paid once for one order', () => {
    const { l, usd, $, has } = world(), once = { id: onceFor(unit(7)) }, plan = { ...hold({ from: a, to: b, sum: $(30n), until: forDays(3) }), once }
    l.apply(plan)
    expect([l.outcome(plan), l.outcome({ ...pay({ from: a, to: b, ...$(30n) }), once })]).toEqual(['once:done', 'once:done'])
    expect(has(usd)).toEqual([970n, 0n, 0n])
  })
  it('is let go by a contract, as its members say', () => {
    const { l, usd, $, lay, has } = world(), [thing] = l.apply({ asks: [newAccount(account.id, rules(group(2, b, c)))], signers: [c] }), board = (...signers: Uint8Array[]) => acting({ thing: thing!, program: account.id }, { signers })
    const kept = lay(setAside({ from: a, sum: $(60n), by: thing!, only: b, until: forDays(9), bound: true }))
    expect([b, c].map(who => l.outcome(takeFrom(kept, 60n, board(who), b)))).toEqual(Array(2).fill('ask:no(3)'))
    l.apply(takeFrom(kept, 60n, board(b, c), b))
    expect(has(usd)).toEqual([940n, 60n, 0n])
  })
})

describe('what is for sale', () => {
  it('goes to whoever pays the price, once', () => {
    const { l, eur, e, work, lay, has } = world(), up = lay(sell({ from: a, sum: work(1), price: e(250n), until: forDays(1) })), buy = takeFrom(up, 1n, b)
    expect(l.outcome({ ...buy, takes: [buy.takes![0]!, { ...buy.takes![1]!, amount: 249n }] })).toBe('row:underpaid')
    expect(l.outcome({ ...buy, takes: [buy.takes![0]!] })).not.toBe('accepted')
    // One price for one of two works
    const other = lay(sell({ from: a, sum: work(2), price: e(250n), until: forDays(1) })), both = takeFrom(other, 1n, b)
    expect(l.outcome({ ...buy, takes: [...buy.takes!, both.takes![0]!] })).not.toBe('accepted')
    l.apply({ ...buy, takes: [...buy.takes!, ...both.takes!] })
    expect([has(eur), has(work(1)), has(work(2))]).toEqual([[500n, 500n, 0n], [0n, 1n, 0n], [0n, 1n, 0n]])
    expect(l.outcome(buy)).toBe('row:absent')
  })
  it('goes in parts, each at its price rounded up', () => {
    const { l, usd, eur, $, e, lay, again, has } = world(), up = lay(sell({ from: a, sum: $(100n), price: e(2n), per: 3n, until: forDays(1) }))
    expect([1n, 3n, 4n, 100n].map(n => priceOf(up.row, n))).toEqual([2n, 2n, 4n, 68n])
    l.apply(takeFrom(up, 10n, b))
    expect([has(usd), has(eur), again(up.rowId)!.row.amount]).toEqual([[900n, 10n, 0n], [8n, 992n, 0n], 90n])
    l.now += DAY_MS
    expect(l.outcome(takeFrom(again(up.rowId)!, 3n, b))).toBe('row:not_allowed')
    l.apply(handBack(again(up.rowId)!, a))
    expect(has(usd)).toEqual([990n, 10n, 0n])
  })
  it('is paid under terms where the seller asks for that: something is lent against a pledge', () => {
    const { l, e, work, lay } = world()
    // Alice's work for Bob's 300, which stay his and which only she can let go
    const form: RowTerms = { by: { kind: 'layer' }, of: work(1).resourceId, least: 1n, per: null, only: null, from: 0n, until: forDays(5), bound: true }

    const up = lay(sell({ from: a, sum: work(1), price: e(300n), until: forDays(1), form })), plan = takeFrom(up, 1n, b)
    expect(l.outcome({ ...plan, takes: plan.takes!.map(({ laid: _, ...t }) => t) })).not.toBe('accepted')
    expect(l.outcome(plan)).toBe('accepted')
  })
  it('changes hands at once, or not at all, when two swap', () => {
    const { l, eur, e, work, has } = world(), plan = swap({ who: a, gives: [work(1), work(2)] }, { who: b, gives: [e(400n)] })
    expect(l.outcome(swap({ who: a, gives: [work(1), work(2)] }, { who: b, gives: [e(1001n)] }))).toBe('row:too_little')
    l.apply(plan)
    expect([has(eur), has(work(1)), has(work(2))]).toEqual([[400n, 600n, 0n], [0n, 1n, 0n], [0n, 1n, 0n]])
  })
})

it('a box goes with its key: what is in it is sold together', () => {
  const { l, usd, eur, $, e, work, lay, has } = world(), key = work(1), box = newAccount(account.id, rules(group(1, key.resourceId))), [thing] = l.apply(payAll(a, [{ to: box, ...$(70n) }, { to: box, ...work(2) }]))
  const open = (holder: Uint8Array) => payAll(acting({ thing: thing!, program: account.id }, { keys: [{ holder, ...key }] }), [{ to: holder, ...$(70n) }, { to: holder, ...work(2) }])
  l.apply(takeFrom(lay(sell({ from: a, sum: key, price: e(90n), until: forDays(1) })), 1n, b))
  expect(l.outcome(open(a))).toBe('row:too_little')
  // Whoever leaves out the key, or shows one that lies in a row and not in their account
  const without = payAll(acting({ thing: thing!, program: account.id }, { signers: [b] }), [{ to: b, ...$(70n) }]), { state } = l
  expect(l.outcome(without)).toBe('ask:no(3)')
  const laid = lay(hold({ from: b, to: c, sum: key, until: forDays(1) }))
  const shown = acting({ thing: thing!, program: account.id }, { signers: [c] })
  expect(l.outcome({ takes: [{ from: { rowId: laid.rowId, resourceId: key.resourceId }, by: c, amount: 1n, to: c }, ...payAll(shown, [{ to: c, ...$(70n) }]).takes!] })).toBe('ask:no(3)')
  l.state = state
  l.apply(open(b))
  expect([has(usd), has(eur), has(work(2)), has(key)]).toEqual([[930n, 70n, 0n], [90n, 910n, 0n], [0n, 1n, 0n], [0n, 1n, 0n]])
})
