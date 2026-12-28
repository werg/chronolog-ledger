import { describe, expect, it } from 'vitest'
import { rowId, toHex, type LaidRow } from '@chronolog-ledger/core'
import {
  acting, asset, decide, defineAsset, drawUp, forDays, group, idOf, newAccount, pay, payAll, reviewIntent, right, rules, sell, setAside, takeFrom, unitOf, type IntentPlan,
} from './index.js'
import { program, TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol'), [a, b, c] = [alice, bob, carol].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array]
const account = program('account')
function world() {
  const l = new TestLedger([alice, bob, carol]), usd = asset(TEST_LEDGER, a, { name: 'usd' }), art = asset(TEST_LEDGER, b, { name: 'art', kind: 'non-fungible' })
  l.apply(defineAsset(usd, a, [{ to: a, amount: 100n }]))
  l.apply(defineAsset(art, b, [1, 2].map(n => ({ to: b, unit: new Uint8Array(32).fill(n) }))))
  const rows = new Map<string, LaidRow>()
  const review = (plan: IntentPlan, who: Uint8Array | Uint8Array[] = a) => reviewIntent(drawUp(l.ref, { once: { id: new Uint8Array(32) }, ...plan }, () => ({ fuel: 1, uses: [], signers: [] }), a), who, { row: id => rows.get(toHex(id)), isAccount: id => toHex(id) === toHex(account.id) })
  const lay = (plan: IntentPlan) => { const t = l.sign(plan), id = rowId(idOf(t), 0); l.submit(t); const row = l.state.lying(id)!; rows.set(toHex(id), row); return { rowId: id, row } }
  return { l, usd, rows, review, lay, $: (amount: bigint) => ({ resourceId: usd.resourceId, amount }), work: (n: number) => unitOf(art.resourceId, new Uint8Array(32).fill(n)) }
}
const nothing = { gives: [], receives: [], pays: [], lays: [], asks: [], concerns: [] }

describe('review before signing', () => {
  it('shows each side what they give and get, net of what returns', () => {
    const { $, review } = world(), plan = pay({ from: a, to: b, ...$(30n) })
    expect([review(plan), review(plan, b), review(plan, c)]).toMatchObject([{ ...nothing, gives: [$(30n)], pays: [{ to: b, ...$(30n) }] }, { ...nothing, receives: [$(30n)] }, { ...nothing, pays: [{ to: b, ...$(30n) }] }])
    expect(review(payAll(a, [{ to: a, ...$(100n) }]))).toMatchObject(nothing)
    expect(review(payAll(a, [{ to: b, ...$(30n) }, { to: a, ...$(9n) }]))).toMatchObject({ gives: [$(30n)] })
  })
  it('shows what is put up for sale as still theirs, and what a buyer pays for it', () => {
    const { $, work, review, lay, rows } = world(), up = sell({ from: b, sum: work(1), price: $(60n), until: forDays(1) })
    expect(review(up, b)).toMatchObject({ ...nothing, lays: [{ owner: b, ...work(1), laid: { terms: { of: $(0n).resourceId, least: 60n } } }] })
    const lying = lay(up), buy = takeFrom(lying, 1n, a)
    expect([review(buy), review(buy, b)]).toMatchObject([{ gives: [$(60n)], receives: [work(1)], concerns: [] }, { gives: [work(1)], receives: [$(60n)], concerns: [] }])
    rows.clear()
    expect(review(buy)).toMatchObject({ gives: [$(60n)], receives: [], concerns: [{ kind: 'unknown-row', rowId: toHex(lying.rowId) }] })
  })
  it('shows what an account does on somebody\'s word, and asks about a program it cannot read', () => {
    const { l, $, review, rows } = world(), own = rules(group(1, a)), begin = newAccount(account.id, own), [id] = l.apply(pay({ from: a, to: begin, ...$(20n) })), joint = { at: id!, program: account.id }
    expect(rows.size).toBe(0)
    expect(review(pay({ from: a, to: newAccount(account.id, own), ...$(9n) }))).toMatchObject({ gives: [$(9n)], asks: [{ begins: true, opening: { rules: own }, wish: null }], concerns: [] })
    const out = pay({ from: acting(joint, { signers: [a] }), to: b, ...$(5n) })
    expect(review(out)).toMatchObject({ gives: [], pays: [{ to: b, ...$(5n) }], asks: [{ at: id, begins: false, wish: { kind: 'act' } }], concerns: [] })
    // The same where the account is hers, and for Bob
    expect([review(out, [a, id!]).gives, review(out, b).receives]).toEqual([[$(5n)], [$(5n)]])
    const other = { asks: [{ at: id!, program: new Uint8Array(32), input: new Uint8Array(), signers: [a] }] }
    expect([review(other).concerns, review(other, [a, id!]).concerns]).toEqual([[], [{ kind: 'unknown-program', ask: 0 }]])
  })
  it('raises what it cannot vouch for', () => {
    const { $, review } = world(), theirs = new Uint8Array(32).fill(5), kinds = (plan: IntentPlan) => review(plan, [a, theirs]).concerns.map(x => x.kind)
    // Something anybody may have for nothing
    const free = setAside({ from: a, sum: $(5n), by: b, until: forDays(1) }), [t] = free.takes!
    expect([kinds(free), kinds({ takes: [{ ...t!, laid: { ...t!.laid!, terms: { ...t!.laid!.terms, by: null } } }] })]).toEqual([[], ['for-anybody']])
    const giving = (more: object) => decide({ at: theirs, program: account.id }, { signers: [a] }, { rights: [right(new Uint8Array(32), $(0n).resourceId, b, more)] })
    expect([{}, { total: 5n }, { period: { ms: 9n, amount: 5n } }].map(more => kinds(giving(more)))).toEqual([['unlimited-right'], [], []])
    // The same for a right that an account begins with, which they take for theirs
    const beginning = newAccount(account.id, rules(group(1, a)), { rights: [right(new Uint8Array(32), $(0n).resourceId, b)] })
    const own = review({ asks: [{ ...beginning, signers: [a] }] }, [a, beginning.at])
    expect([own.concerns.map(x => x.kind), own.asks[0]!.opening!.rights.map(x => x.terms.total)]).toEqual([['unlimited-right'], [null]])
  })
})
