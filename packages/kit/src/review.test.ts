import { describe, expect, it } from 'vitest'
import { toHex } from '@chronolog-ledger/core'
import {
  acting, asset, decide, defineAsset, drawUp, group, newAccount, pay, payAll, reviewIntent, right, rules, terms, unitOf, type IntentPlan, type Known,
} from './index.js'
import { program, TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const alice = testSigner('alice'), bob = testSigner('bob'), carol = testSigner('carol'), [a, b, c] = [alice, bob, carol].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array]
const account = program('account'), under = program('terms')
const known: Known = { isAccount: id => toHex(id) === toHex(account.id), isTerms: id => toHex(id) === toHex(under.id) }
function world() {
  const l = new TestLedger([alice, bob, carol]), usd = asset(TEST_LEDGER, a, { name: 'usd' }), art = asset(TEST_LEDGER, b, { name: 'art', kind: 'non-fungible' })
  l.apply(defineAsset(usd, a, [{ to: a, amount: 100n }]))
  l.apply(defineAsset(art, b, [1, 2].map(n => ({ to: b, unit: new Uint8Array(32).fill(n) }))))
  const review = (plan: IntentPlan, who: Uint8Array | Uint8Array[] = a, find = known) => reviewIntent(drawUp(l.ref, { once: { id: new Uint8Array(32) }, ...plan }, () => ({ fuel: 1, uses: [], signers: [] }), a), who, find)
  return { l, usd, review, $: (amount: bigint) => ({ resourceId: usd.resourceId, amount }), work: (n: number) => unitOf(art.resourceId, new Uint8Array(32).fill(n)) }
}
const nothing = { gives: [], receives: [], pays: [], asks: [], concerns: [] }

describe('review before signing', () => {
  it('shows each side what they give and get, net of what returns', () => {
    const { $, review } = world(), plan = pay({ from: a, to: b, ...$(30n) })
    expect([review(plan), review(plan, b), review(plan, c)]).toMatchObject([{ ...nothing, gives: [$(30n)], pays: [{ to: b, ...$(30n) }] }, { ...nothing, receives: [$(30n)] }, { ...nothing, pays: [{ to: b, ...$(30n) }] }])
    expect(review(payAll(a, [{ to: a, ...$(100n) }]))).toMatchObject(nothing)
    expect(review(payAll(a, [{ to: b, ...$(30n) }, { to: a, ...$(9n) }]))).toMatchObject({ gives: [$(30n)] })
  })
  it('shows what is put up for sale as gone from the account, on the terms that its ask says, and what a buyer pays for it', () => {
    const { l, $, work, review } = world(), sold = terms.sale({ owner: b, sum: work(1), price: $(60n), until: terms.forDays(1) }), offer = terms.aside(under.id, sold), up = terms.setAside(offer, b)
    expect(review(up, b)).toMatchObject({ gives: [work(1)], receives: [], asks: [{ at: offer.at, begins: true, terms: { owner: b, price: { of: $(0n).resourceId, least: 60n } } }], concerns: [] })
    l.apply(up)
    const buy = terms.takeAside(offer, 1n, { taker: a, by: { signers: [a] } })
    expect([review(buy), review(buy, b)]).toMatchObject([{ gives: [$(60n)], receives: [work(1)], concerns: [] }, { gives: [], receives: [$(60n)], concerns: [] }])
    // A device that can't read the terms says what leaves, and promises nothing for it
    expect(review(buy, a, { ...known, isTerms: () => false })).toMatchObject({ gives: [$(60n)], receives: [], concerns: [{ kind: 'unknown-contract', ask: 0 }] })
  })
  it('shows what an account does on somebody\'s word, and asks about a program it cannot read', () => {
    const { l, $, review } = world(), own = rules(group(1, a)), begin = newAccount(account.id, own), [id] = l.apply(pay({ from: a, to: begin, ...$(20n) })), joint = { at: id!, program: account.id }
    expect(review(pay({ from: a, to: newAccount(account.id, own), ...$(9n) }))).toMatchObject({ gives: [$(9n)], asks: [{ begins: true, opening: { rules: own }, wish: null }], concerns: [] })
    const out = pay({ from: acting(joint, { signers: [a] }), to: b, ...$(5n) })
    expect(review(out)).toMatchObject({ gives: [], pays: [{ to: b, ...$(5n) }], asks: [{ at: id, begins: false, wish: { kind: 'act' } }], concerns: [] })
    // The same where the account is hers, and for Bob
    expect([review(out, [a, id!]).gives, review(out, b).receives]).toEqual([[$(5n)], [$(5n)]])
    const other = { asks: [{ at: id!, program: new Uint8Array(32), input: new Uint8Array(), signers: [a] }] }
    expect([review(other).concerns, review(other, [a, id!]).concerns]).toEqual([[{ kind: 'unknown-contract', ask: 0 }], [{ kind: 'unknown-program', ask: 0 }]])
    // Also where their signature doesn't count there, or they don't sign: what lies there can go to others all the same
    expect([review(other, b).concerns, review({ asks: [{ ...other.asks[0]!, forSigners: [] }] }).concerns.map(x => x.kind)]).toEqual([[{ kind: 'unknown-contract', ask: 0 }], ['unknown-contract']])
  })
  it('raises what it cannot vouch for', () => {
    const { $, review } = world(), theirs = new Uint8Array(32).fill(5), kinds = (plan: IntentPlan) => review(plan, [a, theirs]).concerns.map(x => x.kind)
    // Something anybody may have for nothing
    const aside = (t: terms.Terms) => terms.setAside(terms.aside(under.id, t), a)
    expect([kinds(aside(terms.said({ owner: a, of: $(0n).resourceId, amount: 5n, takers: [b], until: terms.forDays(1) }))), kinds(aside(terms.said({ owner: a, of: $(0n).resourceId, amount: 5n, until: terms.forDays(1) })))]).toEqual([[], ['for-anybody']])
    const giving = (more: object) => decide({ at: theirs, program: account.id }, { signers: [a] }, { rights: [right(new Uint8Array(32), $(0n).resourceId, b, more)] })
    expect([{}, { total: 5n }, { period: { ms: 9n, amount: 5n } }].map(more => kinds(giving(more)))).toEqual([['unlimited-right'], [], []])
    // The same for a right that an account begins with, which they take for theirs
    const beginning = newAccount(account.id, rules(group(1, a)), { rights: [right(new Uint8Array(32), $(0n).resourceId, b)] })
    const own = review({ asks: [{ ...beginning, signers: [a] }] }, [a, beginning.at])
    expect([own.concerns.map(x => x.kind), own.asks[0]!.opening!.rights.map(x => x.terms.total)]).toEqual([['unlimited-right'], [null]])

    // Recursive `terms.price.as` open form raises `for-anybody`
    const openForm = terms.form({ until: terms.forDays(1) })
    const withOpenForm = aside(terms.said({ owner: a, of: $(0n).resourceId, amount: 5n, price: { of: $(0n).resourceId, least: 1n, per: null, as: openForm }, until: terms.forDays(1) }))
    expect(kinds(withOpenForm)).toContain('for-anybody')

    // Decoy `pays[0]` on a `terms` take raises `ambiguous-terms`
    const offer = terms.aside(under.id, terms.sale({ owner: b, sum: $(10n), price: $(5n), until: terms.forDays(1) }))
    const buy = terms.takeAside(offer, 10n, { taker: a, by: { signers: [a] } })
    const decoy: IntentPlan = { ...buy, asks: [{ ...buy.asks![0]!, pays: [{ of: new Uint8Array(32).fill(9), to: c }, ...buy.asks![0]!.pays ?? []] }] }
    expect(kinds(decoy)).toContain('ambiguous-terms')
  })
})
