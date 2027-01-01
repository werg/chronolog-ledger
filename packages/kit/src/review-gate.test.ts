import { describe, expect, it } from 'vitest'
import { equalBytes, type Deal } from '@chronolog-ledger/core'
import { acting, asset, defineAsset, drawUp, mayAsk, newAccount, group, pay, reviewIntent, rules, sheet, terms, type IntentPlan, type Known, type Shown } from '@chronolog-ledger/kit'
import { program, TEST_LEDGER, testSigner } from '@chronolog-ledger/kit/testing'

/** What a window says, and what the last look makes of it where it left something out. */
const [me, bob, eve] = ['me', 'bob', 'eve'].map(n => testSigner(n).principalId) as [Uint8Array, Uint8Array, Uint8Array], account = program('account'), under = program('terms')
const find: Known = { isAccount: p => equalBytes(p, account.id), isTerms: p => equalBytes(p, under.id) }
const usd = asset(TEST_LEDGER, bob, { name: 'usd' }), gold = asset(TEST_LEDGER, bob, { name: 'gold' }), joint = { at: new Uint8Array(32).fill(5), program: account.id }
const draft = (plan: IntentPlan) => drawUp(TEST_LEDGER, { once: { id: new Uint8Array(32) }, ...plan }, () => ({ fuel: 1000, uses: [], signers: [] }))
const all = () => true
/** As an honest window writes it. */
function honest(what: ReturnType<typeof draft>): Shown {
  const asked = what.deal.asks.map(a => a.at), r = reviewIntent(what, [me, ...asked], find)
  const nets = [[me], ...asked.map(a => [a])].map(of => { const { gives, receives } = sheet(r.lines, of); return { of, gives, gets: receives } })
  return { goes: r.pays, destroys: r.destroys, nets, concerns: r.concerns.length, ambiguous: false }
}
const deals: Record<string, IntentPlan> = {
  'a payment': pay({ from: me, to: bob, resourceId: usd.resourceId, amount: 7n }),
  'two alike': { gives: [...pay({ from: me, to: bob, resourceId: usd.resourceId, amount: 7n }).gives!, ...pay({ from: me, to: bob, resourceId: usd.resourceId, amount: 7n }).gives!] },
  'out of an account that is asked': pay({ from: acting(joint, { signers: [me] }), to: bob, resourceId: usd.resourceId, amount: 7n }),
  'into an account that is asked': { ...pay({ from: me, to: joint.at, resourceId: usd.resourceId, amount: 7n }), asks: [acting(joint, { signers: [me] }, { notes: { n: new Uint8Array([1]) } })] },
  'set aside': terms.setAside(terms.aside(under.id, terms.said({ owner: me, of: usd.resourceId, amount: 7n, takers: [bob], until: terms.forDays(1) })), me),
  'bought': terms.takeAside(terms.aside(under.id, terms.sale({ owner: bob, sum: { resourceId: gold.resourceId, amount: 3n }, price: { resourceId: usd.resourceId, amount: 7n }, until: terms.forDays(1) })), 3n, { taker: me, by: { signers: [me] } }),
  'destroyed': { gives: [{ from: { owner: me, resourceId: usd.resourceId }, amount: 7n, to: { supply: usd.resourceId } }] },
  'made': defineAsset(usd, me, [{ to: bob, amount: 7n }]),
}

describe('the last look at what a window shows', () => {
  it.each(Object.entries(deals))('lets an honest window ask: %s', (_, plan) => {
    const what = draft(plan)
    expect(mayAsk(what.deal, [me], find, all, honest(what))).toBe(true)
  })
  it.each(Object.entries(deals))('refuses one that leaves anything out, changes it or adds to it: %s', (_, plan) => {
    const { deal, ...rest } = draft(plan), said = honest({ deal, ...rest }), no = (x: Partial<Shown>) => { expect(mayAsk(deal, [me], find, all, { ...said, ...x })).toBe(false) }
    let tried = 0
    for (const [i, p] of said.goes.entries()) {
      for (const other of [[], [{ ...p, amount: p.amount + 1n }], [{ ...p, to: eve }], [{ ...p, resourceId: gold.resourceId, amount: p.amount + 9n }], [p, p]]) { no({ goes: said.goes.flatMap((x, j) => i === j ? other : [x]) }); tried++ }
    }
    for (const [i, s] of said.destroys.entries()) { no({ destroys: said.destroys.filter((_x, j) => i !== j) }); tried++; no({ destroys: [...said.destroys, s] }) }
    for (const [i, n] of said.nets.entries()) for (const side of ['gives', 'gets'] as const) if (n[side].length > 0) { no({ nets: said.nets.map((x, j) => i === j ? { ...x, [side]: [] } : x) }); tried++ }
    no({ concerns: 1 }); no({ ambiguous: true })
    expect(tried).toBeGreaterThan(0)
  })
  it('refuses an ask that lets go more than its cap, or of what its cap doesn\'t name', () => {
    const { deal, ...rest } = draft(deals['out of an account that is asked']!), said = honest({ deal, ...rest })
    const capped = (maxGives: Deal['asks'][number]['maxGives']) => mayAsk({ ...deal, asks: deal.asks.map(a => ({ ...a, maxGives })) }, [me], find, all, said)
    expect([capped([{ of: usd.resourceId, max: 7n }]), capped([{ of: usd.resourceId, max: 6n }]), capped([{ of: gold.resourceId, max: 99n }]), capped([])]).toEqual([true, false, false, false])
  })
  it('refuses a program that it can\'t read, unless laws are known of it and a cap holds it', () => {
    const { deal, ...rest } = draft({ asks: [{ at: joint.at, program: new Uint8Array(32).fill(3), input: new Uint8Array([1]), maxGives: [] }], signers: [me] }), said = { ...honest({ deal, ...rest }), concerns: 0 }
    const lawful: Known = { ...find, lawsOf: () => [{ id: 'aa'.repeat(32), name: 'x', sentence: 'x', mode: 'proved' }] }, uncapped = { ...deal, asks: deal.asks.map(a => ({ ...a, maxGives: null })) }
    expect([mayAsk(deal, [me], find, all, said), mayAsk(deal, [me], lawful, all, said), mayAsk(uncapped, [me], lawful, all, said)]).toEqual([false, true, false])
    // Nobody answers for an ask to which they don't speak
    expect(mayAsk(deal, [me], find, () => false, said)).toBe(true)
  })
  it('refuses a known program whose words can\'t be read', () => {
    const { deal, ...rest } = draft({ asks: [newAccount(account.id, rules(group(1, me)))], signers: [me] }), said = honest({ deal, ...rest })
    expect(mayAsk(deal, [me], find, all, said)).toBe(true)
    expect(mayAsk({ ...deal, asks: deal.asks.map(a => ({ ...a, input: new Uint8Array([255]) })) }, [me], find, all, said)).toBe(false)
  })
})
