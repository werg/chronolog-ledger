import { describe, expect, it } from 'vitest'
import { encodeLedgerCbor, equalBytes, toCbor, type Deal } from '@chronolog-ledger/core'
import { acting, asset, defineAsset, drawUp, mayAsk, newAccount, group, pay, reviewIntent, rules, sheet, terms, type IntentPlan, type Known, type Shown } from '@chronolog-ledger/kit'
import { program, TEST_LEDGER, testSigner } from '@chronolog-ledger/kit/testing'

/** What a window says, and what the last look makes of it where it left something out. */
const [me, bob, eve] = ['me', 'bob', 'eve'].map(n => testSigner(n).principalId) as [Uint8Array, Uint8Array, Uint8Array], account = program('account'), under = program('terms')
const find: Known = { isAccount: p => equalBytes(p, account.id), isTerms: p => equalBytes(p, under.id) }
const usd = asset(TEST_LEDGER, bob, { name: 'usd' }), gold = asset(TEST_LEDGER, bob, { name: 'gold' }), joint = { at: new Uint8Array(32).fill(5), program: account.id }
const draft = (plan: IntentPlan) => drawUp(TEST_LEDGER, { once: { id: new Uint8Array(32) }, ...plan }, () => ({ fuel: 1000, uses: [], signers: [] }))
const all = () => true, readable: Known = { ...find, wordsOf: () => null }
/** As an honest window writes it. */
function honest(what: ReturnType<typeof draft>, find = readable): Shown {
  const asked = what.deal.asks.map(a => a.at), r = reviewIntent(what, [me, ...asked], find)
  const nets = [[me], ...asked.map(a => [a])].map(of => { const { gives, receives } = sheet(r.lines, of); return { of, gives, gets: receives } })
  return { goes: r.pays, destroys: r.destroys, nets, concerns: r.concerns.length, ambiguous: false, told: r.asks.flatMap((a, ask) => (a.told ?? []).map(t => ({ ask, ...t }))), mayLeave: r.asks.flatMap((a, ask) => a.mayLeave.map(l => ({ ask, ...l }))), statements: [], shows: what.deal.shows,
    heard: what.deal.asks.map((a, ask) => ({ ask, signers: a.forSigners ?? what.deal.signers, accounts: a.forSigners ? [] : what.deal.asks.slice(0, ask).map(x => x.at) })),
    wants: r.wants, reads: what.deal.asks.flatMap((a, ask) => a.reads.map(k => ({ ask, ...k }))), salts: what.deal.asks.flatMap((a, ask) => a.first ? [{ ask, salt: a.first.salt }] : []) }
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
    for (const w of said.wants) for (const wants of [said.wants.filter(x => x !== w), said.wants.map(x => x === w ? { ...w, to: eve } : x)]) { no({ wants }); tried++ }
    if (said.salts.length > 0) no({ salts: [] })
    no({ concerns: 1 }); no({ ambiguous: true })
    expect(tried).toBeGreaterThan(0)
  })
  it('refuses an ask that lets go more than its cap, or of what its cap doesn\'t name', () => {
    const { deal, ...rest } = draft(deals['out of an account that is asked']!), said = honest({ deal, ...rest })
    const capped = (maxGives: Deal['asks'][number]['maxGives']) => mayAsk({ ...deal, asks: deal.asks.map(a => ({ ...a, maxGives })) }, [me], find, all, said)
    expect([capped([{ of: usd.resourceId, max: 7n }]), capped([{ of: usd.resourceId, max: 6n }]), capped([{ of: gold.resourceId, max: 99n }]), capped([])]).toEqual([true, false, false, false])
  })
  it('lets a contract be asked that it can\'t read once all that it is told and all that it could let go stand there', () => {
    const at = joint.at, input = encodeLedgerCbor(toCbor({ kind: 'accept', order: 5n, who: me })), first = encodeLedgerCbor(toCbor([1n, 2n]))
    const ask = { at, program: new Uint8Array(32).fill(3), input, first: { salt: eve, input: first }, pays: [{ of: usd.resourceId, to: eve }], maxGives: [{ of: usd.resourceId, max: 7n }], reads: [{ at: bob, key: new Uint8Array([1]) }] }
    const drawn = draft({ asks: [ask], signers: [me] }), deal: Deal = { ...drawn.deal, from: [{ kind: 'account', owner: at, resourceId: usd.resourceId }, { kind: 'account', owner: bob, resourceId: gold.resourceId }], shows: 9 }, what = { ...drawn, deal }, said = honest(what)
    expect([said.told.map(t => t.part), said.mayLeave]).toEqual([['first', 'input'], [{ ask: 0, of: usd.resourceId, made: false, to: [eve], most: 7n }]])
    const may = (x: Partial<Shown>, of = deal) => mayAsk(of, [me], find, all, { ...said, ...x })
    expect(may({})).toBe(true)
    // Any line that is gone, changed or said twice, and any part that isn't there
    for (const [i, t] of said.told.entries()) {
      expect(may({ told: said.told.filter(x => x !== t) })).toBe(false)
      for (const [j, l] of t.lines.entries()) for (const lines of [t.lines.filter(x => x !== l), t.lines.flatMap(x => x === l ? [l, l] : [x]), ...l.leaf.kind === 'uint' ? [t.lines.map((x, n) => n === j ? { ...l, leaf: { kind: 'uint' as const, n: 6n } } : x)] : []]) {
        expect(may({ told: said.told.map((x, n) => n === i ? { ...x, lines } : x) }), `${t.part} ${j}`).toBe(false)
      }
    }
    // And what it could let go: more than is said, of something else, to somebody else, or all that it has
    const [limit] = said.mayLeave, [only] = deal.asks
    for (const mayLeave of [[], [{ ...limit!, most: 6n }], [{ ...limit!, most: null }], [{ ...limit!, to: [] }], [{ ...limit!, to: [bob] }], [{ ...limit!, of: gold.resourceId }], [limit!, { ...limit!, of: gold.resourceId }], [{ ...limit!, made: true }]]) expect(may({ mayLeave })).toBe(false)
    for (const more of [{ maxGives: null }, { pays: [...only!.pays, { of: usd.resourceId, to: bob }] }]) expect(may({}, { ...deal, asks: [{ ...only!, ...more }] })).toBe(false)
    expect(may({}, { ...deal, from: [...deal.from, { kind: 'account', owner: at, resourceId: gold.resourceId }], asks: [{ ...only!, maxGives: null }] })).toBe(false)
    // No limit at all is no reason not to ask, where that stands there
    const open = { ...deal, asks: [{ ...only!, maxGives: null }] }
    expect(may({ mayLeave: [{ ...limit!, most: null }] }, open)).toBe(true)
    // What it alone is shown, what it rests on and what may be added
    expect([may({}, { ...deal, asks: [{ ...only!, brings: bob }] }), may({}, { ...deal, statements: [bob] }), may({ shows: 0 })]).toEqual([false, false, false])
    // What else it is told: the number in its id, and of whose state it is shown a row
    expect([{ salts: [] }, { salts: [{ ask: 0, salt: bob }] }, { reads: [] }, { reads: [{ ask: 0, at: bob, key: new Uint8Array([2]) }] }, { reads: [{ ask: 0, at: eve, key: new Uint8Array([1]) }] }].map(x => may(x))).toEqual([false, false, false, false, false])
    // That their signature doesn't count there makes nothing of it less
    const unheard = { ...deal, asks: [{ ...only!, forSigners: [] }] }, look = (x: Partial<Shown>) => mayAsk(unheard, [me], find, () => false, { ...said, heard: [{ ask: 0, signers: [], accounts: [] }], ...x })
    expect([look({}), look({ told: [] }), look({ mayLeave: [] })]).toEqual([true, false, false])
    // Nor may the screen say that somebody's word counts which doesn't, or the other way round
    expect([[], [{ ask: 0, signers: [eve], accounts: [] }], [{ ask: 0, signers: [], accounts: [bob] }], [{ ask: 0, signers: [me], accounts: [] }]].map(heard => look({ heard }))).toEqual([false, false, false, false])
    // Laws known of it are no way around that
    expect(mayAsk(deal, [me], { ...find, lawsOf: () => [{ id: 'aa'.repeat(32), name: 'x', sentence: 'x', mode: 'proved' }] }, all, { ...said, told: [] })).toBe(false)
  })
  it('wants what accounts are asked as it stands, where a contract is told it too', () => {
    const what = draft({ asks: [acting(joint, { signers: [me] }, { notes: { n: new Uint8Array([1]) } }), { at: eve, program: new Uint8Array(32).fill(3), input: encodeLedgerCbor(toCbor(1n)) }], signers: [me] }), said = honest(what)
    expect(said.told.map(t => t.part)).toEqual(['input', 'input'])
    expect([said.told, said.told.slice(0, 1), said.told.slice(1)].map(told => mayAsk(what.deal, [me], find, all, { ...said, told }))).toEqual([true, false, false])
  })
  it('refuses a known program whose words can\'t be read', () => {
    const { deal, ...rest } = draft({ asks: [newAccount(account.id, rules(group(1, me)))], signers: [me] }), said = honest({ deal, ...rest })
    expect(mayAsk(deal, [me], find, all, said)).toBe(true)
    expect(mayAsk({ ...deal, asks: deal.asks.map(a => ({ ...a, input: new Uint8Array([255]) })) }, [me], find, all, said)).toBe(false)
  })
})
