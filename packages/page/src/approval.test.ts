import { describe, expect, it } from 'vitest'
import { codec, rowId, toHex, type Definition, type LaidRow } from '@chronolog-ledger/core'
import { acting, asideTerms, asset, byRight, change, decide, defineAsset, drawUp, forDays, freeze, group, idOf, join, newAccount, newContract, pay, payAll, release, right, rules, sell, setAside, signStatement, takeFrom, unitOf, type IntentPlan, type LedgerId } from '@chronolog-ledger/kit'
import { program, TEST_LEDGER, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import { describe as words, type Lookup } from './approval.js'

const [me, bob, page] = ['me', 'bob', 'page'].map(n => testSigner(n).principalId) as [Uint8Array, Uint8Array, Uint8Array], account = program('account')
const usd = asset(TEST_LEDGER, bob, { name: 'usd', decimals: 2 }), art = asset(TEST_LEDGER, bob, { name: 'art', kind: 'non-fungible' }), $ = (amount: bigint) => ({ resourceId: usd.resourceId, amount })
const draft = (ledger: LedgerId, plan: IntentPlan) => drawUp(ledger, { once: { id: new Uint8Array(32) }, ...plan }, () => ({ fuel: 1000, uses: [], signers: [] }))
const joint = { at: new Uint8Array(32).fill(5), program: account.id }, unit = new Uint8Array(32).fill(1)
function shown(plan: IntentPlan, { who = me, rows = {}, names = { usd: 'usd', art: 'art' } }: { who?: Uint8Array; rows?: Record<string, LaidRow>; names?: Partial<Record<'usd' | 'art', string>> } = {}) {
  const known = new Map<string, { definition: Definition; unit?: Uint8Array; name?: string }>([
    [toHex(usd.resourceId), { definition: usd.definition, name: names.usd! }], [toHex(art.resourceId), { definition: art.definition, name: names.art! }], [toHex(unitOf(art.resourceId, unit).resourceId), { definition: art.definition, unit, name: names.art! }]])
  const look: Lookup = { asset: id => { const a = known.get(id); if (!a) throw new Error('no asset ' + id); return a }, row: id => { const r = rows[id]; if (!r) throw new Error('no row'); return r } }
  const w = words(draft(TEST_LEDGER, plan), who, [account.id], look)
  return { ...w, all: w.facts.map(([k, v]) => `${k}: ${v}`) }
}

describe('a transaction in the approval window', () => {
  it('says what leaves somebody, to whom, and in which asset', () => {
    const w = shown(pay({ from: me, to: bob, ...$(1250n) }))
    expect([w.title, w.yes, w.warnings]).toEqual(['Pay 12.5 “usd” [1]?', 'Pay 12.5 “usd” [1]', []])
    expect(w.all).toEqual(expect.arrayContaining(['You give: 12.5 “usd” [1]', `Goes to: ${toHex(bob)}: 12.5 “usd” [1]`, `Asset [1]: ${toHex(usd.resourceId)}, made by ${toHex(bob)}`]))
    expect(shown(payAll(me, [{ to: bob, ...$(1n) }, { to: page, ...$(2n) }])).title).toBe('Sign this transaction?')
  })
  it('says what leaves an account that is asked, though nobody says that it is theirs', () => {
    const w = shown(pay({ from: acting(joint, { signers: [me] }), to: bob, ...$(500n) }))
    expect(w.all).toEqual(expect.arrayContaining([`Leaves an account: ${toHex(joint.at)}: 5 “usd” [1]`, `Goes to: ${toHex(bob)}: 5 “usd” [1], from the account ${toHex(joint.at)}`, `In the account: ${toHex(joint.at)}`]))
    // Its title is the payment only where that is all
    const noted = shown(pay({ from: acting(joint, { signers: [me] }, { notes: { hello: new Uint8Array([72, 105]) } }), to: bob, ...$(500n) }))
    expect([w.title, noted.title]).toEqual(['Pay 5 “usd” [1]?', 'Sign this transaction?'])
  })
  it('says a page\'s name for an asset as the page\'s, unless it is the one the asset was made with', () => {
    const w = shown(pay({ from: me, to: bob, ...$(100n) }), { names: { usd: 'nothing at all' } })
    expect([w.title, w.words]).toEqual(['Pay 1 of asset [1]?', [{ who: 'The page calls asset [1]', text: 'nothing at all' }]])
    // Nor may an issuer's name look like what the window writes itself
    const forged = 'usd” [2] “', fake = asset(TEST_LEDGER, bob, { name: forged }), look: Lookup = { asset: () => ({ definition: fake.definition, name: forged }), row: () => { throw new Error('no row') } }
    const said = words(draft(TEST_LEDGER, pay({ from: me, to: bob, resourceId: fake.resourceId, amount: 1n })), me, [account.id], look)
    expect([said.title, said.words]).toEqual(['Pay 1 of asset [1]?', [{ who: 'The page calls asset [1]', text: forged }]])
  })
  it('says what an allowance lets a page take, and asks about none without a limit', () => {
    const allow = (more: object) => decide(joint, { signers: [me] }, { rights: [right(unit, usd.resourceId, page, more)] })
    expect(shown(allow({ period: { ms: 86_400_000n, amount: 500n }, once: 100n })).all).toContain(`New right: ${toHex(page)} may take at most 1 “usd” [1] at a time and 5 “usd” [1] every day, until you end it`)
    expect(() => shown(allow({}))).toThrow('without any limit')
    // The same for what an account begins with, which they sign for as much
    const begins = (more: object) => ({ asks: [newAccount(account.id, rules(group(1, me)), { rights: [right(unit, usd.resourceId, page, more)] })], signers: [me] })
    expect(shown(begins({ total: 500n })).all).toContain(`New right: ${toHex(page)} may take at most 5 “usd” [1] in all, until you end it`)
    expect(() => shown(begins({}))).toThrow('without any limit')
  })
  it('says whom it freezes, in what and why, and who can do that to an asset', () => {
    const note = asset(TEST_LEDGER, bob, { name: 'note', freezer: me }), why = new Uint8Array(32).fill(9), look: Lookup = { asset: () => ({ definition: note.definition, name: 'note' }), row: () => { throw new Error('no row') } }
    const says = (plan: IntentPlan) => { const w = words(draft(TEST_LEDGER, plan), me, [account.id], look); return { ...w, all: w.facts.map(([k, v]) => `${k}: ${v}`) } }
    const w = says(freeze([{ owner: page, resourceId: note.resourceId, reason: why }], me))
    expect([w.title, w.yes]).toEqual(['Sign this transaction?', 'Sign this transaction'])
    expect(w.all).toContain(`Freezes: what ${toHex(page)} has of “note” [1]. The reason is the text with the hash ${toHex(why)}`)
    expect(w.all.find(x => x.startsWith('Asset [1]'))).toMatch(/you can freeze what others have of it$/iu)
    expect(says(release([{ owner: page, resourceId: note.resourceId, reason: why }], me)).all.find(x => x.startsWith('Releases'))).toContain(toHex(page))
  })
  it('says what the rules of the ledger are told beside the deal: another money book, and which rules it is good under', () => {
    const w = shown({ signers: [me], book: true, rules: unit })
    expect([w.title, w.yes]).toEqual(['Sign this transaction?', 'Sign this transaction'])
    expect(w.all).toEqual(expect.arrayContaining([expect.stringMatching(/^Announces: the money book that the rules of the ledger name/u), 'If the rules of the ledger change: this counts no more']))
    expect(shown({ signers: [me] }).all.some(x => x.startsWith('Announces'))).toBe(false)
  })
  it('warns of everybody who could then empty the account without this window', () => {
    const own = rules(group(1, me, page)), warned = [`${toHex(page)} can empty this account`]
    for (const plan of [{ asks: [newAccount(account.id, own)], signers: [me] }, change(joint, { signers: [me] }, own), join(joint, { signers: [me] }, { who: page, weight: 1n })]) {
      const { warnings } = shown(plan)
      expect(warnings!.map(w => warned.some(x => w.includes(x)))).toEqual([true])
    }
    // Neither can do it alone there
    expect(shown(change(joint, { signers: [me] }, rules(group(2, me, page)))).warnings).toEqual([])
    expect(shown(change(joint, { signers: [me] }, rules(group(1, page)))).warnings).toHaveLength(2)
  })
  it('says the terms of what is set aside, sold and taken', () => {
    const l = new TestLedger([testSigner('me'), testSigner('bob')], {})
    l.apply(defineAsset(art, bob, [{ to: bob, unit }]))
    const up = sell({ from: bob, sum: unitOf(art.resourceId, unit), price: $(6000n), until: forDays(1) }), t = l.sign(up), id = rowId(idOf(t), 0)
    l.submit(t)
    const row = l.state.lying(id)!, buy = takeFrom({ rowId: id, row }, 1n, me)
    expect(shown(buy, { rows: { [toHex(id)]: row } }).all).toEqual(expect.arrayContaining(['You give: 60 “usd” [1]', 'You get: one unit of “art” [2]']))
    expect(() => shown(buy)).toThrow('no row')
    expect(shown(up, { who: bob }).all.find(x => x.startsWith('You set aside'))).toMatch(/one unit of “art” \[\d\]: anybody may take it, for at least 60 “usd” \[\d\], for 1 day/u)
    expect(shown(setAside({ from: me, sum: $(100n), by: bob, only: bob, until: forDays(3) })).all).toContain(`You set aside: 1 “usd” [1]: ${toHex(bob)} may take it, only for ${toHex(bob)}, for 3 days`)
    const standing = { nextMs: 1_800_000_000_000n, periodMs: 86_400_000n, perPeriod: 50n }
    expect(shown(setAside({ from: me, sum: $(1000n), by: bob, until: forDays(30), standing })).all)
      .toContain(`You set aside: 10 “usd” [1]: ${toHex(bob)} may take it, for 30 days; others get no more than 0.5 “usd” [1] of it every day, the first time from 2027-01-15 08:00:00 UTC`)
    expect(shown(setAside({ from: me, sum: $(1000n), by: bob, until: forDays(30), lanes: 4 })).all).toContain(`You set aside: 10 “usd” [1]: ${toHex(bob)} may take it, for 30 days; in 4 parts that can be taken apart from each other`)
  })
  it('says what goes into an account that is asked, which can be a stranger\'s', () => {
    // Mallory's account, which counts Alice among its members so that her signature is enough. The page asks it to keep a note, and puts a payment beside that
    const [alice, mallory] = [testSigner('me'), testSigner('mallory')], coin = asset(TEST_LEDGER, mallory.principalId, { name: 'usd', decimals: 2 }), all = { resourceId: coin.resourceId, amount: 100_000n }
    const l = new TestLedger([alice, mallory], { assets: [coin], accounts: [{ owner: me, ...all }] })
    const [theirs] = l.apply({ asks: [newAccount(account.id, rules(group(1, me, mallory.principalId)))], signers: [mallory.principalId] }), trap = { at: theirs!, program: account.id }
    const plan: IntentPlan = { ...pay({ from: me, to: theirs!, ...all }), asks: [acting(trap, { signers: [me] }, { notes: { hello: new Uint8Array([72, 105]) } })] }
    const w = words(draft(TEST_LEDGER, plan), me, [account.id], { asset: () => ({ definition: coin.definition, name: 'usd' }), row: () => { throw new Error('no row') } })
    expect([w.title, w.facts.map(([k, v]) => `${k}: ${v}`)]).toEqual(['Sign this transaction?', expect.arrayContaining(['You give: 1000 “usd” [1]', `Comes into an account: ${toHex(theirs!)}: 1000 “usd” [1]`, `Goes to: the account ${toHex(theirs!)}: 1000 “usd” [1]`])])
    // The ledger does carry it out, and the money is Mallory's
    l.apply(plan)
    l.apply(pay({ from: acting(trap, { signers: [mallory.principalId] }), to: mallory.principalId, ...all }))
    expect([l.balance(me, coin), l.balance(mallory, coin)]).toEqual([0n, 100_000n])
  })
  it('doesn\'t count as theirs what somebody may take back, and says who may', () => {
    const back = { terms: { ...asideTerms({ sum: $(1000n), by: 'me', until: forDays(9) }) }, form: null }, lent = { from: { owner: bob, resourceId: usd.resourceId }, amount: 1000n, to: me, by: bob, laid: back }
    const w = shown({ takes: [...pay({ from: me, to: bob, ...$(1000n) }).takes!, lent] })
    expect(w.all).toEqual(expect.arrayContaining(['You give: 10 “usd” [1]', `Laid for you, under terms: 10 “usd” [1]: ${toHex(bob)} may take it, for 9 days`]))
    expect(w.all.filter(x => x.startsWith('You get'))).toEqual([])
  })
  it('asks nobody about what it can\'t explain', () => {
    expect(() => shown({ asks: [newContract(account.id, new Uint8Array([1]))], signers: [me] })).toThrow('a program that this window doesn\'t know')
    expect(() => shown(decide({ at: me, program: account.id }, { signers: [me] }, {}))).toThrow('can\'t be read')
    const other = { at: joint.at, program: new Uint8Array(32).fill(3) }
    expect(() => shown({ asks: [{ ...other, input: new Uint8Array() }], signers: [me] })).toThrow('a program that this window doesn\'t know')
    expect(() => shown(pay({ from: bob, to: me, ...$(1n) }))).toThrow('doesn\'t need your signature')
    expect(() => shown({ ...pay({ from: me, to: bob, ...$(1n) }), statements: [signStatement(TEST_LEDGER, unit, codec.id, unit, [testSigner('bob')])] })).toThrow('can\'t show')
    expect(() => shown({ asks: [byRight(joint, { signers: [me] }, usd.resourceId, unit, { uses: 5n })] })).toThrow('uses a right for something')
  })
  it('enforces per-ask signature scoping via forSigners (Spec 18 §6)', () => {
    const [alice, mallory] = [testSigner('me'), testSigner('mallory')]
    const coin = asset(TEST_LEDGER, mallory.principalId, { name: 'usd', decimals: 2 }), sum = { resourceId: coin.resourceId, amount: 500n }
    const l = new TestLedger([alice, mallory], { assets: [coin], accounts: [{ owner: me, resourceId: coin.resourceId, amount: 1000n }] })
    const [theirs] = l.apply({ asks: [newAccount(account.id, rules(group(1, me, mallory.principalId)))], signers: [mallory.principalId] }), trap = { at: theirs!, program: account.id }
    // Mallory's ask is scoped to `forSigners: [mallory]` (excluding `me`), so `me`'s signature never speaks to it:
    // even if Mallory's ask has an unknown program, `approval.ts` can safely explain `me`'s payment without trusting Mallory's contract!
    const strangerProg = new Uint8Array(32).fill(9)
    const plan: IntentPlan = {
      ...pay({ from: me, to: bob, ...sum }),
      asks: [{ at: theirs!, program: strangerProg, input: new Uint8Array([1, 2]), signers: [mallory.principalId], forSigners: [mallory.principalId] }],
    }
    const w = words(draft(TEST_LEDGER, plan), me, [account.id], { asset: () => ({ definition: coin.definition, name: 'usd' }), row: () => { throw new Error('no row') } })
    expect(w.facts.map(([k, v]) => `${k}: ${v}`)).toContain(`Other account (not signed by you): ${toHex(theirs!)}`)
    // And on the ledger kernel itself, an ask with `forSigners: []` hides `me` from `account.wasm`, so `account.wasm` refuses!
    const scopedRefusal = l.run(l.sign({
      ...pay({ from: me, to: mallory.principalId, ...sum }),
      asks: [{ ...acting(trap, { signers: [me] }, { notes: { n: new Uint8Array([1]) } }), forSigners: [] }],
    }))
    expect(scopedRefusal.ok).toBe(false)
  })
})
