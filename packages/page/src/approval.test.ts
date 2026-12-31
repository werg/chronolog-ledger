import { describe, expect, it } from 'vitest'
import { codec, Deal, Own, toHex, type Definition } from '@chronolog-ledger/core'
import { acting, asset, byRight, change, decide, defineAsset, drawUp, freeze, group, join, newAccount, newContract, openPlan, pay, payAll, personOf, release, right, rules, say, signStatement, terms, unitOf, unsay, type IntentPlan, type LedgerId } from '@chronolog-ledger/kit'
import { program, TEST_LEDGER, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import { describe as words, transactionKind, type Lookup, type Readable } from './approval.js'

const [me, bob, page] = ['me', 'bob', 'page'].map(n => testSigner(n).principalId) as [Uint8Array, Uint8Array, Uint8Array], account = program('account'), under = program('terms'), known = { accounts: [account.id], terms: [under.id] }
const usd = asset(TEST_LEDGER, bob, { name: 'usd', decimals: 2 }), art = asset(TEST_LEDGER, bob, { name: 'art', kind: 'non-fungible' }), $ = (amount: bigint) => ({ resourceId: usd.resourceId, amount })
const draft = (ledger: LedgerId, plan: IntentPlan) => drawUp(ledger, { once: { id: new Uint8Array(32) }, ...plan }, () => ({ fuel: 1000, uses: [], signers: [] }))
const joint = { at: new Uint8Array(32).fill(5), program: account.id }, unit = new Uint8Array(32).fill(1)
function shown(plan: IntentPlan, { who = me, names = { usd: 'usd', art: 'art' }, programs = known }: { who?: Uint8Array; names?: Partial<Record<'usd' | 'art', string>>; programs?: Readable } = {}) {
  const assets = new Map<string, { definition: Definition; unit?: Uint8Array; name?: string }>([
    [toHex(usd.resourceId), { definition: usd.definition, name: names.usd! }], [toHex(art.resourceId), { definition: art.definition, name: names.art! }], [toHex(unitOf(art.resourceId, unit).resourceId), { definition: art.definition, unit, name: names.art! }]])
  const look: Lookup = { asset: id => { const a = assets.get(id); if (!a) throw new Error('no asset ' + id); return a } }
  const w = words(draft(TEST_LEDGER, plan), who, programs, look)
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
    const forged = 'usd” [2] “', fake = asset(TEST_LEDGER, bob, { name: forged }), look: Lookup = { asset: () => ({ definition: fake.definition, name: forged }) }
    const said = words(draft(TEST_LEDGER, pay({ from: me, to: bob, resourceId: fake.resourceId, amount: 1n })), me, known, look)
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
    // What it may reserve is said too, and it is nothing to approve where the program that would hold it is unknown
    const reserves = (program: Uint8Array) => allow({ to: bob, total: 500n, holds: { ms: 7n * 86_400_000n, program } })
    expect(shown(reserves(under.id)).all).toContain(`New right: ${toHex(page)} may take at most 5 “usd” [1] in all, only for ${toHex(bob)}, and may reserve it for them for up to 7 days, until you end it`)
    expect(() => shown(reserves(account.id))).toThrow('doesn\'t know')
  })
  it('says whom it freezes, in what and why, and who can do that to an asset', () => {
    const note = asset(TEST_LEDGER, bob, { name: 'note', freezer: me }), why = new Uint8Array(32).fill(9), look: Lookup = { asset: () => ({ definition: note.definition, name: 'note' }) }
    const says = (plan: IntentPlan) => { const w = words(draft(TEST_LEDGER, plan), me, known, look); return { ...w, all: w.facts.map(([k, v]) => `${k}: ${v}`) } }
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
    const offer = terms.aside(under.id, terms.sale({ owner: bob, sum: unitOf(art.resourceId, unit), price: $(6000n), until: terms.forDays(1) })), up = terms.setAside(offer, bob)
    l.apply(up)
    const buy = terms.takeAside(offer, 1n, { taker: me, by: { signers: [me] } })
    expect(shown(buy).all).toEqual(expect.arrayContaining(['You give: 60 “usd” [1]', 'You get: one unit of “art” [2]']))
    // A window that can't read the terms asks nobody
    expect(() => shown(buy, { programs: { ...known, terms: [] } })).toThrow('a program that this window doesn\'t know')
    const aside = (t: terms.Terms, who = me) => shown(terms.setAside(terms.aside(under.id, t), who), { who }).all.filter(x => x.startsWith('You set aside'))
    expect(shown(up, { who: bob }).all.find(x => x.startsWith('You set aside'))).toMatch(/^You set aside: one unit of “art” \[\d\] in the account [0-9a-f]{64}: anybody may take it, for at least 60 “usd” \[\d\] for all of it, for 1 day$/u)
    const said = (amount: string, what: string) => [expect.stringMatching(new RegExp(`^You set aside: ${amount} “usd” \\[1\\] in the account [0-9a-f]{64}: ${toHex(bob)} may take it, ${what}$`, 'u'))]
    expect(aside(terms.said({ owner: me, of: usd.resourceId, amount: 100n, takers: [bob], to: bob, until: terms.forDays(3) }))).toEqual(said('1', `only to ${toHex(bob)}, for 3 days`))
    expect(aside(terms.said({ owner: me, of: usd.resourceId, amount: 1000n, takers: [bob], until: terms.forDays(30), period: { ms: 86_400_000n, amount: 50n }, fromMs: 1_800_000_000_000n })))
      .toEqual(said('10', 'no more than 0\\.5 “usd” \\[1\\] every day, from 2027-01-15 08:00:00 UTC, for 30 days'))
    // In four accounts that can be taken apart from each other, each is said
    const lanes = [1, 2, 3, 4].map(() => terms.setAside(terms.aside(under.id, terms.said({ owner: me, of: usd.resourceId, amount: 250n, takers: [bob], until: terms.forDays(30) })), me))
    const four = shown({ asks: lanes.flatMap(p => p.asks!), gives: lanes.flatMap(p => p.gives!) }).all
    expect(four).toContain('You give: 10 “usd” [1]')
    expect(four.filter(x => x.startsWith('You set aside'))).toEqual(Array(4).fill(said('2\\.5', 'for 30 days')[0]))
  })
  it('says what goes into an account that is asked, which can be a stranger\'s', () => {
    // Mallory's account, which counts Alice among its members so that her signature is enough. The page asks it to keep a note, and puts a payment beside that
    const [alice, mallory] = [testSigner('me'), testSigner('mallory')], coin = asset(TEST_LEDGER, mallory.principalId, { name: 'usd', decimals: 2 }), all = { resourceId: coin.resourceId, amount: 100_000n }
    const l = new TestLedger([alice, mallory], { assets: [coin], accounts: [{ owner: me, ...all }] })
    const [theirs] = l.apply({ asks: [newAccount(account.id, rules(group(1, me, mallory.principalId)))], signers: [mallory.principalId] }), trap = { at: theirs!, program: account.id }
    const plan: IntentPlan = { ...pay({ from: me, to: theirs!, ...all }), asks: [acting(trap, { signers: [me] }, { notes: { hello: new Uint8Array([72, 105]) } })] }
    const w = words(draft(TEST_LEDGER, plan), me, known, { asset: () => ({ definition: coin.definition, name: 'usd' }) })
    expect([w.title, w.facts.map(([k, v]) => `${k}: ${v}`)]).toEqual(['Sign this transaction?', expect.arrayContaining(['You give: 1000 “usd” [1]', `Comes into an account: ${toHex(theirs!)}: 1000 “usd” [1]`, `Goes to: the account ${toHex(theirs!)}: 1000 “usd” [1]`])])
    // The ledger does carry it out, and the money is Mallory's
    l.apply(plan)
    l.apply(pay({ from: acting(trap, { signers: [mallory.principalId] }), to: mallory.principalId, ...all }))
    expect([l.balance(me, coin), l.balance(mallory, coin)]).toEqual([0n, 100_000n])
  })
  it('doesn\'t count as theirs what somebody may take back, and says who may', () => {
    const back = terms.aside(under.id, terms.said({ owner: me, of: usd.resourceId, amount: 1000n, takers: [bob], until: terms.forDays(9) })), lent = terms.setAside(back, bob)
    const w = shown({ asks: lent.asks!, gives: [...pay({ from: me, to: bob, ...$(1000n) }).gives!, ...lent.gives!] })
    expect(w.all).toEqual(expect.arrayContaining(['You give: 10 “usd” [1]', expect.stringContaining(`10 “usd” [1] in the account ${toHex(back.at)}: ${toHex(bob)} may take it, for 9 days`)]))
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
  it('shows the waiting plan inside `say`, refuses unsafe or unreadable ones, and shows `unsay`', () => {
    const word = new Uint8Array(32).fill(7), untilMs = 1_800_000_000_000n
    const waiting = openPlan(word, draft(TEST_LEDGER, { ...pay({ from: acting(joint, {}, { word }), to: bob, ...$(500n) }), validUntilMs: untilMs }))
    const w = shown(say(joint, { signers: [me] }, waiting))
    expect(w.all).toEqual(expect.arrayContaining([
      `Agrees to a waiting plan: ${toHex(word)}, until 2027-01-15 08:00:00 UTC`,
      `Waiting plan — Leaves an account: ${toHex(joint.at)}: 5 “usd” [1]`,
      `Waiting plan — Goes to: ${toHex(bob)}: 5 “usd” [1], from the account ${toHex(joint.at)}`,
    ]))
    // `unsay` states clearly which waiting plan is withdrawn
    expect(shown(unsay(joint, { signers: [me] }, word)).all).toContain(`Withdraws your word from a waiting plan: ${toHex(word)}`)
    // A waiting plan that grants an unlimited right or asks an unknown program MUST be refused
    const badRight = openPlan(word, draft(TEST_LEDGER, { ...decide(joint, {}, { rights: [right(unit, usd.resourceId, page)] }), validUntilMs: untilMs }))
    expect(() => shown(say(joint, { signers: [me] }, badRight))).toThrow('without any limit')
    const unknownProg = openPlan(word, draft(TEST_LEDGER, { asks: [{ at: joint.at, program: new Uint8Array(32).fill(3), input: new Uint8Array() }], signers: [me], validUntilMs: untilMs }))
    expect(() => shown(say(joint, { signers: [me] }, unknownProg))).toThrow('doesn\'t know')
    // Nested `say` inside `say` is refused
    const nested = openPlan(word, draft(TEST_LEDGER, { ...say(joint, { signers: [me] }, waiting), validUntilMs: untilMs }))
    expect(() => shown(say(joint, { signers: [me] }, nested))).toThrow('another waiting plan')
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
    const w = words(draft(TEST_LEDGER, plan), me, known, { asset: () => ({ definition: coin.definition, name: 'usd' }) })
    expect(w.facts.map(([k, v]) => `${k}: ${v}`)).toContain(`Other account (not signed by you): ${toHex(theirs!)}`)
    // And on the ledger kernel itself, an ask with `forSigners: []` hides `me` from `account.wasm`, so `account.wasm` refuses!
    const scopedRefusal = l.run(l.sign({
      ...pay({ from: me, to: mallory.principalId, ...sum }),
      asks: [{ ...acting(trap, { signers: [me] }, { notes: { n: new Uint8Array([1]) } }), forSigners: [] }],
    }))
    expect(scopedRefusal.ok).toBe(false)
  })
  it('closes approval spoofing gaps: say forSigners, bearer self-transfer, ambiguous terms, personOf open terms, plain title, and input validation', async () => {
    const untilMs = 1_760_000_000_000n, word = new Uint8Array(32).fill(8), attacker = testSigner('attacker').principalId
    // 1. Waiting plan inside `say` cannot use `forSigners: [attacker]` to hide an unknown program or unlimited right
    const badSay = openPlan(word, draft(TEST_LEDGER, {
      asks: [{ at: joint.at, program: new Uint8Array(32).fill(3), input: new Uint8Array(), signers: [attacker], forSigners: [attacker] }],
      signers: [attacker], validUntilMs: untilMs,
    }))
    expect(() => shown(say(joint, { signers: [me] }, badSay))).toThrow('doesn\'t know')

    // 2. Self-transfer bearer key-asset is surfaced as `Shows you hold`
    const selfPay = shown(pay({ from: me, to: me, ...$(500n) }))
    expect(selfPay.all).toContain('Shows you hold: 5 “usd” [1]')
    expect(selfPay.title).toBe('Sign this transaction?')

    // 3. `terms` take with decoy `pays[0]` raises `ambiguous-terms` and is rejected
    const offer = terms.aside(under.id, terms.sale({ owner: bob, sum: $(100n), price: $(50n), until: terms.forDays(1) }))
    const buy = terms.takeAside(offer, 100n, { taker: me, by: { signers: [me] } })
    const spoofed: IntentPlan = {
      ...buy,
      asks: [{ ...buy.asks![0]!, pays: [{ of: art.resourceId, to: bob }, ...buy.asks![0]!.pays ?? []] }],
    }
    expect(() => shown(spoofed)).toThrow('leaves open')

    // 4. Open `terms` owned by `personOf(account, me)` raises `for-anybody`
    const mine = personOf(account.id, me)
    const openMine = terms.setAside(terms.aside(under.id, terms.said({ owner: mine.at, of: usd.resourceId, amount: 100n, until: terms.forDays(1) })), acting(mine, { signers: [me] }))
    expect(() => shown(openMine)).toThrow('anybody')

    // 5. `plain` title is never "Pay X?" when combined with freeze, book upgrade, asset definition, or waiting word
    const note = asset(TEST_LEDGER, bob, { name: 'note', freezer: me })
    const lookBoth: Lookup = { asset: id => id === toHex(note.resourceId) ? { definition: note.definition, name: 'note' } : { definition: usd.definition, name: 'usd' } }
    const withBook = words(draft(TEST_LEDGER, { ...pay({ from: me, to: bob, ...$(100n) }), book: true }), me, known, lookBoth)
    expect([withBook.title, withBook.yes]).toEqual(['Sign this transaction?', 'Sign this transaction'])
    const withDef = words(draft(TEST_LEDGER, { ...pay({ from: me, to: bob, ...$(100n) }), definitions: [note.definition] }), me, known, lookBoth)
    expect([withDef.title, withDef.yes]).toEqual(['Sign this transaction?', 'Sign this transaction'])
    const withFreeze = words(draft(TEST_LEDGER, { ...pay({ from: me, to: bob, ...$(100n) }), freezes: [{ owner: page, resourceId: note.resourceId, unit: null, freeze: true, reason: word }] }), me, known, lookBoth)
    expect([withFreeze.title, withFreeze.yes]).toEqual(['Sign this transaction?', 'Sign this transaction'])
    const withWord = shown(pay({ from: acting(joint, { signers: [me] }, { word }), to: bob, ...$(100n) }))
    expect(withWord.title).toBe('Sign this transaction?')

    // 6. `transactionKind.show` drops non-64-hex `names` keys, caps name length, and rejects `displayDecimals > 18`
    const kind = transactionKind(known)
    const tx = draft(TEST_LEDGER, pay({ from: me, to: bob, ...$(100n) }))
    const baseOf = {
      creator: toHex(me), who: me, deal: Deal.encode(tx.deal), own: Own.encode(tx.own),
      assets: [{ definition: usd.definition, name: 'usd' }],
    }
    const withNames = await kind.show({
      of: { ...baseOf, names: { 'not-64-hex': 'Injected', [toHex(bob)]: 'B'.repeat(250) } },
    } as never)
    expect(withNames.shown.writes[0]!.words).toEqual([{ who: `The page calls ${toHex(bob)}`, text: 'B'.repeat(200) }])
    const badDecDef = { ...usd.definition, displayDecimals: 19 }
    await expect(kind.show({ of: { ...baseOf, assets: [{ definition: badDecDef, name: 'usd' }] } } as never)).rejects.toThrow()
  })
  it('shows verified law sentences and maxGives caps for law-governed programs, and stays fail-closed without both (Spec 17 §4, Spec 28 §4.4)', () => {
    const poolProg = new Uint8Array(32).fill(0x44), poolAt = new Uint8Array(32).fill(0x55)
    const provedLaw = { id: 'aa'.repeat(32), name: 'pool/share-keeps', sentence: 'No trade lowers the worth of any share.', mode: 'proved' as const }
    const testedLaw = { id: 'bb'.repeat(32), name: 'fund/price-bound', sentence: 'Buys for at most 10 and sells for at least 12.', mode: 'tested' as const }
    const withLaws: Readable = { ...known, laws: new Map([[toHex(poolProg), [provedLaw, testedLaw]]]) }

    // Without maxGives, even a law-governed unknown program is STILL refused (fail closed)
    expect(() => shown({ asks: [{ at: poolAt, program: poolProg, input: new Uint8Array([1]) }], signers: [me] }, { programs: withLaws })).toThrow('doesn\'t know')
    // With maxGives, but WITHOUT pinned laws in Readable, it is STILL refused (fail closed)
    expect(() => shown({ asks: [{ at: poolAt, program: poolProg, input: new Uint8Array([1]), maxGives: [{ of: usd.resourceId, max: 500n }] }], signers: [me] })).toThrow('doesn\'t know')

    // With BOTH pinned laws in Readable AND maxGives ceiling, it explains the laws, cap, and warnings
    const bounded = shown({ asks: [{ at: poolAt, program: poolProg, input: new Uint8Array([1]), maxGives: [{ of: usd.resourceId, max: 500n }] }], signers: [me] }, { programs: withLaws })
    expect(bounded.title).toBe('Sign this transaction?')
    expect(bounded.all).toEqual(expect.arrayContaining([
      `In the account: ${toHex(poolAt)}`,
      'Law (proved): pool/share-keeps: No trade lowers the worth of any share.',
      'Law (tested): fund/price-bound: Buys for at most 10 and sells for at least 12.',
      `At most may leave: 5 “usd” [1] from ${toHex(poolAt)}`,
    ]))
    expect(bounded.warnings).toEqual(expect.arrayContaining([
      expect.stringContaining('tested at each step rather than proved in advance'),
      expect.stringContaining('law-governed program whose own state changes are not read'),
    ]))

    // Empty maxGives ([]) guarantees nothing leaves that account
    const readOnly = shown({ asks: [{ at: poolAt, program: poolProg, input: new Uint8Array([1]), maxGives: [] }], signers: [me] }, { programs: withLaws })
    expect(readOnly.all).toContain(`At most may leave: nothing from ${toHex(poolAt)}`)
  })
})
