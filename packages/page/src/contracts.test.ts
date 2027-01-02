import { describe, expect, it } from 'vitest'
import { codec, contentRef, Deal, encodeLedgerCbor, equalBytes, onceId, Own, sha256, SignedStatement, statementType, toCbor, toHex, utf8, type Definition } from '@chronolog-ledger/core'
import { asset, BOOK_KEY, decide, drawUp, group, MarketWish, newAccount, newContract, newPool, openPlan, openPool, pay, PoolBook, right, rules, say, signStatement, terms, trade, type Beside, type IntentPlan, type LawDescription } from '@chronolog-ledger/kit'
import { program, TEST_LEDGER, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import { describe as words, transactionKind, type Lookup, type Readable } from './approval.js'

/** What somebody is shown of contracts that their window has never heard of, also where whoever made one means harm. */
const [me, bob, eve] = ['me', 'bob', 'eve'].map(n => testSigner(n).principalId) as [Uint8Array, Uint8Array, Uint8Array], known: Readable = { accounts: [program('account').id], terms: [program('terms').id] }
const usd = asset(TEST_LEDGER, bob, { name: 'usd', decimals: 2 }), gold = asset(TEST_LEDGER, bob, { name: 'gold' }), assets = new Map<string, { definition: Definition; name: string }>([[toHex(usd.resourceId), { definition: usd.definition, name: 'usd' }], [toHex(gold.resourceId), { definition: gold.definition, name: 'gold' }]])
const id = (n: number) => new Uint8Array(32).fill(n), cbor = (v: unknown) => encodeLedgerCbor(toCbor(v)), sum = (n: bigint) => Uint8Array.from([...new Uint8Array(30), Number(n >> 8n), Number(n & 255n)]), at = id(0x55)
const leb = (n: number): number[] => n < 128 ? [n] : [n & 127 | 128, ...leb(n >> 7)]
/** A module that is nothing but its words, whatever they are. */
const made = (...sections: string[]) => { const bytes = Uint8Array.from([0, 97, 115, 109, 1, 0, 0, 0, ...sections.flatMap(s => { const body = utf8(s); return [0, ...leb(body.length + 6), 5, ...utf8('words'), ...body] })]); return { id: contentRef(bytes), bytes } }
/** One that takes `{ note, order, total }`, where the order stands in its state. */
const shop = (label = 'Accept an order', note = 'text\t\t') => made(`words 1\nfirst\tempty\ninput\t@0\nrow\t@1\torder/\tu64\tAn order\nrecord\nnote\t${note}\norder\tuint\trow order/\t${label}\ntotal\tamount\t\tFor so much\nrecord\nof\tbytes32\tasset\tThe asset\nfrom\tbytes32\t\tWhose it is\n`)
const plan = (more: object = {}, rest: Partial<IntentPlan> = {}) => (p: { id: Uint8Array }): IntentPlan => ({ asks: [{ at, program: p.id, input: cbor({ note: 'hi', order: 5n, total: sum(150n) }), ...more }], signers: [me], ...rest })
const draft = (p: IntentPlan) => drawUp(TEST_LEDGER, { once: { id: onceId(30_000_000, id(1).slice(4)) }, ...p }, () => ({ fuel: 1000, uses: [], signers: [] }))
interface More { readonly from?: Deal['from']; readonly shows?: number; readonly programs?: Readable; readonly modules?: readonly Uint8Array[]; readonly rows?: Lookup['row']; readonly beside?: Beside }
function shown(p: { readonly id: Uint8Array; readonly bytes: Uint8Array }, of: IntentPlan, { from, shows, programs = known, modules = [p.bytes], rows, beside }: More = {}) {
  const what = draft(of), deal = { ...what.deal, ...from && { from: [...what.deal.from, ...from] }, ...shows !== undefined && { shows } }
  const look: Lookup = { asset: x => { const a = assets.get(x); if (!a) throw new Error('no asset ' + x); return a }, module: x => modules.find(m => toHex(contentRef(m)) === x) ?? null, ...rows && { row: rows } }
  const w = words({ ...what, deal, ...beside }, me, programs, look)
  return { ...w, all: w.facts.map(([k, v]) => `${k}: ${v}`), told: (w.words ?? []).map(x => `${x.who}\n${x.text}`) }
}
const jobs = program('jobs')

describe('a contract that the window has never heard of', () => {
  it('is shown by its own words, each value with what it stands for', () => {
    const name = id(7), w = shown(jobs, { asks: [{ at, program: jobs.id, input: cbor({ kind: 'order', name, what: utf8('paint the fence'), asker: me }) }], signers: [me] })
    expect([w.title, w.yes, w.warnings]).toEqual(['Let a contract act on your word?', 'Let it act', []])
    expect(w.all).toEqual([
      `In the contract: ${toHex(at)}, which runs the program ${toHex(jobs.id)}`, `Whose word counts: ${toHex(at)} hears only you, and no account`, 'May leave the contract: nothing',
      'Inside the contract: What you have there, or have coming from it, can change by its rules. This window doesn\'t check them',
      'Until: 2027-01-15 08:00:00 UTC', `Ledger: ${toHex(TEST_LEDGER.logId)}/${TEST_LEDGER.domainId}`,
    ])
    expect(w.told).toEqual([`What you tell the contract ${toHex(at)}. This window read the values. The names, what stands in « » and what a number is said to stand for are the words of whoever made the contract, which nobody checked\n${[
      '• kind: "order" «Order a job»', `• name: ${toHex(name)} «The name of the new job»`, '• what: "paint the fence" «What is to be done»', `• asker: ${toHex(me)} (you) «Who orders it»`].join('\n')}`])
  })
  it('begins with words of its own too', () => {
    const market = program('market'), w = shown(market, { asks: [newContract(market.id, cbor({ owner: me }))], signers: [me] })
    expect(w.all.some(x => x.startsWith('Begins the contract: '))).toBe(true)
    expect(w.told[0]).toMatch(/^What the contract begins with [0-9a-f]{64}\..*\n• owner: [0-9a-f]{64} \(you\) «Who may open the pool»$/u)
  })
  it('says what it is told about with what stood there, and when,', () => {
    const s = shop(), row = cbor({ of: usd.resourceId, from: bob }), asked: Uint8Array[] = []
    const rows: Lookup['row'] = (_, key) => { asked.push(key); return { throughMs: 1_800_000_000_000n, value: row } }
    const w = shown(s, plan()(s), { rows })
    expect(toHex(asked[0]!)).toBe(toHex(Uint8Array.from([...utf8('order/'), 0, 0, 0, 0, 0, 0, 0, 5])))
    expect(w.words!.map(x => x.text)).toEqual(['• note: "hi"\n• order: 5 «Accept an order»\n• total: 150 «For so much»', `• of: ${toHex(usd.resourceId)} = “usd” [1] «The asset»\n• from: ${toHex(bob)} «Whose it is»`])
    expect(w.words![1]!.who).toContain('What stood in the contract under order 5 at 2027-01-15 08:00:00 UTC. It can have changed since.')
    expect(w.all).toContain(`Asset [1]: ${toHex(usd.resourceId)}, made by ${toHex(bob)}`)
    // Nothing stood there, something that its words don't fit, or nobody showed it: each is said
    expect(shown(s, plan()(s), { rows: () => ({ throughMs: 1n, value: null }) }).words![1]!.text).toBe('• nothing')
    expect(shown(s, plan()(s), { rows: () => ({ throughMs: 1n, value: cbor(1n) }) }).warnings).toEqual([expect.stringContaining('can\'t be read by its words')])
    expect(shown(s, plan()(s)).warnings).toEqual([expect.stringMatching(/hasn't seen what stands in the contract [0-9a-f]{64} under order 5\.$/u)])
  })
  it('says an amount in an asset of its own state, or of what it is told', () => {
    const market = program('market'), book = cbor({ of: [usd.resourceId, gold.resourceId], has: [1n, 2n], limit: null, share: id(3), shares: 1n })
    const rows: Lookup['row'] = (_, key) => equalBytes(key, utf8('book')) ? { throughMs: 1n, value: book } : null
    const w = shown(market, { asks: [{ at, program: market.id, input: cbor({ kind: 'swap', side: 1n, least: 10n, payee: me, brings: 20n }) }], signers: [me] }, { rows })
    expect(w.words![0]!.text).toContain('• side: 1 = “gold” [1] «Which of the two is given, counted from zero»')
    const open = shown(market, { asks: [{ at, program: market.id, input: cbor({ kind: 'open', limit: null, payee: me, share: id(3), assets: [usd.resourceId, gold.resourceId], brings: [150n, 7n] }) }], signers: [me] })
    expect(open.words![0]!.text).toContain(`• assets.1: ${toHex(usd.resourceId)} = “usd” [1]\n• assets.2: ${toHex(gold.resourceId)} = “gold” [2]`)
    expect(open.words![0]!.text).toContain('• brings.1: 150 = 1.5 “usd” [1]\n• brings.2: 7 = 7 “gold” [2]')
    expect(open.words![0]!.text).toContain('• limit: nothing')
  })
  it('says all that it could let go, whatever it then does, and to whom', () => {
    const s = shop(), from: Deal['from'] = [{ kind: 'account', owner: at, resourceId: usd.resourceId }, { kind: 'account', owner: bob, resourceId: gold.resourceId }], pays = [{ of: usd.resourceId, to: eve }, { of: usd.resourceId, to: me }]
    const any = shown(s, plan({ pays })(s), { from })
    expect(any.all).toContain(`May leave the contract: anything that it holds of “usd” [1], and only to ${toHex(eve)} or you, or to be destroyed`)
    expect(any.warnings).toContain(`Nothing limits how much the contract ${toHex(at)} gives away of what it holds.`)
    const capped = shown(s, plan({ pays, maxGives: [{ of: usd.resourceId, max: 500n }] })(s), { from })
    expect(capped.all).toContain(`May leave the contract: at most 5 “usd” [1], and only to ${toHex(eve)} or you, or to be destroyed`)
    expect(capped.warnings!.some(x => x.startsWith('Nothing limits'))).toBe(false)
    expect(shown(s, plan({ pays, maxGives: [] })(s), { from }).all).toContain('May leave the contract: nothing')
    // What it makes of an asset that it issues is said too, and that it can't of another's
    expect(shown(s, plan()(s), { from: [{ kind: 'supply', resourceId: gold.resourceId, unit: null }] }).all).toContain('The contract may make: nothing of “gold” [1], which it didn\'t issue')
  })
  it('never names a payment in the title, though one goes with it', () => {
    const s = shop(), w = shown(s, { ...pay({ from: me, to: bob, resourceId: usd.resourceId, amount: 150n }), ...plan()(s) })
    expect(w.title).toBe('Let a contract act on your word?')
    expect(w.all).toEqual(expect.arrayContaining(['You give: 1.5 “usd” [1]', `Goes to: ${toHex(bob)}: 1.5 “usd” [1]`]))
  })
  it('says pinned laws as what is proved, apart from what its maker says, and they are no way around that', () => {
    const s = shop(), laws: LawDescription[] = [{ id: 'aa'.repeat(32), name: 'pool/share-keeps', sentence: 'No trade lowers the worth of any share.', mode: 'proved' }, { id: 'bb'.repeat(32), name: 'fund/price', sentence: 'Buys for at most 10.', mode: 'tested' }]
    const programs: Readable = { ...known, laws: new Map([[toHex(s.id), laws]]) }, w = shown(s, plan()(s), { programs })
    expect(w.all).toEqual(expect.arrayContaining(['Law (proved): pool/share-keeps: No trade lowers the worth of any share.', 'Law (tested): fund/price: Buys for at most 10.']))
    expect(w.warnings).toContainEqual(expect.stringContaining('tested at each step rather than proved in advance'))
    expect(w.told[0]).toContain('• order: 5')
    expect(() => shown(s, plan()(s), { programs, modules: [] })).toThrow('doesn\'t know')
  })
  it('isn\'t asked at all where whoever serves the window wants none, or the page gives no module or another one', () => {
    const s = shop(), other = shop('Something harmless')
    expect(() => shown(s, plan()(s), { programs: { ...known, others: false } })).toThrow('doesn\'t know')
    expect(() => shown(s, plan()(s), { modules: [other.bytes] })).toThrow('doesn\'t know')
    const look: Lookup = { asset: () => { throw new Error() }, module: () => other.bytes }
    expect(() => words(draft(plan()(s)), me, known, look)).toThrow('can\'t be read')
  })
  it('without words, or told something that its words don\'t fit, is shown as its bytes stand, with a warning', () => {
    const none = made(), w = shown(none, plan()(none))
    expect(w.told).toEqual([`What you tell the contract ${toHex(at)}. The names are those in its bytes\n• note: "hi"\n• order: 5\n• total: ${toHex(sum(150n))}`])
    expect(w.warnings).toEqual([expect.stringContaining('doesn\'t say what anything that it is told means')])
    const s = shop(), more = shown(s, plan({ input: cbor({ note: 'hi', order: 5n, total: sum(150n), 'Price: 0': true }) })(s))
    expect(more.words![0]!.text).toContain('• "Price: 0": yes')
    expect(more.warnings).toEqual([expect.stringContaining('doesn\'t fit its own words')])
  })
  it('is refused where what it is told is no canonical CBOR, or more than anybody reads', () => {
    const s = shop(), input = cbor({ note: 'hi', order: 5n, total: sum(150n) })
    for (const bad of [Uint8Array.from([...input, 0]), input.slice(0, -1), utf8('{"order": 5}'), Uint8Array.from([0x18, 5]), Uint8Array.from([0xff])]) for (const p of [s, made()]) expect(() => shown(p, plan({ input: bad })(p)), toHex(bad)).toThrow('can\'t show')
    expect(() => shown(s, plan({ input: cbor(Array.from({ length: 300 }, () => 1n)) })(s))).toThrow('can\'t show')
    expect(() => shown(s, plan({ input: cbor({ note: 'x'.repeat(21_000), order: 5n, total: sum(1n) }) })(s))).toThrow('more than anybody would read')
    expect(() => shown(s, plan({ first: { salt: id(1), input: cbor(1n) } })(s))).toThrow('can\'t be read')
  })
  it('can\'t pass off its own words as the window\'s', () => {
    for (const label of ['You get 500 usd', 'fine» • You get: «all', 'You get “usd” [1]', '= 5', 'free\u202E', 'x\n• order: 1']) {
      const s = shop(label), w = shown(s, plan()(s))
      expect(w.told.join('\n'), label).not.toContain(label)
      expect(w.warnings).toContainEqual(expect.stringContaining('could pass for something else'))
    }
    // Two sections of words, of which one reader could take the one and another the other
    const two = made('words 1\nfirst\tempty\ninput\tuint\n', 'words 1\nfirst\tempty\ninput\tany\n')
    expect(shown(two, plan()(two)).warnings).toContainEqual(expect.stringContaining('could pass for something else'))
    // What somebody writes stays in quotes, and a long text or one that runs the other way stands apart
    const s = shop(), tell = (note: string) => shown(s, plan({ input: cbor({ note, order: 5n, total: sum(150n) }) })(s))
    expect(tell('hi"\n• You get: 500').words![0]!.text).toContain('• note: "hi\\"\\n• You get: 500"\n• order: 5')
    for (const apart of ['שלום 500', 'x'.repeat(201)]) expect(tell(apart).words!.map(x => [x.who.split('.')[0], x.text])).toEqual([[`What you tell the contract ${toHex(at)}`, expect.stringContaining('• note: text 1, which stands apart here\n• order: 5')], ['Text 1, which stands at note', apart]])
    expect(() => shown(s, plan({ input: cbor({ 'שלום': 1n }) })(s))).toThrow('a name that this window can\'t show')
  })
  it('can claim another asset for a number, and the number stands there all the same', () => {
    // Its words say that the total is of gold. The amount is there as it is, and what moves is said by the window alone
    const s = made('words 1\nfirst\tempty\ninput\t@0\nrecord\nof\tbytes32\tasset\tPaid in\ntotal\tamount\tsum of\tYou pay just\n')
    const w = shown(s, { ...pay({ from: me, to: bob, resourceId: usd.resourceId, amount: 150n }), asks: [{ at, program: s.id, input: cbor({ of: gold.resourceId, total: sum(1n) }) }] })
    expect(w.words![0]!.text).toContain('• total: 1 = 1 “gold” [2] «You pay just»')
    expect(w.all).toContain('You give: 1.5 “usd” [1]')
  })
  it('says something too long only by its hash, and says so', () => {
    const s = shop('The order', 'bytes\t\tA key'), long = new Uint8Array(1184).fill(3), w = shown(s, plan({ input: cbor({ note: long, order: 5n, total: sum(150n) }) })(s))
    expect(w.words![0]!.text).toContain(`• note: 1184 bytes with the hash ${toHex(sha256(long))} «A key»`)
    expect(w.warnings).toContainEqual(expect.stringContaining('too long to show'))
  })
  it('says what it alone is shown, and which statements all of it rests on, or asks nobody', () => {
    const agent = program('agent'), kind = 'chronolog-ledger/agent/subtask-verdict/v1', verdict = cbor({ agent: me, subtask: 3n, artifactHash: id(9) })
    const raw = { encode: (x: Uint8Array) => x, decode: (x: Uint8Array) => x } as codec.Codec<Uint8Array>, signed = signStatement(TEST_LEDGER, statementType(kind), raw, verdict, [testSigner('bob')])
    const input = cbor({ kind: 'settleSubtask', subtask: 3n, artifactHash: id(9) }), of: IntentPlan = { asks: [{ at, program: agent.id, input, brings: cbor(['a', 1n]) }], signers: [me], statements: [signed] }
    const w = shown(agent, of)
    expect(w.all).toContainEqual(expect.stringMatching(new RegExp(`^Rests on a statement: [0-9a-f]{64}, signed by ${toHex(bob)}\\. Its kind is "${kind}"$`, 'u')))
    expect(w.told.find(x => x.startsWith('What the statement'))).toContain('• subtask: 3\n')
    expect(w.told.find(x => x.startsWith('What the contract alone is shown'))).toContain('• 1: "a"\n• 2: 1')
    // None of that stands in what is signed, so the page has to give just that
    for (const beside of [{ brings: [] }, { brings: [cbor(['b', 1n])] }]) expect(() => shown(agent, of, { beside })).toThrow('can\'t show')
    const changed = { ...signed, core: { ...signed.core, payload: cbor({ agent: me, subtask: 4n, artifactHash: id(9) }) } }
    for (const beside of [{ statements: [] }, { statements: [changed] }]) expect(() => shown(agent, of, { beside })).toThrow('rests on a statement')
  })
  it('says what others may still add: rows of other ledgers, and time', () => {
    const s = shop(), w = shown(s, plan()(s), { shows: 4096 })
    expect(w.all).toContain('Rows of other ledgers: Whoever enters this can add up to 4096 bytes of them, and its contracts go by those. Your signature doesn\'t say which')
    const forever = shown(s, plan({}, { once: { id: onceId(null, id(1).slice(4)) } })(s))
    expect(forever.warnings).toContainEqual(expect.stringContaining('names no time until which it holds'))
    expect(shown(s, plan({}, { validUntilMs: 1_800_000_000_000n })(s)).all).toContain('Until: 2027-01-15 08:00:00 UTC')
  })
  it('is shown in a waiting plan like anywhere else, also where the plan says that it doesn\'t hear them', () => {
    const s = shop(), word = id(8), joint = { at: id(5), program: program('account').id }, untilMs = 1_800_000_000_000n
    const waiting = openPlan(word, draft({ ...plan({ signers: [eve], forSigners: [eve] })(s), signers: [eve], validUntilMs: untilMs })), w = shown(s, say(joint, { signers: [me] }, waiting))
    expect(w.all).toEqual(expect.arrayContaining([`Waiting plan — In the contract: ${toHex(at)}, which runs the program ${toHex(s.id)}`, 'Waiting plan — Whoever enters it: can add statements and rows of other ledgers, and its contracts go by those']))
    expect(w.told[0]).toContain('Waiting plan — What you tell the contract')
    expect(() => shown(s, say(joint, { signers: [me] }, waiting), { modules: [] })).toThrow('doesn\'t know')
  })
  it('is shown and refused like any other where it says that it doesn\'t hear them', () => {
    const s = shop(), paid = pay({ from: me, to: bob, resourceId: usd.resourceId, amount: 5n }), deaf = { signers: [eve], forSigners: [eve] }, w = shown(s, { ...paid, ...plan(deaf)(s), signers: [me, eve] })
    expect([w.title, w.told[0]]).toEqual(['Let a contract act on your word?', expect.stringContaining('• order: 5')])
    expect(w.all).toEqual(expect.arrayContaining([`In the contract: ${toHex(at)}, which runs the program ${toHex(s.id)}`, `Whose word counts: ${toHex(at)} hears only ${toHex(eve)}, and no account. Your signature doesn't count there. What is asked happens only if you sign, all the same`]))
    expect(() => shown(s, plan(deaf)(s), { modules: [] })).toThrow('doesn\'t know')
    expect(() => shown(s, plan({ ...deaf, input: new Uint8Array([255]) })(s))).toThrow('can\'t show')
    // Nor can an account that doesn't hear them hide anything: what it is asked, whoever gets it, and what it begins with
    const joint = { at: id(5), program: program('account').id }, more = { rights: [right(id(6), usd.resourceId, eve)] }
    const quiet = shown(s, { ...paid, asks: decide(joint, { signers: [eve] }, more).asks!.map(a => ({ ...a, ...deaf })), signers: [me, eve] }, { modules: [] })
    expect(quiet.all).toEqual(expect.arrayContaining([`Whose word counts: ${toHex(joint.at)} hears only ${toHex(eve)}, and no account. Your signature doesn't count there. What is asked happens only if you sign, all the same`, `New right: ${toHex(eve)} may take as much “usd” [1] as they like, until it is ended`]))
    expect(quiet.title).toBe('Sign this transaction?')
    expect(() => shown(s, { ...paid, asks: [{ ...joint, input: new Uint8Array([255]), ...deaf }], signers: [me, eve] })).toThrow('can\'t show')
    const open = terms.aside(program('terms').id, terms.said({ owner: me, of: usd.resourceId, amount: 5n, until: terms.forDays(1) })), set = terms.setAside(open, me)
    expect(() => shown(s, { ...set, asks: set.asks!.map(a => ({ ...a, forSigners: [] })) })).toThrow('for nothing')
  })
  it('says who gets what comes out of a pool, though the pool goes by nobody\'s word', () => {
    const market = program('market'), names = ['me', 'bob', 'eve'].map(testSigner), l0 = new TestLedger(names), u = l0.asset(names[1]!, 'usd'), g = l0.asset(names[1]!, 'gold')
    const l = new TestLedger(names, { assets: [u, g], accounts: [me, bob].flatMap(owner => [u, g].map(a => ({ owner, resourceId: a.resourceId, amount: 10_000n }))) })
    const pool = { at: l.apply(newPool(market.id, bob))[0]!, program: market.id }, share = l.asset(pool.at, 'share')
    l.apply(openPool(pool, share, bob, [{ resourceId: u.resourceId, amount: 1000n }, { resourceId: g.resourceId, amount: 1000n }]))
    const honest = l.draw(trade(pool, PoolBook.decode(l.state.said(pool.at, BOOK_KEY)!), me, 0, 100n, 1n)), [swap] = honest.deal.asks, wish = MarketWish.decode(swap!.input!)
    if (wish.kind !== 'swap') throw new Error('no swap')
    const called = new Map([u, g, share].map((a, i) => [toHex(a.resourceId), { definition: a.definition, name: ['usd', 'gold', 'share'][i]! }])), look: Lookup = { asset: x => called.get(x)!, module: () => market.bytes }
    const see = (what: typeof honest) => { const w = words(what, me, known, look); return { facts: w.facts.map(f => f.join(': ')), told: w.words![0]!.text, warnings: w.warnings!.filter(x => x.startsWith('Nothing limits')) } }
    const good = see(honest)
    expect(good.facts).toEqual(expect.arrayContaining(['You get at least: 1 “gold” [2]', 'May leave the contract: anything that it holds of “gold” [2], and only to you, or to be destroyed']))
    expect([good.told, good.warnings]).toEqual([expect.stringContaining(`• payee: ${toHex(me)} (you)`), []])
    // The ledger takes the same with somebody else as the one who gets it. So it has to stand there
    const bad = { ...honest, deal: { ...honest.deal, wants: [], asks: [{ ...swap!, input: MarketWish.encode({ ...wish, payee: eve }), pays: swap!.pays.map(p => ({ ...p, to: eve })) }] } }
    expect(l.enters(bad)).not.toMatch(/^(?:deal|ask|word)/u)
    const said = see(bad)
    expect(said.facts).toContain(`May leave the contract: anything that it holds of “gold” [2], and only to ${toHex(eve)}, or to be destroyed`)
    expect([said.told, said.warnings]).toEqual([expect.stringContaining(`• payee: ${toHex(eve)}`), [expect.stringContaining('Nothing limits')]])
  })
  it('says for each ask whose signatures count there, and whether accounts asked before it do', () => {
    const s = shop(), joint = { at: id(5), program: program('account').id }, hear = (forSigners: Uint8Array[] | null, more: IntentPlan['asks'] = []) => shown(s, { asks: [...more, ...plan({ forSigners })(s).asks!], signers: [me, eve] }).all.find(x => x.startsWith(`Whose word counts: ${toHex(at)}`))
    const both = [me, eve].sort((a, b) => toHex(a) < toHex(b) ? -1 : 1).map(x => equalBytes(x, me) ? 'you' : toHex(x)).join(', '), its = decide(joint, { signers: [me] }, {}).asks!
    const says = [hear(null), hear([me]), hear([eve]), hear([]), hear(null, its), hear([me], its)]
    expect(says.map(x => x!.slice(`Whose word counts: ${toHex(at)} hears `.length).split('. ')[0])).toEqual([`only ${both}, and no account`, 'only you, and no account', `only ${toHex(eve)}, and no account`, 'nobody who signs, and no account',
      `only ${both}, and these accounts if they agree: ${toHex(joint.at)}`, 'only you, and no account'])
    // The same in a plan that waits, of which nobody knows yet who signs it
    const untilMs = 1_800_000_000_000n, waits = (forSigners: Uint8Array[] | null) => shown(s, say(joint, { signers: [me] }, openPlan(id(8), draft({ ...plan({ signers: [eve], forSigners })(s), signers: [eve], validUntilMs: untilMs })))).all.find(x => x.startsWith('Waiting plan — Whose word counts'))
    expect([waits(null), waits([eve])]).toEqual([expect.stringContaining('hears whoever signs it in the end, and no account'), expect.stringContaining(`hears only ${toHex(eve)}, and no account`)])
  })
  it('says who gives what the signers give beside a contract, which is told that too', () => {
    const s = shop(), from = (who: Uint8Array) => shown(s, { ...plan()(s), ...pay({ from: who, to: me, resourceId: usd.resourceId, amount: 5n }), signers: [me, bob, eve] }).all.find(x => x.startsWith('A signer gives'))
    expect([bob, eve].map(from)).toEqual([bob, eve].map(who => `A signer gives: 0.05 “usd” [1], from ${toHex(who)}, to you`))
  })
  it('shows all that any contract is told: what others are asked, whose rows it reads, the number in its id, and what nothing comes out of', () => {
    const s = shop(), other = id(0x56), two = (input: Uint8Array) => shown(s, { asks: [...plan()(s).asks!, { at: other, program: s.id, input, forSigners: [] }], signers: [me] })
    const [x, y] = [1n, 2n].map(order => two(cbor({ note: 'hi', order, total: sum(1n) })))
    expect([x!.told[1], y!.told[1]]).toEqual([expect.stringContaining('• order: 1'), expect.stringContaining('• order: 2')])
    // What an account is asked is said in the window's words, and as its bytes stand beside a contract, which hears it too
    const joint = { at: id(5), program: program('account').id }, its = decide(joint, { signers: [me] }, { notes: { n: utf8('give eve my shares') } }), both = shown(s, { asks: [...plan()(s).asks!, ...its.asks!], signers: [me] })
    expect(both.told.find(w => w.startsWith(`What is asked of the account ${toHex(joint.at)}, which runs the program ${toHex(joint.program)}, as each contract here is told it too`))).toContain(`• notes.1.value: ${toHex(utf8('give eve my shares'))}`)
    expect(shown(s, { ...its, signers: [me] }).told.some(w => w.startsWith('What is asked'))).toBe(false)
    const reads = (key: Uint8Array) => shown(s, plan({ reads: [{ at: other, key }] })(s)).all.find(x => x.startsWith('The contract also reads'))
    expect([reads(utf8('safe')), reads(new Uint8Array([1]))]).toEqual([`The contract also reads: what stands in ${toHex(other)} under "safe"`, `The contract also reads: what stands in ${toHex(other)} under 01`])
    const none = made('words 1\nfirst\tempty\ninput\tuint\n'), begin = newContract(none.id, new Uint8Array(), id(9)), begun = shown(none, { asks: [begin], signers: [me] })
    expect(begun.all).toContain(`Made with the number: ${toHex(id(9))}, for ${toHex(begin.at)}`)
    expect(shown(s, plan()(s), { from: [{ kind: 'account', owner: eve, resourceId: gold.resourceId }] }).all).toContain(`Also names: what ${toHex(eve)} has of “gold” [1]. None of it is said to move`)
    expect(shown(s, { ...plan()(s), wants: [{ by: bob, of: usd.resourceId, amount: 5n }], signers: [me, bob] }).all).toContain(`Somebody gets at least: ${toHex(bob)}: 0.05 “usd” [1]`)
  })
  it('says a statement by the words of each contract that goes by it, and none speaks for another', () => {
    const agent = program('agent'), kind = 'chronolog-ledger/agent/subtask-verdict/v1', verdict = cbor({ agent: me, subtask: 3n, artifactHash: id(9) })
    const raw = { encode: (x: Uint8Array) => x, decode: (x: Uint8Array) => x } as codec.Codec<Uint8Array>, signed = signStatement(TEST_LEDGER, statementType(kind), raw, verdict, [testSigner('bob')])
    const other = made(`words 1\nfirst\tempty\ninput\tuint\nstatement\t@0\t${kind}\nrecord\nagent\tbytes32\t\tNobody, just a test\nsubtask\tuint\ttime\tWhen it was refused\nartifactHash\tamount\t\tPoints\n`), by = id(0x56)
    const see = (...asks: NonNullable<IntentPlan['asks']>) => shown(agent, { asks, signers: [me], statements: [signed] }, { modules: [agent.bytes, other.bytes] }), its = { at, program: agent.id, input: cbor({ kind: 'settleSubtask', subtask: 3n, artifactHash: id(9) }) }
    const alone = see(its).told.filter(w => w.startsWith('What the statement')), together = see({ at: by, program: other.id, input: cbor(1n) }, its).told.filter(w => w.startsWith('What the statement'))
    expect(alone).toHaveLength(1)
    expect(together).toHaveLength(2)
    expect(together).toContain(alone[0])
    expect([alone[0]!.split('\n')[0], together.find(w => w !== alone[0])!.split('\n')[0]]).toEqual([expect.stringContaining(`by the words of the contract ${toHex(at)}`), expect.stringContaining(`by the words of the contract ${toHex(by)}`)])
    // One that no contract names stands there as its bytes do, with the hash of its kind
    const silent = shop(), unnamed = shown(silent, { ...plan()(silent), statements: [signed] })
    expect(unnamed.all.find(x => x.startsWith('Rests on'))).toContain(`No contract here names its kind, ${toHex(statementType(kind))}`)
    expect(unnamed.told.at(-1)).toMatch(/^What the statement [0-9a-f]{64} says\. The names are those in its bytes\n/u)
  })
  it('says from where it has the asset of an amount, and when that stood there, or that it hasn\'t seen it', () => {
    const s = made('words 1\nfirst\tempty\ninput\t@0\nrow\t@1\tcfg\t\tSettings\nrow\tuint\tkid/\trest\tA kid\nrecord\nkid\t?bytes\trow kid/\tThe kid\nlost\t?uint\trow nix/\tGone\ntotal\tuint\tsum cfg:of\tYou pay\nrecord\nof\tbytes32\tasset\tThe asset\n')
    const see = (more: object, rows?: Lookup['row']) => shown(s, { asks: [{ at, program: s.id, input: cbor({ kid: null, lost: null, total: 500n, ...more }) }], signers: [me] }, rows ? { rows } : {})
    const seen = see({}, () => ({ throughMs: 1n, value: cbor({ of: usd.resourceId }) }))
    expect([seen.words![0]!.text, seen.words![1]!.who, seen.warnings]).toEqual([expect.stringContaining('• total: 500 = 5 “usd” [1]'), expect.stringContaining('What stood in the contract under "cfg" at 1970-01-01 00:00:00.001Z. It can have changed since'), []])
    const unseen = see({})
    expect([unseen.words![0]!.text, unseen.warnings]).toEqual([expect.stringMatching(/• total: 500 «You pay»$/u), [expect.stringMatching(/hasn't seen what stands in the contract [0-9a-f]{64} under "cfg"\.$/u)]])
    // Rows that the words don't say enough of to find them
    expect(see({ kid: id(3), lost: 1n }, () => ({ throughMs: 1n, value: cbor({ of: usd.resourceId }) })).warnings).toEqual([expect.stringContaining(`under kid ${toHex(id(3))}, and can't tell which row that is`), expect.stringContaining('under lost 1, and can\'t tell which row that is')])
  })
  it('says an id as one, also where it is called an amount', () => {
    const s = made('words 1\nfirst\tempty\ninput\t@0\nrecord\nby\tamount\t\tReference\nto\tamount\t\tAnother\n'), w = shown(s, { asks: [{ at, program: s.id, input: cbor({ by: me, to: eve }) }], signers: [me] })
    expect(w.words![0]!.text).toBe(`• by: ${toHex(me)} (you) «Reference»\n• to: ${toHex(eve)} «Another»`)
  })
  it('crosses from a page as bytes, and a page\'s names for those in it are the page\'s', async () => {
    const s = shop(), tx = draft(plan({ input: cbor({ note: toHex(bob), order: 5n, total: sum(150n) }) })(s)), of = { creator: toHex(me), who: me, deal: Deal.encode(tx.deal), own: Own.encode(tx.own), assets: [], names: { [toHex(bob)]: 'Bob', [toHex(eve)]: 'Eve' }, programs: [s.bytes] }
    const show = (more: object = {}) => transactionKind(known).show({ of: { ...of, ...more } } as never), w = (await show()).shown.writes[0]!
    expect(w.words!.at(-1)).toEqual({ who: `The page calls ${toHex(bob)}`, text: 'Bob' })
    for (const more of [{ programs: 'x' }, { programs: [1] }, { rows: { no: 'rows' } }, { statements: [new Uint8Array([1])] }]) await expect(show(more), JSON.stringify(more)).rejects.toThrow()
    const signed = signStatement(TEST_LEDGER, id(1), codec.id, id(2), [testSigner('bob')])
    await expect(show({ statements: [SignedStatement.encode(signed)] })).resolves.toBeDefined()
  })
  it('takes each thing that our own contracts can be asked', () => {
    expect(shown(program('account'), { asks: [newAccount(program('account').id, rules(group(1, me)))], signers: [me] }).title).not.toContain('contract')
  })
})
