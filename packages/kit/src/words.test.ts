import { describe, expect, it } from 'vitest'
import { contentRef, encodeLedgerCbor, toCbor, toHex, utf8 } from '@chronolog-ledger/core'
import { contract, contracts } from '@chronolog-ledger/ledger-program/rust'
import { found, isLabel, MAX_LINES, placeInList, rowKeyOf, rowsNamed, told, toldOrRaw, wordsIn, wordsOf, written, type ToldLine } from './index.js'

const id = (n: number) => new Uint8Array(32).fill(n), cbor = (v: unknown) => encodeLedgerCbor(toCbor(v))
const leb = (n: number): number[] => n < 128 ? [n] : [n & 127 | 128, ...leb(n >> 7)]
/** A module that is nothing but its words. */
const module = (...sections: string[]): Uint8Array => Uint8Array.from([0, 97, 115, 109, 1, 0, 0, 0, ...sections.flatMap(s => { const body = utf8(s); return [0, ...leb(body.length + 6), 5, ...utf8('words'), ...body] })])
const shop = (label = 'Accept an order', more = '') => `words 1\nfirst\tempty\ninput\t@0\nrow\t@1\torder/\tu64\tAn order\nchoice\n=accept\t${label}\norder\tuint\trow order/\tThe order\ntotal\tamount\tsum order/:of\tFor so much\n${more}record\nof\tbytes32\tasset\tThe asset\nnote\ttext\t\t\n`

describe('the words of a contract', () => {
  it('are in every module of ours, and name every kind of row once it is asked for', () => {
    for (const name of contracts()) {
      const words = wordsIn(contract(name))
      expect(words, name).not.toBeNull()
      const units = words!.types.flatMap(t => t.kind === 'record' ? t.fields : t.cases.flatMap(c => c.fields)).map(f => f.unit)
      for (const u of units) if (u?.kind === 'row' || (u?.kind === 'sum' || u?.kind === 'item') && u.row !== null) expect(words!.rows.some(r => r.prefix === (u.kind === 'row' ? u.prefix : u.row)), `${name}: ${JSON.stringify(u)}`).toBe(true)
      // A sum's asset stands in a row that there is one of, and a value names one that the words tell how to find. Else a window could only say that it can't
      for (const u of units) if (u?.kind === 'row' || (u?.kind === 'sum' || u?.kind === 'item') && u.row !== null) for (const r of words!.rows.filter(r => r.prefix === (u.kind === 'row' ? u.prefix : u.row))) expect(u.kind === 'row' ? r.by !== 'rest' : r.by === '', `${name}: ${JSON.stringify(u)}`).toBe(true)
      // What can be asked of it says in words what it is
      const input = words!.input.kind === 'type' ? words!.types[words!.input.n]! : null
      if (name !== 'obedient') for (const c of input!.kind === 'choice' ? input!.cases : []) expect(c.label, `${name} ${c.tag}`).not.toBe('')
    }
    expect(contracts().length).toBeGreaterThan(15)
  })
  it('read an input line by line, and the lines give the same bytes again', () => {
    const words = wordsIn(contract('jobs'))!, input = cbor({ kind: 'order', name: id(1), what: utf8('paint it'), asker: id(2) }), lines = told(words, words.input, input)!
    expect(lines.map(l => [l.depth, l.key, l.leaf.kind, l.label])).toEqual([
      [0, null, 'record', ''], [1, 'kind', 'text', 'Order a job'], [1, 'name', 'bytes', 'The name of the new job'], [1, 'what', 'bytes', 'What is to be done'], [1, 'asker', 'bytes', 'Who orders it'],
    ])
    expect(written(lines)).toEqual(input)
    // What its program would not take isn't read by its words: a field too many, one too few, another kind
    for (const other of [{ kind: 'order', name: id(1), what: utf8('x') }, { kind: 'order', name: id(1), what: utf8('x'), asker: id(2), zz: 1n }, { kind: 'steal' }, { kind: 'order', name: id(1).slice(1), what: utf8('x'), asker: id(2) }]) {
      expect(told(words, words.input, cbor(other))).toBeNull()
      expect(toldOrRaw(words, words.input, cbor(other))!.named).toBe(false)
    }
  })
  it('read nothing that isn\'t canonical, and nothing too long to read', () => {
    const words = wordsIn(contract('jobs'))!
    // {"kind": "x"} with a length written the long way, and with bytes after it
    for (const bad of ['a1646b696e6478' + '0178', 'a1646b696e646178' + '00', 'bf646b696e646178ff', '1817', 'ff', 'f97e00', '20']) expect(toldOrRaw(words, words.input, Uint8Array.from(Buffer.from(bad, 'hex'))), bad).toBeNull()
    expect(told(null, null, cbor(Array.from({ length: MAX_LINES - 1 }, () => 1n)))).toHaveLength(MAX_LINES)
    expect(told(null, null, cbor(Array.from({ length: MAX_LINES }, () => 1n)))).toBeNull()
    expect(toldOrRaw(null, null, new Uint8Array())).toEqual({ lines: [], named: false })
  })
  it('find the row that a value names, and the asset that a sum is of', () => {
    const words = wordsIn(module(shop()))!, input = cbor({ kind: 'accept', order: 5n, total: Uint8Array.from([...new Uint8Array(31), 7]) }), lines = told(words, words.input, input)!
    expect(rowsNamed(words, lines).map(r => toHex(r.key))).toEqual([toHex(Uint8Array.from([...utf8('order/'), 0, 0, 0, 0, 0, 0, 0, 5]))])
    expect(rowKeyOf(words.rows[0]!, { kind: 'text', text: '5' })).toBeNull()
    const market = wordsIn(contract('market'))!, open = told(market, market.input, cbor({ kind: 'open', limit: null, payee: id(1), share: id(2), assets: [id(3), id(4)], brings: [10n, 20n] }))!
    const at = open.findIndex(l => l.leaf.kind === 'uint' && l.leaf.n === 20n), unit = open[at]!.unit!
    expect([placeInList(open, at), unit]).toEqual([1, { kind: 'sum', row: null, path: ['assets'] }])
    expect(found(open, ['assets'], at)[1]).toEqual({ kind: 'bytes', bytes: id(4) })
  })
  it('belong to the program whose bytes they are in', () => {
    const jobs = contract('jobs')
    expect(wordsOf(contentRef(jobs), jobs)).not.toBeNull()
    expect(() => wordsOf(contentRef(jobs), contract('terms'))).toThrow('another program')
    expect(wordsIn(module())).toBeNull()
  })
  it('that could pass for something else are not taken at all', () => {
    expect(wordsIn(module(shop()))).not.toBeNull()
    const bad = ['You pay 5', 'Pay “usd”', 'Pays "nothing"', 'free (really)', 'a\u202Eb', 'a\u200Bb', 'a  b', ' a', 'a ', 'x'.repeat(81), 'Price: none', 'cost €', '[a]', 'a = b', 'a\u0301\u0301\u0301\u0301', 'Ⅳ', '٣', '５', 'a\u00A0b', 'a\u3000b', 'aˮb', 'a\uFE0Fb', '<b>', 'a\u2028b', 'ﬁne\uFFFD', '½', 'a·b', 'שלום', 'مرحبا', '«a»', 'a • b']
    for (const label of bad) {
      expect(isLabel(label), JSON.stringify(label)).toBe(false)
      expect(() => wordsIn(module(shop(label))), JSON.stringify(label)).toThrow('can\'t be read')
    }
    // One writing in each, and nothing that looks like a number or like a letter that it isn't
    for (const mixed of ['Yоu get', 'ᐳᐳ ᐧ You getꞏ Ƽ ООО', 'ᐅ', 'You getꞏ', 'Ƽ', 'ǃ', 'You get lOO usd', 'ООО', 'ΟΟ', 'you pay loo', 'Ｙｏｕ get', 'Сколько you', 'ſum', 'a\u20dd']) { expect(isLabel(mixed), mixed).toBe(false); expect(() => wordsIn(module(shop(mixed))), mixed).toThrow('can\'t be read') }
    // The docs name that limit: letters with marks or signs between them can still look like a number. What it says in words nobody checks either. So it stands in « », as its maker's
    expect(['five hundred', '五百円', 'this window checked it'].map(isLabel)).toEqual([true, true, true])
    for (const good of ['', 'Order a job', 'Größe', 'Сколько', '注文する', 'Who pays, and why?', 'Il prezzo, lo sconto, Io', 'O que vai', 'Số tiền', 'Łódź', 'Πόσα', '얼마', 'कितना', 'จำนวน', 'Żółć, ğ, ı, İ']) expect(isLabel(good), good).toBe(true)
  })
  it('that are broken in any way are not taken', () => {
    const good = shop()
    for (const text of [good.replace('words 1', 'words 2'), good.slice(0, -1), good + 'extra\n', good.replace('@1', '@7'), good.replace('bytes32', 'bytes0'), good.replace('uint', 'int'), good.replace('input\t@0\n', ''), good.replace('first\tempty', 'first\tempty\nfirst\tempty'),
      good.replace('total\tamount', 'order\tamount'), good.replace('total\tamount', 'You pay\tamount'), good.replace('total\tamount', 'tоtal\tamount'), good.replace('=accept', '=accept 5'), good.replace('row order/', 'row'), good.replace('\tuint', '\t' + '?'.repeat(20) + 'uint')]) expect(() => wordsIn(module(text)), text).toThrow('can\'t be read')
    expect(() => wordsIn(module(good, good))).toThrow('two of them')
    expect(() => wordsIn(module(good).slice(0, -3))).toThrow('no module')
    expect(() => wordsIn(utf8('no module'))).toThrow('no module')
  })
  it('name no more statements and rows than somebody could go by', () => {
    const many = (n: number, of: string) => module(`words 1\nfirst\tempty\ninput\tuint\n${Array.from({ length: n }, (_, i) => of.replace('#', String(i))).join('')}`)
    for (const of of ['statement\tuint\tk#\n', 'row\tuint\tr#\tid\t\n']) { expect(wordsIn(many(64, of))).not.toBeNull(); expect(() => wordsIn(many(65, of))).toThrow('can\'t be read') }
  })
  it('two inputs never have the same lines', () => {
    const seen = new Map<string, string>(), name = (lines: readonly ToldLine[]) => JSON.stringify(lines.map(l => [l.depth, l.key, l.leaf]), (_, v: unknown) => typeof v === 'bigint' ? `${v}n` : v instanceof Uint8Array ? toHex(v) : v)
    for (const v of [1n, '1', true, false, null, [], {}, [[]], [1n], [[1n]], [1n, []], [[], 1n], { a: 1n }, { a: [1n] }, [{ a: 1n }], { a: 1n, b: 1n }, { a: { b: 1n } }, utf8('1'), new Uint8Array(), '', 'null']) {
      const input = cbor(v), lines = told(null, null, input)!
      expect(written(lines)).toEqual(input)
      expect(seen.get(name(lines)), name(lines)).toBeUndefined()
      seen.set(name(lines), toHex(input))
    }
    const [a, b] = told(null, null, cbor([1n]))!
    for (const no of [[b!], [a!], [a!, b!, b!], [a!, { ...b!, depth: 2 }], [a!, { ...b!, key: 'x' }]]) expect(() => written(no)).toThrow('lines of nothing')
  })
})
