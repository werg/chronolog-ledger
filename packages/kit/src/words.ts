/**
 * What a contract's module says of its own inputs (Spec 04 §5.1, written by `crates/book/src/described.rs` from the macros that read them), and an input read by it, line by line,
 * so that somebody sees what their signature tells a contract that their window has never heard of.
 *
 * A program's id is the hash of its module, so whoever hands the bytes over can't change its words. They are its maker's all the same, who can mean harm: a name or a label is shown
 * as theirs, and none can break out of where a window puts it (`isLabel`, `isKey`). **The lines are enough to write the input again** (`written`), so nothing of it can be
 * missing from them, whatever the words say.
 */
import { contentRef, decodeLedgerCbor, encodeLedgerCbor, equalBytes, toHex, utf8, type CborVal } from '@chronolog-ledger/core'

export type Shape =
  | { readonly kind: 'uint' | 'flag' | 'text' | 'bytes' | 'amount' | 'any' | 'empty' | 'raw' }
  | { readonly kind: 'sized'; readonly n: number }
  | { readonly kind: 'maybe' | 'list'; readonly of: Shape }
  | { readonly kind: 'type'; readonly n: number }
/** What a value stands for, where its maker says so. `sum`, `item`: the asset (or the list of them) at `path`, beside it or around it, or in the row `row`. */
export type Unit =
  | { readonly kind: 'time' | 'span' | 'bps' | 'asset' | 'text' }
  | { readonly kind: 'sum' | 'item'; readonly row: string | null; readonly path: readonly string[] }
  | { readonly kind: 'row'; readonly prefix: string }
  | { readonly kind: 'holds'; readonly of: Shape }
export interface FieldWords { readonly key: string; readonly shape: Shape; readonly unit: Unit | null; readonly label: string }
export interface CaseWords { readonly tag: string; readonly label: string; readonly fields: readonly FieldWords[] }
export type TypeWords =
  | { readonly kind: 'record'; readonly fields: readonly FieldWords[] }
  | { readonly kind: 'choice' | 'names'; readonly cases: readonly CaseWords[] }
export interface RowWords { readonly prefix: string; readonly by: '' | 'id' | 'u64' | 'u32' | 'u16' | 'rest'; readonly shape: Shape; readonly label: string }
export interface ContractWords {
  readonly first: Shape
  readonly input: Shape
  /** The bytes that it alone is shown are one of these. */
  readonly brings: readonly Shape[]
  /** By the name of the statement's type. */
  readonly statements: ReadonlyMap<string, Shape>
  readonly rows: readonly RowWords[]
  readonly types: readonly TypeWords[]
}

/** What one line of an input says. The containers have so many things in them, which are the lines below it that stand one deeper. */
export type Leaf =
  | { readonly kind: 'uint' | 'amount'; readonly n: bigint }
  | { readonly kind: 'bytes'; readonly bytes: Uint8Array }
  | { readonly kind: 'text'; readonly text: string }
  | { readonly kind: 'flag'; readonly is: boolean }
  | { readonly kind: 'nothing' }
  | { readonly kind: 'list' | 'record'; readonly n: number }
  /** Bytes that are themselves such a value: the one thing in it. */
  | { readonly kind: 'holds' }
export interface ToldLine {
  readonly depth: number
  /** The field of the record it stands in. */
  readonly key: string | null
  readonly leaf: Leaf
  /** What its maker calls it, and what it stands for by their word. */
  readonly label: string
  readonly unit: Unit | null
}

const SECTION = 'words', MAX_WORDS = 64 * 1024, MAX_TYPES = 128, MAX_NAMED = 64, MAX_LABEL = 80
/** The most lines that somebody is shown of one thing. Nobody reads more. */
export const MAX_LINES = 300
const KEY = /^[a-zA-Z][a-zA-Z0-9_]{0,39}$/u
// Letters and the marks that belong to them, single spaces, and , . ' - / ? ! &: no digit, no quote, no bracket, no sign of a currency, nothing that isn't seen,
// and no script that runs from right to left, which would turn what stands beside it about. What is true of it nobody checks: it can say "five hundred", or that somebody did check it
const LABEL = /^(?:[\p{L}][\p{M}]{0,2}|[,.'\-/?!&]| (?=[^ ]))*$/u, HIDDEN = /[\p{Default_Ignorable_Code_Point}\p{Me}\p{Lm}\p{C}\u0590-\u08ff\ufb1d-\ufdff\ufe70-\ufeff\u{10800}-\u{10fff}\u{1e800}-\u{1efff}]/u
// One label, one writing, out of those whose letters people write with. So no letter of one passes for that of another, and none is a letter just by name: clicks, tones, a middle dot
const LATIN = 'A-Za-z\\u00c0-\\u00d6\\u00d8-\\u00f6\\u00f8-\\u0148\\u014a-\\u017e\\u01a0\\u01a1\\u01af\\u01b0\\u0218-\\u021b\\u1e00-\\u1eff'
const WRITINGS = [
  LATIN, '\\u0400-\\u045f\\u0490-\\u04bf\\u04c1-\\u04ce\\u04d0-\\u04ff', '\\u0386\\u0388-\\u03ce', '\\p{scx=Han}\\p{scx=Hiragana}\\p{scx=Katakana}', '\\p{scx=Han}\\p{scx=Hangul}',
  ...['Armenian', 'Georgian', 'Ethiopic', 'Devanagari', 'Bengali', 'Gurmukhi', 'Gujarati', 'Oriya', 'Tamil', 'Telugu', 'Kannada', 'Malayalam', 'Sinhala', 'Thai', 'Lao', 'Khmer', 'Myanmar', 'Tibetan'].map(s => `\\p{scx=${s}}`),
].map(letters => new RegExp(`^[${letters}\\p{M},.'\\-/?!& ]*$`, 'u'))
/** A word of nothing but letters that look like 1 and 0, with a big O or two small ones in it, as in "You get lOO usd". The Italian "Il" and "lo" are none. */
const LIKE_A_NUMBER = /(?<!\p{L})(?=\p{L}*(?:[O\u039f\u041e]|[o\u03bf\u043e]\p{L}*[o\u03bf\u043e]))[OolI\u039f\u03bf\u0399\u041e\u043e\u0406]{2,}(?!\p{L})/u
export const isKey = (text: string): boolean => KEY.test(text)
export const isLabel = (text: string): boolean =>
  text.length <= MAX_LABEL && text === text.normalize('NFC') && !text.startsWith(' ') && LABEL.test(text) && !HIDDEN.test(text) && !LIKE_A_NUMBER.test(text) && WRITINGS.some(w => w.test(text))

const malformed = (why: string): Error => new Error(`The contract's words can't be read: ${why}`)

/** The custom section `words` of a module, or null where it has none. */
function sectionOf(module: Uint8Array): Uint8Array | null {
  let at = 8, found: Uint8Array | null = null
  const number = (end: number): number => {
    for (let n = 0, shift = 0; shift < 35; shift += 7) {
      if (at >= end) break
      const b = module[at++]!
      n += (b & 127) * 2 ** shift
      if (b < 128) return n
    }
    throw malformed('no module')
  }
  if (toHex(module.subarray(0, 8)) !== '0061736d01000000') throw malformed('no module')
  while (at < module.length) {
    const id = module[at++]!, size = number(module.length), end = at + size
    if (end > module.length) throw malformed('no module')
    if (id === 0) {
      const length = number(end), name = module.subarray(at, at + length)
      if (at + length > end) throw malformed('no module')
      if (equalBytes(name, utf8(SECTION))) {
        if (found) throw malformed('there are two of them')
        found = module.subarray(at + length, end)
      }
    }
    at = end
  }
  return found
}

/** What the module says of its inputs, or null where it says nothing. It throws where they can't be read, or where a name or a label could pass for something else. */
export function wordsIn(module: Uint8Array): ContractWords | null {
  const section = sectionOf(module)
  if (!section) return null
  if (section.length > MAX_WORDS) throw malformed('too long')
  let said: string
  try { said = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(section) } catch { throw malformed('no text') }
  const lines = said.split('\n')
  if (lines.pop() !== '' || lines.shift() !== 'words 1') throw malformed('another form')
  const most = lines.filter(l => l === 'record' || l === 'choice' || l === 'names').length
  if (most > MAX_TYPES) throw malformed('too many types')
  const label = (text: string | undefined): string => { if (text === undefined || !isLabel(text)) throw malformed('a label'); return text }
  const shape = (text: string | undefined, depth = 0): Shape => {
    if (!text || depth > 8) throw malformed('a shape')
    if (text[0] === '?' || text[0] === '*') return { kind: text[0] === '?' ? 'maybe' : 'list', of: shape(text.slice(1), depth + 1) }
    if (/^@(?:0|[1-9][0-9]{0,2})$/u.test(text) && Number(text.slice(1)) < most) return { kind: 'type', n: Number(text.slice(1)) }
    if (/^bytes[1-9][0-9]{0,4}$/u.test(text)) return { kind: 'sized', n: Number(text.slice(5)) }
    switch (text) { case 'uint': case 'flag': case 'text': case 'bytes': case 'amount': case 'any': case 'empty': case 'raw': return { kind: text } }
    throw malformed('a shape')
  }
  const unit = (text: string): Unit | null => {
    switch (text) { case '': return null; case 'time': case 'span': case 'bps': case 'asset': case 'text': return { kind: text } }
    const [, kind, of] = /^(sum|item|row|holds) (.+)$/u.exec(text) ?? []
    if (kind === 'holds') return { kind, of: shape(of) }
    if (kind === 'row') return { kind, prefix: of! }
    const [, row, path] = /^(?:([^:]+):)?([a-zA-Z0-9_.]+)$/u.exec(of ?? '') ?? []
    if ((kind !== 'sum' && kind !== 'item') || !path) throw malformed('a unit')
    return { kind, row: row ?? null, path: path.split('.') }
  }
  const field = (line: string): FieldWords => {
    const [key, of, stands, called, ...more] = line.split('\t')
    if (!key || !isKey(key) || stands === undefined || more.length > 0) throw malformed('a field')
    return { key, shape: shape(of), unit: unit(stands), label: label(called) }
  }
  const head = new Map<string, Shape>(), brings: Shape[] = [], statements = new Map<string, Shape>(), rows: RowWords[] = [], types: TypeWords[] = []
  let i = 0
  for (; i < lines.length; i++) {
    const [what, of, ...rest] = lines[i]!.split('\t')
    if (rest.length === 0 && (what === 'first' || what === 'input') && !head.has(what)) head.set(what, shape(of))
    else if (rest.length === 0 && what === 'brings') brings.push(shape(of))
    else if (rest.length === 1 && what === 'statement' && /^[\x21-\x7e]{1,100}$/u.test(rest[0]!) && !statements.has(rest[0]!) && statements.size < MAX_NAMED) statements.set(rest[0]!, shape(of))
    else if (rest.length === 3 && what === 'row') {
      const by = (['', 'id', 'u64', 'u32', 'u16', 'rest'] as const).find(b => b === rest[1])
      if (by === undefined || !/^[\x21-\x7e]{1,60}$/u.test(rest[0]!) || rows.length === MAX_NAMED) throw malformed('a row')
      rows.push({ prefix: rest[0]!, by, shape: shape(of), label: label(rest[2]) })
    } else break
  }
  while (i < lines.length) {
    const kind = lines[i++]!
    const fields = (): FieldWords[] => {
      const out: FieldWords[] = []
      while (i < lines.length && lines[i]!.includes('\t') && !lines[i]!.startsWith('=')) out.push(field(lines[i++]!))
      if (new Set(out.map(f => f.key)).size !== out.length) throw malformed('a field twice')
      return out
    }
    if (kind === 'record') { types.push({ kind, fields: fields() }); continue }
    if (kind !== 'choice' && kind !== 'names') throw malformed('another line')
    const cases: CaseWords[] = []
    while (i < lines.length && lines[i]!.startsWith('=')) {
      const [tag, called, ...more] = lines[i++]!.slice(1).split('\t')
      if (!tag || !isKey(tag) || more.length > 0 || cases.some(c => c.tag === tag)) throw malformed('a case')
      cases.push({ tag, label: label(called), fields: kind === 'choice' ? fields() : [] })
    }
    types.push({ kind, cases })
  }
  const first = head.get('first'), input = head.get('input')
  if (!first || !input) throw malformed('nothing of what it begins with, or is asked')
  return { first, input, brings, statements, rows, types }
}
/** The words of the program `program`, out of the bytes that somebody says it has. It throws where it has others. */
export function wordsOf(program: Uint8Array, module: Uint8Array): ContractWords | null {
  if (!equalBytes(contentRef(module), program)) throw new Error('These are the bytes of another program')
  return wordsIn(module)
}

const RAW: Shape = { kind: 'any' }
/**
 * `bytes` as its lines, by the contract's words, or null where no program that reads just that would take them. `words` null: as they are, with nothing said about them. Whatever
 * stands there is in the lines, or there are none: they are written again, and have to give the same bytes.
 */
export function told(words: ContractWords | null, shape: Shape | null, bytes: Uint8Array): readonly ToldLine[] | null {
  if (shape?.kind === 'empty') return bytes.length === 0 ? [] : null
  if (shape?.kind === 'raw') return null
  const out: ToldLine[] = []
  const line = (depth: number, key: string | null, leaf: Leaf, label: string, unit: Unit | null) => {
    if (out.length >= MAX_LINES) throw new Error('too many lines')
    out.push({ depth, key, leaf, label, unit })
  }
  const not = (): never => { throw new Error('not of this shape') }
  const raw = (v: CborVal, depth: number, key: string | null, label: string, unit: Unit | null): void => {
    switch (v.tag) {
      case 'uint': return line(depth, key, { kind: 'uint', n: v.value }, label, unit)
      case 'bytes': return line(depth, key, { kind: 'bytes', bytes: v.value }, label, unit)
      case 'text': return line(depth, key, { kind: 'text', text: v.value }, label, unit)
      case 'bool': return line(depth, key, { kind: 'flag', is: v.value }, label, unit)
      case 'null': return line(depth, key, { kind: 'nothing' }, label, unit)
      case 'array': line(depth, key, { kind: 'list', n: v.items.length }, label, unit); for (const x of v.items) raw(x, depth + 1, null, '', null); return
      case 'map': line(depth, key, { kind: 'record', n: v.entries.length }, label, unit); for (const [k, x] of v.entries) raw(x, depth + 1, k.tag === 'text' ? k.value : not(), '', null); return
    }
  }
  const fields = (entries: readonly [CborVal, CborVal][], of: readonly FieldWords[], depth: number): void => {
    if (entries.length !== of.length) not()
    for (const [k, x] of entries) {
      const f = k.tag === 'text' ? of.find(f => f.key === k.value) : undefined
      if (!f) return not()
      go(x, f.shape, depth, f.key, f.label, f.unit)
    }
  }
  const go = (v: CborVal, s: Shape, depth: number, key: string | null, label: string, unit: Unit | null): void => {
    switch (s.kind) {
      case 'any': return raw(v, depth, key, label, unit)
      case 'empty': case 'raw': return not()
      case 'maybe': return v.tag === 'null' ? raw(v, depth, key, label, null) : go(v, s.of, depth, key, label, unit)
      case 'uint': return v.tag === 'uint' ? raw(v, depth, key, label, unit) : not()
      case 'flag': return v.tag === 'bool' ? raw(v, depth, key, label, unit) : not()
      case 'text': return v.tag === 'text' ? raw(v, depth, key, label, unit) : not()
      case 'sized': return v.tag === 'bytes' && v.value.length === s.n ? raw(v, depth, key, label, unit) : not()
      case 'amount': return v.tag === 'bytes' && v.value.length === 32 ? line(depth, key, { kind: 'amount', n: BigInt('0x' + toHex(v.value)) }, label, unit) : not()
      case 'bytes':
        if (v.tag !== 'bytes') return not()
        if (unit?.kind !== 'holds') return raw(v, depth, key, label, unit)
        line(depth, key, { kind: 'holds' }, label, null)
        return go(decodeLedgerCbor(v.value), unit.of, depth + 1, null, '', null)
      case 'list':
        if (v.tag !== 'array') return not()
        line(depth, key, { kind: 'list', n: v.items.length }, label, null)
        for (const x of v.items) go(x, s.of, depth + 1, null, '', unit)
        return
      case 'type': {
        const t = words?.types[s.n]
        if (!t) return not()
        if (t.kind === 'names') {
          const named = v.tag === 'text' ? t.cases.find(c => c.tag === v.value) : undefined
          return named ? raw(v, depth, key, label || named.label, null) : not()
        }
        if (v.tag !== 'map') return not()
        if (t.kind === 'record') { line(depth, key, { kind: 'record', n: v.entries.length }, label, null); return fields(v.entries, t.fields, depth + 1) }
        const [kind, ...rest] = v.entries, one = t.cases.find(c => kind?.[0].tag === 'text' && kind[0].value === 'kind' && kind[1].tag === 'text' && kind[1].value === c.tag)
        if (!one) return not()
        line(depth, key, { kind: 'record', n: v.entries.length }, label, null)
        raw(kind![1], depth + 1, 'kind', one.label, null)
        return fields(rest, one.fields, depth + 1)
      }
    }
  }
  try {
    go(decodeLedgerCbor(bytes), shape ?? RAW, 0, null, '', null)
    return equalBytes(written(out), bytes) ? out : null
  } catch { return null }
}
/** Reads it by its words or, where they don't fit or there are none, as it is. Null: it is nothing that the ledger's encoding can hold, or too long for anybody to read. */
export function toldOrRaw(words: ContractWords | null, shape: Shape | null, bytes: Uint8Array): { readonly lines: readonly ToldLine[]; readonly named: boolean } | null {
  const lines = words && shape ? told(words, shape, bytes) : null
  if (lines) return { lines, named: true }
  const raw = bytes.length === 0 ? [] : told(null, null, bytes)
  return raw && { lines: raw, named: false }
}

const nothing = (): Error => new Error('These are the lines of nothing')
/** The bytes of which these are the lines: two inputs never have the same ones. It throws where they are the lines of nothing. */
export function written(lines: readonly ToldLine[]): Uint8Array {
  let at = 0
  const next = (depth: number): readonly [string | null, CborVal] => {
    const l = lines[at++]
    if (!l || l.depth !== depth) throw nothing()
    const several = (n: number) => Array.from({ length: n }, () => next(depth + 1))
    const value = (): CborVal => {
      switch (l.leaf.kind) {
        case 'uint': return { tag: 'uint', value: l.leaf.n }
        case 'amount': return { tag: 'bytes', value: Uint8Array.from({ length: 32 }, (_, i) => Number(((l.leaf as { n: bigint }).n >> BigInt(8 * (31 - i))) & 255n)) }
        case 'bytes': return { tag: 'bytes', value: l.leaf.bytes }
        case 'text': return { tag: 'text', value: l.leaf.text }
        case 'flag': return { tag: 'bool', value: l.leaf.is }
        case 'nothing': return { tag: 'null' }
        case 'holds': return { tag: 'bytes', value: encodeLedgerCbor(next(depth + 1)[1]) }
        case 'list': return { tag: 'array', items: several(l.leaf.n).map(([key, v]) => { if (key !== null) throw nothing(); return v }) }
        case 'record': return { tag: 'map', entries: several(l.leaf.n).map(([key, v]) => { if (key === null) throw nothing(); return [{ tag: 'text', value: key }, v] }) }
      }
    }
    return [l.key, value()]
  }
  if (lines.length === 0) return new Uint8Array()
  const [key, value] = next(0)
  if (key !== null || at !== lines.length) throw nothing()
  return encodeLedgerCbor(value)
}

/** The value at `path` in what `lines` say, from the record that the line `from` stands in, or from one around it. -1: from the whole. */
export function found(lines: readonly ToldLine[], path: readonly string[], from = -1): readonly Leaf[] {
  /** The fields of the record or things of the list at `i`. */
  const inside = (i: number) => {
    const out: number[] = []
    for (let j = i + 1; j < lines.length && lines[j]!.depth > lines[i]!.depth; j++) if (lines[j]!.depth === lines[i]!.depth + 1) out.push(j)
    return out
  }
  const around = (i: number) => { let j = i - 1; while (j >= 0 && lines[j]!.depth >= lines[i]!.depth) j--; return j }
  const down = (i: number): number => path.reduce((at, key) => at < 0 ? at : inside(at).find(j => lines[j]!.key === key) ?? -1, i)
  let hit = -1
  if (from < 0) hit = path.length === 0 ? 0 : down(0)
  else for (let i = around(from); i >= 0 && hit < 0; i = around(i)) hit = down(i)
  if (hit < 0 || !lines[hit]) return []
  return lines[hit]!.leaf.kind === 'list' ? inside(hit).map(j => lines[j]!.leaf) : [lines[hit]!.leaf]
}
/** Which thing of its list the line is, counted from 0, or null where it stands in none. */
export function placeInList(lines: readonly ToldLine[], i: number): number | null {
  let j = i - 1, n = 0
  for (; j >= 0 && lines[j]!.depth >= lines[i]!.depth; j--) if (lines[j]!.depth === lines[i]!.depth) n++
  return j >= 0 && lines[j]!.leaf.kind === 'list' ? n : null
}

/** The key of the row that a value names, by the words for such rows, or null where it can't name one. */
export function rowKeyOf(row: RowWords, by: Leaf | null): Uint8Array | null {
  const front = utf8(row.prefix), rest = (() => {
    if (row.by === '') return new Uint8Array()
    if (row.by === 'id') return by?.kind === 'bytes' && by.bytes.length === 32 ? by.bytes : null
    if (row.by === 'rest' || by?.kind !== 'uint') return null
    const size = Number(row.by.slice(1)) / 8
    return by.n < 1n << BigInt(8 * size) ? Uint8Array.from({ length: size }, (_, i) => Number(by.n >> BigInt(8 * (size - 1 - i)) & 255n)) : null
  })()
  return rest && Uint8Array.from([...front, ...rest])
}
/** The row that a line is about: the one that its value names, or that holds the asset of its sum. Null: it says of none. `key` null: nobody can say which it is by the words alone. */
export function rowOf(words: ContractWords, { leaf, unit }: ToldLine): { readonly prefix: string; readonly row: RowWords | null; readonly key: Uint8Array | null } | null {
  const prefix = leaf.kind === 'nothing' ? null : unit?.kind === 'row' ? unit.prefix : unit?.kind === 'sum' || unit?.kind === 'item' ? unit.row : null
  if (prefix === null) return null
  const row = words.rows.find(r => r.prefix === prefix) ?? null
  return { prefix, row, key: row && rowKeyOf(row, unit?.kind === 'row' ? leaf : null) }
}
/** All rows of the contract's state that something it is told is about. */
export function rowsNamed(words: ContractWords, lines: readonly ToldLine[]): readonly { readonly row: RowWords; readonly key: Uint8Array }[] {
  const out = new Map<string, { row: RowWords; key: Uint8Array }>()
  for (const line of lines) {
    const { row, key } = rowOf(words, line) ?? {}
    if (row && key) out.set(toHex(key), { row, key })
  }
  return [...out.values()]
}
/** A row of its state by its words: whichever of those with that prefix fits. */
export function toldRow(words: ContractWords, prefix: string, value: Uint8Array): readonly ToldLine[] | null {
  for (const row of words.rows) if (row.prefix === prefix) { const lines = told(words, row.shape, value); if (lines) return lines }
  return null
}
