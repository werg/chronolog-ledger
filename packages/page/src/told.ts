/**
 * What a contract that this window has never heard of is told, in text. The window reads the values itself (`words.ts` of the kit). What they are called is the word of whoever made the
 * contract, and that can be somebody who means harm, so it is never mixed with the window's own: a label stands in « », which none can hold, a name is a plain word or stands in
 * quotes, and every line begins with a dot and its whole path. So it reads the same where a page draws all of it as one run of text.
 */
import { NotShown } from '@chronolog/peer-session/approval-window'
import { fromHex, sha256, toHex } from '@chronolog-ledger/core'
import { found, isKey, placeInList, type Leaf, type ToldLine } from '@chronolog-ledger/kit'

/** What a window knows that the lines don't say. */
export interface Around {
  /** Who that is, where the window knows: "you", "this contract". */
  who(id: Uint8Array): string | null
  /** An asset as the window calls it, or null where the page didn't give it. */
  asset(id: Uint8Array): { readonly label: string; some(amount: bigint): string } | null
  /** The row that is said to hold the asset of a sum, as far as it was seen. */
  row(prefix: string): readonly ToldLine[] | null
  time(ms: bigint): string
  span(ms: bigint): string
  /** Something that gets a place of its own, such as a long text: what is said instead. */
  apart(what: string, text: string): string
}
const MOST_BYTES = 64, MOST_TEXT = 200
/** Letters that run from right to left would turn the signs around them about. */
const TURNS = /[\u0590-\u08ff\ufb1d-\ufdff\ufe70-\ufeff\u{10800}-\u{10fff}\u{1e800}-\u{1efff}]/u

export function linesText(lines: readonly ToldLine[], around: Around): string {
  const out: string[] = [], path: string[] = []
  for (const [i, l] of lines.entries()) {
    path.length = Math.max(0, l.depth - 1)
    const place = placeInList(lines, i)
    if (l.key !== null && !isKey(l.key) && (l.key.length > MOST_TEXT || TURNS.test(l.key))) throw new NotShown('It holds a name that this window can\'t show, so it can\'t be approved here.')
    if (l.depth > 0) path.push(l.key === null ? place === null ? 'inside' : String(place + 1) : isKey(l.key) ? l.key : JSON.stringify(l.key))
    const name = path.join('.'), said = valueText(lines, i, name || 'the whole of it', around)
    // The record that everything stands in is no news
    if (l.depth === 0 && l.leaf.kind === 'record' && l.leaf.n > 0) continue
    out.push(`• ${name === '' ? '' : `${name}: `}${said}${l.label === '' ? '' : ` «${l.label}»`}`)
  }
  return out.length === 0 ? '• nothing' : out.join('\n')
}
function textOf(bytes: Uint8Array): string | null {
  try { return new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(bytes) } catch { return null }
}
function valueText(lines: readonly ToldLine[], i: number, name: string, around: Around): string {
  const { leaf, unit } = lines[i]!
  const quoted = (text: string): string => text.length > MOST_TEXT || TURNS.test(text) ? around.apart(name, text) : JSON.stringify(text)
  /** The asset at that place: of a list, the one at the same place in it. */
  const assetAt = (at: number | null): Uint8Array | null => {
    if (unit?.kind !== 'sum' && unit?.kind !== 'item') return null
    const from: readonly Leaf[] = unit.row === null ? found(lines, unit.path, i) : found(around.row(unit.row) ?? [], unit.path), one = from.length === 1 && at === null ? from[0] : from[at ?? -1]
    return one?.kind === 'bytes' && one.bytes.length === 32 ? one.bytes : null
  }
  switch (leaf.kind) {
    case 'nothing': return 'nothing'
    case 'flag': return leaf.is ? 'yes' : 'no'
    case 'list': return leaf.n === 0 ? 'an empty list' : leaf.n === 1 ? 'one thing' : `${leaf.n} things`
    case 'record': return leaf.n === 0 ? 'nothing in it' : 'the following'
    case 'holds': return 'bytes that say the following'
    case 'text': return quoted(leaf.text)
    case 'bytes': {
      const text = unit?.kind === 'text' ? textOf(leaf.bytes) : null
      if (text !== null) return quoted(text)
      if (leaf.bytes.length > MOST_BYTES) return `${leaf.bytes.length} bytes with the hash ${toHex(sha256(leaf.bytes))}`
      const who = leaf.bytes.length === 32 ? around.who(leaf.bytes) : null, asset = unit?.kind === 'asset' ? around.asset(leaf.bytes) : null
      return `${leaf.bytes.length === 0 ? 'no bytes' : toHex(leaf.bytes)}${who === null ? '' : ` (${who})`}${asset === null ? '' : ` = ${asset.label}`}`
    }
    case 'uint': case 'amount': {
      // No sum of the ledger is as big as that (`is_u128`): it is an id, or something else that its maker calls a sum
      if (leaf.n >> 128n > 0n) { const id = fromHex(leaf.n.toString(16).padStart(64, '0')), who = around.who(id); return `${toHex(id)}${who === null ? '' : ` (${who})`}` }
      const means = (): string | null => {
        switch (unit?.kind) {
          case 'time': return around.time(leaf.n)
          case 'span': return around.span(leaf.n)
          case 'bps': return `${leaf.n / 100n}${leaf.n % 100n === 0n ? '' : `.${String(leaf.n % 100n).padStart(2, '0').replace(/0$/u, '')}`}%`
          case 'sum': { const of = assetAt(placeInList(lines, i)); return of && (around.asset(of)?.some(leaf.n) ?? `so much of the asset ${toHex(of)}, in its smallest units`) }
          case 'item': { const of = leaf.n < 1000n ? assetAt(Number(leaf.n)) : null; return of && (around.asset(of)?.label ?? `the asset ${toHex(of)}`) }
          default: return null
        }
      }
      const said = means()
      return `${leaf.n}${said === null ? '' : ` = ${said}`}`
    }
  }
}
/** Whether something stands there only as its hash. */
export const isCut = (lines: readonly ToldLine[]): boolean => lines.some(({ leaf, unit }) => leaf.kind === 'bytes' && leaf.bytes.length > MOST_BYTES && !(unit?.kind === 'text' && textOf(leaf.bytes) !== null))
