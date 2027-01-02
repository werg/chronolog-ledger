/** What the approval window has to see of a transaction before somebody signs it there (`transactionKind`). */
import { assetId, Deal, DealPlan, equalBytes, Own, sha256, SignedStatement, stateKey, toHex, treeRowPath, unitAsset, type Ask } from '@chronolog-ledger/core'
import { AccountWish, OpenBody, rowsNamed, told, wordsIn, type ToldLine, type Beside, type Signable } from '@chronolog-ledger/kit'
import type { LedgerSession } from '@chronolog-ledger/runtime/page'
import type { AssetNamed, TransactionAsked } from './asked.js'

/** What the ledger doesn't know: which units of a collection it is about, and what the page calls things and people. */
export interface AskingMore {
  readonly units?: readonly { readonly collection: Uint8Array; readonly unit: Uint8Array }[]
  /** By id (hex), of an asset or a person. */
  readonly names?: Readonly<Record<string, string>>
}
/** Rows of this log under a state that its signers signed (`LogApplicationSession.show`), or null while there is none. */
export type ShowsRows = (domain: string, rows: readonly { readonly path: ReturnType<typeof treeRowPath>; readonly taker: null }[]) => Promise<unknown>

/** All that is asked by it, also by a plan that somebody agrees to with it. */
function asksOf(deal: Pick<Deal, 'asks'>, account: Uint8Array | null): readonly Ask[] {
  return deal.asks.flatMap(a => {
    if (!account || !a.input || !equalBytes(a.program, account)) return [a]
    try {
      const wish = AccountWish.decode(a.input)
      return wish.kind === 'say' ? [a, ...DealPlan.decode(OpenBody.decode(wish.plan).plan).asks] : [a]
    } catch { return [a] }
  })
}

/** `who`: the key that is to sign, by its principal. */
export async function askingFor(ledger: LedgerSession, shows: ShowsRows, { deal, own, brings = [], statements = [] }: Signable & Beside, who: Uint8Array, { units = [], names = {} }: AskingMore = {}): Promise<TransactionAsked> {
  // The contracts that no window can know, and what of their state they are told about
  const others = asksOf(deal, ledger.accountProgram).filter(a => ![ledger.accountProgram, ledger.termsProgram].some(p => p && equalBytes(p, a.program)))
  const programs = new Map<string, Uint8Array>(), paths = new Map<string, ReturnType<typeof treeRowPath>>(), besides: Uint8Array[] = []
  for (const { at, program, first, input, brings: hash } of others) {
    const key = toHex(program), module = programs.get(key) ?? await ledger.module(program)
    // The window says that it doesn't know this one
    if (!module) continue
    programs.set(key, module)
    try {
      const words = wordsIn(module)
      if (!words || first) continue
      const alone = hash && brings.find(b => equalBytes(sha256(b), hash)), lines: ToldLine[] = [...input && told(words, words.input, input) || []]
      for (const shape of alone ? words.brings : []) { const its = told(words, shape, alone!); if (its) { lines.push(...its); break } }
      for (const { key: row } of rowsNamed(words, lines)) {
        paths.set(`${toHex(at)}/${toHex(row)}`, treeRowPath(deal.domainId, stateKey(at, row)))
        const value = await ledger.state(at, row)
        // An asset that stands there is one that the window has to know to say a sum
        if (value) besides.push(value)
      }
    } catch { /* It has words that no window takes */ }
  }
  const rows = paths.size === 0 ? null : await shows(deal.domainId, [...paths.values()].map(path => ({ path, taker: null })))
  // Whatever of the ledger's assets is named anywhere in it, by its id
  const bytes = { deal: Deal.encode(deal), own: Own.encode(own) }, beside = { brings, statements: statements.map(s => SignedStatement.encode(s)) }
  const said = [bytes.deal, bytes.own, ...beside.brings, ...beside.statements, ...besides].map(toHex), named = (asset: Uint8Array) => said.some(s => s.includes(toHex(asset)))
  const known = new Map([...(await ledger.assets()).map(a => a.definition), ...deal.definitions].map(d => [toHex(assetId(d)), d])), assets: AssetNamed[] = []
  for (const [asset, definition] of known) if (said.some(s => s.includes(asset)) || deal.definitions.includes(definition)) assets.push({ definition, ...names[asset] !== undefined && { name: names[asset] } })
  for (const { collection, unit } of units) {
    const definition = known.get(toHex(collection)), asset = unitAsset(collection, unit), name = names[toHex(asset)]
    if (definition && (named(asset) || named(unit))) assets.push({ definition, unit, ...name !== undefined && { name } })
  }
  return {
    creator: ledger.genesis.creator, who, ...bytes, assets, names, ...programs.size > 0 && { programs: [...programs.values()] },
    ...brings.length > 0 && { brings }, ...statements.length > 0 && { statements: beside.statements }, ...rows !== null && { rows },
  }
}
