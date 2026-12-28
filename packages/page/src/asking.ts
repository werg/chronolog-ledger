/** What the approval window has to see of a transaction before somebody signs it there (`transactionKind`). */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { assetId, Deal, LaidRow, Own, toHex, unitAsset } from '@chronolog-ledger/core'
import type { Signable } from '@chronolog-ledger/kit'
import type { LedgerSession } from '@chronolog-ledger/runtime/page'
import { rowPath, type AssetNamed, type TransactionAsked } from './asked.js'

/** What the ledger doesn't know: which units of a collection it is about, and what the page calls things and people. */
export interface AskingMore {
  readonly units?: readonly { readonly collection: Uint8Array; readonly unit: Uint8Array }[]
  /** By id (hex), of an asset or a person. */
  readonly names?: Readonly<Record<string, string>>
}

/** `who`: the key that is to sign, by its principal. */
export async function askingFor(app: LogApplicationSession, ledger: LedgerSession, { deal, own }: Signable, who: Uint8Array, { units = [], names = {} }: AskingMore = {}): Promise<TransactionAsked> {
  const laid = await Promise.all(deal.rows.flatMap(r => r.kind === 'row' ? [toHex(r.rowId)] : []).map(async row => [row, await ledger.row(row)] as const))
  const rows = laid.length === 0 ? null : await app.show(ledger.domain, laid.map(([row]) => ({ path: rowPath(ledger.domain, row), taker: null })))
  if (laid.length > 0 && rows === null) throw Object.assign(new Error('The ledger\'s signers have not said yet that these rows are there. Try again in a moment'), { code: 'LEDGER_ROWS_UNSIGNED' })
  // Whatever of the ledger's assets is named anywhere in it, by its id
  const bytes = { deal: Deal.encode(deal), own: Own.encode(own) }, said = [bytes.deal, bytes.own, ...laid.flatMap(([, row]) => row ? [LaidRow.encode(row)] : [])].map(toHex), named = (asset: Uint8Array) => said.some(s => s.includes(toHex(asset)))
  const known = new Map([...(await ledger.assets()).map(a => a.definition), ...deal.definitions].map(d => [toHex(assetId(d)), d])), assets: AssetNamed[] = []
  for (const [asset, definition] of known) if (said.some(s => s.includes(asset)) || deal.definitions.includes(definition)) assets.push({ definition, ...names[asset] !== undefined && { name: names[asset] } })
  for (const { collection, unit } of units) {
    const definition = known.get(toHex(collection)), asset = unitAsset(collection, unit), name = names[toHex(asset)]
    if (definition && (named(asset) || named(unit))) assets.push({ definition, unit, ...name !== undefined && { name } })
  }
  return { creator: ledger.genesis.creator, who, ...bytes, assets, rows, names }
}
