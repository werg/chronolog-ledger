/** What the approval window has to see of a transaction before somebody signs it there (`transactionKind`). */
import type { LogApplicationSession } from '@chronolog/peer-session/log-service'
import { assetId, IntentBody, LaidRow, toHex, unitAsset, type Cost } from '@chronolog-ledger/core'
import type { LedgerSession } from '@chronolog-ledger/runtime/page'
import { rowPath, type AssetNamed, type TransactionAsked } from './asked.js'

/** What the ledger doesn't know: which units of a collection it is about, and what the page calls things and people. */
export interface AskingMore {
  readonly units?: readonly { readonly collection: Uint8Array; readonly unit: Uint8Array }[]
  /** What it costs `who` at most that this device enters it (`LedgerSession.cost`). */
  readonly cost?: Cost | null
  /** By id (hex), of an asset or a person. */
  readonly names?: Readonly<Record<string, string>>
}

/** `who`: the key that is to sign or to pay, by its principal. */
export async function askingFor(app: LogApplicationSession, ledger: LedgerSession, body: IntentBody, who: Uint8Array, { units = [], names = {}, cost = null }: AskingMore = {}): Promise<TransactionAsked> {
  const laid = await Promise.all(body.rows.flatMap(r => r.kind === 'row' ? [toHex(r.rowId)] : []).map(async row => [row, await ledger.row(row)] as const))
  const rows = laid.length === 0 ? null : await app.show(ledger.domain, laid.map(([row]) => ({ path: rowPath(row), taker: null })))
  if (laid.length > 0 && rows === null) throw Object.assign(new Error('The ledger\'s signers have not said yet that these rows are there. Try again in a moment'), { code: 'LEDGER_ROWS_UNSIGNED' })
  // Whatever of the ledger's assets is named anywhere in it, by its id
  const bytes = IntentBody.encode(body), said = [bytes, ...laid.flatMap(([, row]) => row ? [LaidRow.encode(row)] : [])].map(toHex), named = (asset: Uint8Array) => said.some(s => s.includes(toHex(asset)))
  const known = new Map([...(await ledger.assets()).map(a => a.definition), ...body.definitions].map(d => [toHex(assetId(d)), d])), assets: AssetNamed[] = []
  for (const [asset, definition] of known) if (said.some(s => s.includes(asset)) || cost && toHex(cost.asset) === asset || body.definitions.includes(definition)) assets.push({ definition, ...names[asset] !== undefined && { name: names[asset] } })
  for (const { collection, unit } of units) {
    const definition = known.get(toHex(collection)), asset = unitAsset(collection, unit), name = names[toHex(asset)]
    if (definition && (named(asset) || named(unit))) assets.push({ definition, unit, ...name !== undefined && { name } })
  }
  return { creator: ledger.genesis.creator, who, body: bytes, assets, rows, names, cost }
}
