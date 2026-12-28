import { assetId, sha256, unitAsset, utf8, type Definition } from '@chronolog-ledger/core'
import { accountOf, type Sum } from './accounts.js'
import type { Asking, IntentPlan, LedgerId, Party, Giving } from './intent.js'

/**
 * Assets: money, points, shares (amounts), and tickets, credentials, works (units). Only its issuer makes more of one. That is a key, or a contract: then others make
 * some of it by a right within limits (`mints`), and its program can ask for whatever it likes. Whoever has something may destroy it.
 */
export interface AssetTerms {
  readonly name: string
  readonly kind?: Definition['kind']
  readonly decimals?: number
  /** `fixed`: never more than what is made with the definition. A number: that much at most at a time. Default: as much as its issuer likes. */
  readonly supply?: 'fixed' | bigint
  /** Who can freeze what others have of it (`freeze`): a key, or a thing. Once and for good. Default: nobody ever. */
  readonly freezer?: Uint8Array
  /** Hash of the terms or the picture the asset stands for; default, of its name. */
  readonly metadataDigest?: Uint8Array
}
/** An asset with the id that everything else knows it by. */
export interface Asset { readonly resourceId: Uint8Array; readonly definition: Definition }
export const assetOf = (definition: Definition): Asset => ({ resourceId: assetId(definition), definition })
export function asset(ledger: LedgerId, issuer: Uint8Array, t: AssetTerms): Asset {
  const salt = sha256(utf8(t.name)), maxSupply = typeof t.supply === 'bigint' ? t.supply : null
  return assetOf({ kind: t.kind ?? 'fungible', originLogId: ledger.logId, originDomainId: ledger.domainId, issuerPrincipalId: issuer, freezer: t.freezer ?? null, salt, displayDecimals: t.decimals ?? 0, maxSupply,
    mintedBy: t.supply === 'fixed' ? 'nobody' : 'issuer', metadataDigest: t.metadataDigest ?? salt })
}

/** An amount as people write it, `12.5`, for an asset of so many decimals. */
export function formatAmount(amount: bigint, decimals: number): string {
  const digits = (amount < 0n ? -amount : amount).toString().padStart(decimals + 1, '0'), at = digits.length - decimals
  const part = digits.slice(at).replace(/0+$/, '')
  return (amount < 0n ? '-' : '') + digits.slice(0, at) + (part && '.' + part)
}
/** What a person typed as an amount, exactly; null unless it is one, above zero and with no more decimals than the asset has. */
export function parseAmount(text: string, decimals: number): bigint | null {
  const m = /^(\d{1,60})(?:\.(\d+))?$/.exec(text.trim()), part = m?.[2] ?? ''
  if (!m || part.length > decimals) return null
  const n = BigInt(m[1]! + part.padEnd(decimals, '0'))
  return n > 0n ? n : null
}

/** So much of an asset, or one unit of a collection. */
export type Quantity = { readonly amount: bigint } | { readonly unit: Uint8Array }
export type Issue = { readonly to: Uint8Array | Asking } & Quantity
const supplied = (supply: Uint8Array, q: Quantity) => 'unit' in q ? { supply, unit: q.unit } : { supply }
const howMuch = (q: Quantity) => 'unit' in q ? 1n : q.amount
/** Make more, on the word of its issuer, or by a right to (`byRight`). */
export const issue = ({ resourceId }: Pick<Asset, 'resourceId'>, by: Party, to: readonly Issue[]): IntentPlan =>
  ({ gives: to.map((t): Giving => ({ from: { ...supplied(resourceId, t), by }, amount: howMuch(t), to: t.to })) })
/** Define an asset and make the first of it. */
export const defineAsset = (a: Asset, by: Party, first: readonly Issue[] = []): IntentPlan => ({ ...issue(a, by, first), definitions: [a.definition], ...by instanceof Uint8Array ? { signers: [by] } : { asks: [by] } })
/** Destroy something of one's own. */
export const burn = ({ resourceId }: Pick<Asset, 'resourceId'>, from: Party, what: Quantity): IntentPlan => ({ gives: [{ from: { owner: from,
  resourceId: 'unit' in what ? unitAsset(resourceId, what.unit) : resourceId }, amount: howMuch(what), to: supplied(resourceId, what) }] })

/** Whose, of what, and why: the hash of a text for them that says it, and where they can object. */
export interface Freezing { readonly owner: Uint8Array; readonly resourceId: Uint8Array; readonly unit?: Uint8Array; readonly reason: Uint8Array }
const frozen = (all: readonly Freezing[], by: Party, freeze: boolean): IntentPlan =>
  ({ freezes: all.map(f => ({ owner: f.owner, resourceId: f.resourceId, unit: f.unit ?? null, freeze, reason: f.reason })), ...by instanceof Uint8Array ? { signers: [by] } : { asks: [by] } })
/** Nothing that these have of the asset leaves them from now on. `by`: the asset's freezer. A thing has to decide about the whole transaction, as an account of several people does. */
export const freeze = (all: readonly Freezing[], by: Party): IntentPlan => frozen(all, by, true)
export const release = (all: readonly Freezing[], by: Party): IntentPlan => frozen(all, by, false)
/** One unit of a collection, as it lies in accounts. */
export const unitOf = (collection: Uint8Array, unit: Uint8Array): Sum => ({ resourceId: unitAsset(collection, unit), amount: 1n })
