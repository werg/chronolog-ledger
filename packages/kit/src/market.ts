import { codec, utf8, type Of } from '@chronolog-ledger/core'
import type { Sum } from './accounts.js'
import type { Asset } from './assets.js'
import type { Asking, IntentPlan, Party, Thing } from './intent.js'
import { accountOf } from './accounts.js'

/** A pool of two assets in which anybody trades one for the other (`crates/contracts/market`). That its shares never lose worth by what others do is proved. */
const { choice, id, list, record, u32, u64 } = codec
export const MarketWish = choice({ begin: {}, open: { payee: id, assets: list(id), brings: list(u64), share: id }, swap: { payee: id, side: u32, least: u64, brings: u64 }, leave: { payee: id, shares: u64 } })
export const PoolBook = record({ of: list(id), has: list(u64), share: id, shares: u64 })
export type PoolBook = Of<typeof PoolBook>
export const BOOK_KEY = utf8('book')
/** A pool goes by what comes in and not by who signs, so nobody's signature speaks to it. An approval window needs no word about it then. */
const noWord = { forSigners: [] } as const
const asked = (at: Thing | { readonly thing: null; readonly program: Uint8Array }, wish: Of<typeof MarketWish>, more: Partial<Asking> = {}): Asking => ({ ...at, input: MarketWish.encode(wish), reads: [BOOK_KEY], ...more })

/** Its account, which has to be there before an asset can name it as its issuer. */
export const newPool = (program: Uint8Array, by: Uint8Array): IntentPlan => ({ asks: [asked({ thing: null, program }, { kind: 'begin' })], signers: [by] })
/** Put in the first of both, for shares, which the pool issues. */
export function openPool(at: Thing, share: Asset, by: Party, puts: readonly [Sum, Sum]): IntentPlan {
  const who = accountOf(by), pool = asked(at, { kind: 'open', payee: who, assets: puts.map(p => p.resourceId), brings: puts.map(p => p.amount), share: share.resourceId }, { rows: [{ supply: share.resourceId }], pays: [{ of: share.resourceId, to: who }] })
  return { definitions: [share.definition], asks: [pool], takes: puts.map(p => ({ from: { owner: who, resourceId: p.resourceId }, amount: p.amount, to: at.thing, by })) }
}
/** Bring `brings` of one asset for at least `least` of the other. */
export function trade(at: Thing, book: PoolBook, by: Party, side: 0 | 1, brings: bigint, least: bigint): IntentPlan {
  const who = accountOf(by), given = book.of[side]!, got = book.of[1 - side]!
  return { asks: [asked(at, { kind: 'swap', payee: who, side, least, brings }, { ...noWord, rows: [{ owner: at.thing, resourceId: got }], pays: [{ of: got, to: who }] })],
    takes: [{ from: { owner: who, resourceId: given }, amount: brings, to: at.thing, by }], wants: [{ by, of: got, amount: least }] }
}
/** Give shares back for that part of all that lies there. */
export function leavePool(at: Thing, book: PoolBook, by: Party, shares: bigint): IntentPlan {
  const who = accountOf(by)
  return { asks: [asked(at, { kind: 'leave', payee: who, shares }, { ...noWord, rows: book.of.map(resourceId => ({ owner: at.thing, resourceId })), pays: book.of.map(of => ({ of, to: who })) })],
    takes: [{ from: { owner: who, resourceId: book.share }, amount: shares, to: { supply: book.share }, by }] }
}
