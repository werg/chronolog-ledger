import { newContract } from './intent.js'
import { codec, compareBytes, concatBytes, utf8, type Of } from '@chronolog-ledger/core'
import { accountOf, newOnce, type Sum } from './accounts.js'
import type { Asset } from './assets.js'
import type { Asking, IntentPlan, Party, Contract } from './intent.js'

/** A pool of two assets in which anybody trades one for the other (`crates/contracts/market`). That its shares never lose worth by what others do is proved. */
const { amount, choice, id, list, nullable, record, u32, u64 } = codec
/**
 * How a pool can guard against a hole that nobody has found yet, chosen as it opens and for good (Spec 17 §9). One part in `days` of each asset leaves in a day, in
 * the order in which people said that they leave, so everybody is through that many days later at the latest. That is proved. Trading can be stopped for `stopMs` by those who
 * together hold one part in `oneIn` of the shares and have laid them down (`keepSay`) for `holdMs`, and by `stopper`, each once in `holdMs`. Leaving can't be stopped.
 *
 * Nobody has a power over the program of a pool that others have money in (Spec 04 §6).
 */
export const PoolLimit = record({ days: u32, holdMs: u64, oneIn: u32, stopMs: u64, stopper: nullable(id) })
export type PoolLimit = Of<typeof PoolLimit>
/** What a pool begins with: who may open it. Money can lie there before it is opened. */
const PoolOpening = record({ owner: id })
export const MarketWish = choice({
  open: { payee: id, assets: list(id), brings: list(u64), limit: nullable(PoolLimit), share: id }, swap: { payee: id, side: u32, least: u64, brings: u64 },
  leave: { payee: id, shares: u64, ticket: nullable(id) }, collect: { ticket: id }, keep: { owner: id, shares: u64 }, back: { owner: id }, stop: { owners: list(id) },
})
const Line = record({ announced: amount, day: u64, left: u64, most: list(u64), through: amount, within: u64 })
export const PoolBook = record({ of: list(id), has: list(u64), limit: nullable(record({ limit: PoolLimit, lines: list(Line), open: u64, stoppedUntil: u64, stopperFrom: u64 })), share: id, shares: u64 })
export type PoolBook = Of<typeof PoolBook>
/** What somebody has coming who leaves a pool with a limit: `gets` of each asset, by `day` (since 1970) at the latest. */
export const PoolTicket = record({ day: u64, gets: list(u64), payee: id, places: list(amount) })
export type PoolTicket = Of<typeof PoolTicket>
/** Shares that somebody has laid down to have a say, and from when on they count. */
export const PoolSay = record({ from: u64, shares: u64 })
export const BOOK_KEY = utf8('book')
export const ticketKey = (ticket: Uint8Array): Uint8Array => concatBytes(utf8('out/'), ticket)
export const sayKey = (owner: Uint8Array): Uint8Array => concatBytes(utf8('say/'), owner)
/** A tenth a day. A tenth of the shares stops the trading for three days, once in thirty. */
export const USUAL_LIMIT: PoolLimit = { days: 10, oneIn: 10, holdMs: 30n * 86_400_000n, stopMs: 3n * 86_400_000n, stopper: null }

/** A pool goes by what comes in and not by who signs, so nobody's signature counts there. An approval window shows what it is asked and what could leave it all the same. */
const noWord = { forSigners: [] } as const
const asked = (at: Contract, wish: Of<typeof MarketWish>, more: Partial<Asking> = {}): Asking => ({ ...at, input: MarketWish.encode(wish), ...more })
/** What the pool pays out of each of its assets, all of it to one account. */
const paysAll = (it: Contract, book: PoolBook, to: Uint8Array): Partial<Asking> => ({ from: book.of.map(resourceId => ({ owner: it.at, resourceId })), pays: book.of.map(of => ({ of, to })) })

/** A pool that `by` may open. Its id is known at once, so its shares can be defined with it as their issuer and it can be opened in the plan that begins it. */
export const newPool = (program: Uint8Array, by: Uint8Array): IntentPlan => ({ asks: [newContract(program, PoolOpening.encode({ owner: by }))], signers: [by] })
/** Put in the first of both, for shares, which the pool issues. */
export function openPool(it: Contract, share: Asset, by: Party, puts: readonly [Sum, Sum], limit: PoolLimit | null = null): IntentPlan {
  const who = accountOf(by), pool = asked(it, { kind: 'open', payee: who, assets: puts.map(p => p.resourceId), brings: puts.map(p => p.amount), limit, share: share.resourceId }, { from: [{ supply: share.resourceId }], pays: [{ of: share.resourceId, to: who }] })
  return { definitions: [share.definition], asks: [pool], gives: puts.map(p => ({ from: { owner: by, resourceId: p.resourceId }, amount: p.amount, to: it.at })) }
}
/** Bring `brings` of one asset for at least `least` of the other. */
export function trade(it: Contract, book: PoolBook, by: Party, side: 0 | 1, brings: bigint, least: bigint): IntentPlan {
  const who = accountOf(by), given = book.of[side]!, got = book.of[1 - side]!
  return { asks: [asked(it, { kind: 'swap', payee: who, side, least, brings }, { ...noWord, from: [{ owner: it.at, resourceId: got }], pays: [{ of: got, to: who }] })],
    gives: [{ from: { owner: by, resourceId: given }, amount: brings, to: it.at }], wants: [{ by, of: got, amount: least }] }
}
/**
 * Give shares back for that part of all that lies there. From a pool with a limit, what isn't through yet waits under `ticket` (`collect`). What it comes to is settled
 * now, whatever happens to the pool later.
 */
export function leavePool(it: Contract, book: PoolBook, by: Party, shares: bigint, ticket: Uint8Array | null = book.limit && newOnce()): IntentPlan {
  const who = accountOf(by)
  return { asks: [asked(it, { kind: 'leave', payee: who, shares, ticket }, { ...noWord, ...paysAll(it, book, who) })],
    gives: [{ from: { owner: by, resourceId: book.share }, amount: shares, to: { supply: book.share } }] }
}
/** What is through by now goes to whoever left. Anybody can do that for them. */
export const collect = (it: Contract, book: PoolBook, ticket: Uint8Array, waits: PoolTicket, by: Uint8Array): IntentPlan =>
  ({ signers: [by], asks: [asked(it, { kind: 'collect', ticket }, { ...noWord, ...paysAll(it, book, waits.payee) })] })
/** Lay shares down to have a say, on top of those that lie there. They stay `by`'s, and all of them count from `holdMs` later on. */
export function keepSay(it: Contract, book: PoolBook, by: Uint8Array, shares: bigint): IntentPlan {
  return { asks: [asked(it, { kind: 'keep', owner: by, shares }, { signers: [by] })], gives: [{ from: { owner: by, resourceId: book.share }, amount: shares, to: it.at }] }
}
/** How much of one of its lines is through on `day` if nobody does anything until then, as the contract reckons it. */
export function throughOn(line: Of<typeof Line>, day: bigint): bigint {
  const most = [...line.most], days = BigInt(most.length)
  let { announced, through, within } = line
  for (let at = line.day + 1n; at <= day && through < announced; at++) {
    most[Number(at % days)] = within
    const part = (most.reduce((a, b) => a > b ? a : b) + days - 2n) / (days - 1n), goes = announced - through < part ? announced - through : part
    through += goes; within -= goes
  }
  return through
}
/** Whether any of what `waits` could be collected on `day`. */
export const isReady = (book: PoolBook, waits: PoolTicket, day: bigint): boolean =>
  book.limit !== null && book.limit.lines.some((line, i) => waits.gets[i]! > 0n && waits.places[i]! <= throughOn(line, day))
/** Have all of them back, at any time. */
export const endSay = (it: Contract, book: PoolBook, by: Uint8Array): IntentPlan =>
  ({ asks: [asked(it, { kind: 'back', owner: by }, { signers: [by], from: [{ owner: it.at, resourceId: book.share }], pays: [{ of: book.share, to: by }] })] })
/** These stop the trading together. Each of them signs. */
export function stopTrading(it: Contract, by: readonly Uint8Array[]): IntentPlan {
  const owners = [...by].sort(compareBytes)
  return { asks: [asked(it, { kind: 'stop', owners }, { signers: owners })] }
}
/** Whoever the limit names stops it. */
export const stopAsNamed = (it: Contract, by: Uint8Array): IntentPlan => ({ asks: [asked(it, { kind: 'stop', owners: [] }, { signers: [by] })] })
