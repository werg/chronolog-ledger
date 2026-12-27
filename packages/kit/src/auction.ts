import { codec, concatBytes, fixedBytes, prefixedHash, utf8, type Of } from '@chronolog-ledger/core'
import { accountOf } from './accounts.js'
import type { Asking, IntentPlan, Party, Thing } from './intent.js'
import { bidCost } from './sums.js'

/**
 * Sealed bids for one lot, and one price for everybody who wins (`crates/contracts/solver_auction`, Spec 26 §3).
 *
 * Bids are public hashes first and are opened together later, so nobody can answer another's bid, and what a round comes to doesn't depend on the order of its
 * bids. Whoever didn't win has the whole deposit back when the round is cleared, which anybody may do. Whoever didn't open their bid loses the round's `forfeit` to the seller.
 */
const { amount, choice, flag, id, list, record, u64 } = codec

const BID_COMMIT_TAG = 'chronolog-ledger/bid-commit/v1'
/** The places of a round, as `solver_auction::MAX_BIDDERS`. */
export const AUCTION_MAX_BIDDERS = 6

function u64Bytes(n: bigint): Uint8Array {
  if (n < 0n || n >= 1n << 64n) throw new RangeError('auction: not a u64')
  const out = new Uint8Array(8)
  new DataView(out.buffer).setBigUint64(0, n, false)
  return out
}

/** Contract initialization marker state key (`b"init"`). */
export const AUCTION_INIT_KEY = utf8('init')
/** Per-round state key (`b"round/" || roundId`, 38 bytes). */
export const auctionRoundKey = (roundId: Uint8Array): Uint8Array =>
  concatBytes(utf8('round/'), fixedBytes(roundId, 32))

/** A bid in its round. Until it is revealed, its quantity and price are 0. */
export const SealedBid = record({
  bidder: id,
  deposit: amount,
  quantity: u64,
  commitHash: id,
  maxPriceNum: u64,
})
export type SealedBid = Of<typeof SealedBid>

/** What stands at `auctionRoundKey`. Once cleared, it has no bids any more. */
export const AuctionRound = record({
  bids: list(SealedBid),
  seller: id,
  supply: u64,
  cleared: flag,
  forfeit: amount,
  payAsset: id,
  sellAsset: id,
  commitEndMs: u64,
  revealEndMs: u64,
  reservePrice: u64,
  clearingPrice: u64,
})
export type AuctionRound = Of<typeof AuctionRound>

/** Canonical CBOR codec matching `solver_auction::Wish`. */
export const SolverAuctionWish = choice({
  begin: {},
  openRound: {
    seller: id,
    supply: u64,
    forfeit: amount,
    roundId: id,
    payAsset: id,
    sellAsset: id,
    commitEndMs: u64,
    revealEndMs: u64,
    reservePrice: u64,
  },
  commitBid: {
    bidder: id,
    deposit: amount,
    roundId: id,
    commitHash: id,
  },
  revealBid: {
    salt: id,
    bidder: id,
    roundId: id,
    quantity: u64,
    maxPriceNum: u64,
  },
  clearRound: {
    roundId: id,
  },
})
export type SolverAuctionWish = Of<typeof SolverAuctionWish>

/**
 * Computes the canonical 32-byte SHA-256 bid commitment matching `auction::bid_commitment`:
 * `SHA-256("chronolog-ledger/bid-commit/v1" || roundId || bidder || be_u64(maxPriceNum) || be_u64(quantity) || salt)`
 */
export function computeBidCommitment(
  roundId: Uint8Array,
  bidder: Uint8Array,
  maxPriceNum: bigint,
  quantity: bigint,
  salt: Uint8Array,
): Uint8Array {
  return prefixedHash(
    BID_COMMIT_TAG,
    fixedBytes(roundId, 32),
    fixedBytes(bidder, 32),
    u64Bytes(maxPriceNum),
    u64Bytes(quantity),
    fixedBytes(salt, 32),
  )
}

const askedAuction = (
  at: Thing | { readonly thing: null; readonly program: Uint8Array },
  wish: SolverAuctionWish,
  more: Partial<Asking> = {},
): Asking => ({ ...at, input: SolverAuctionWish.encode(wish), ...more })

/** Deploy/initialize a new `solver_auction` thing. */
export const newSolverAuction = (program: Uint8Array, by: Uint8Array): IntentPlan => ({
  asks: [askedAuction({ thing: null, program }, { kind: 'begin' }, { reads: [AUCTION_INIT_KEY] })],
  signers: [by],
})

export interface OpenRoundParams {
  readonly roundId: Uint8Array
  readonly seller: Party
  readonly sellAsset: Uint8Array
  readonly payAsset: Uint8Array
  readonly supply: bigint
  readonly commitEndMs: bigint
  readonly revealEndMs: bigint
  /** The least price, over `AUCTION_PRICE_SCALE`, at which any of it is sold. */
  readonly reservePrice: bigint
  /** What a bid costs that is never opened, in `payAsset`. It should be more than it is worth to look at the others' bids first. 0: nothing. */
  readonly forfeit: bigint
}

/** Seller deposits `supply` of `sellAsset` and opens a commit-reveal batch auction round. */
export function openAuctionRound(at: Thing, params: OpenRoundParams): IntentPlan {
  const seller = accountOf(params.seller)
  return {
    asks: [askedAuction(at, {
      kind: 'openRound',
      seller,
      supply: params.supply,
      forfeit: params.forfeit,
      roundId: params.roundId,
      payAsset: params.payAsset,
      sellAsset: params.sellAsset,
      commitEndMs: params.commitEndMs,
      revealEndMs: params.revealEndMs,
      reservePrice: params.reservePrice,
    }, { reads: [auctionRoundKey(params.roundId)] })],
    takes: [{
      from: { owner: seller, resourceId: params.sellAsset },
      amount: params.supply,
      to: at.thing,
      by: params.seller,
    }],
  }
}

export interface CommitBidParams {
  readonly roundId: Uint8Array
  readonly bidder: Party
  /** The round as it stands. */
  readonly round: AuctionRound
  /** What stays sealed until it is revealed. Who bids keeps it, the salt above all: without it the bid can't be revealed. */
  readonly bid: { readonly maxPriceNum: bigint; readonly quantity: bigint; readonly salt: Uint8Array }
  /** Everybody sees it, so one that is more than the bid costs (`bidCost`) says less of it. */
  readonly deposit: bigint
}

/**
 * The bidder pays in a deposit and says only the hash of their bid, before `commitEndMs`. In a full round, a deposit larger than the smallest takes its place, and
 * whoever had it is paid back at once. A bid that could never be revealed is not made: its deposit would lie there until the round ends.
 */
export function commitAuctionBid(at: Thing, params: CommitBidParams): IntentPlan {
  const bidder = accountOf(params.bidder)
  const { round, bid: { maxPriceNum, quantity, salt } } = params, cost = bidCost(quantity, maxPriceNum)
  if (quantity <= 0n || maxPriceNum <= 0n || maxPriceNum < round.reservePrice) throw new RangeError(`auction: nobody sells below ${round.reservePrice}`)
  if (params.deposit < round.forfeit) throw new RangeError(`auction: no deposit is less than ${round.forfeit}`)
  if (params.deposit < cost) throw new RangeError(`auction: this bid costs up to ${cost}, and the deposit is ${params.deposit}`)
  const gives = round.bids.length < AUCTION_MAX_BIDDERS ? null : round.bids.reduce((least, bid) => bid.deposit < least.deposit ? bid : least)
  return {
    asks: [askedAuction(at, {
      kind: 'commitBid',
      bidder,
      deposit: params.deposit,
      roundId: params.roundId,
      commitHash: computeBidCommitment(params.roundId, bidder, maxPriceNum, quantity, salt),
    }, {
      reads: [auctionRoundKey(params.roundId)],
      ...(gives ? { rows: [{ owner: at.thing, resourceId: round.payAsset }], pays: [{ of: round.payAsset, to: gives.bidder }] } : {}),
    })],
    takes: [{
      from: { owner: bidder, resourceId: round.payAsset },
      amount: params.deposit,
      to: at.thing,
      by: params.bidder,
    }],
  }
}

export interface RevealBidParams {
  readonly roundId: Uint8Array
  readonly bidder: Uint8Array
  readonly maxPriceNum: bigint
  readonly quantity: bigint
  readonly salt: Uint8Array
}

/**
 * Bidder reveals `(maxPriceNum, quantity, salt)` during `[commitEndMs, revealEndMs)`, and only when all that was written before `commitEndMs` is final on the log: otherwise somebody who
 * sees it could still date a bid back to before then.
 */
export function revealAuctionBid(at: Thing, params: RevealBidParams): IntentPlan {
  return {
    asks: [askedAuction(at, {
      kind: 'revealBid',
      salt: params.salt,
      bidder: params.bidder,
      roundId: params.roundId,
      quantity: params.quantity,
      maxPriceNum: params.maxPriceNum,
    }, {
      reads: [auctionRoundKey(params.roundId)],
      signers: [params.bidder],
      units: 12_000,
    })],
  }
}

/** Permissionless uniform-price batch clearing at `atMs >= revealEndMs`. */
export function clearAuctionRound(
  at: Thing,
  roundId: Uint8Array,
  round: AuctionRound,
  caller: Uint8Array,
): IntentPlan {
  const reads = [auctionRoundKey(roundId)]
  const rows = round.bids.length > 0
    ? [{ owner: at.thing, resourceId: round.sellAsset }, { owner: at.thing, resourceId: round.payAsset }]
    : [{ owner: at.thing, resourceId: round.sellAsset }]
  const pays = [
    { of: round.sellAsset, to: round.seller },
    ...(round.bids.length > 0 ? [{ of: round.payAsset, to: round.seller }] : []),
    ...round.bids.flatMap(b => [{ of: round.sellAsset, to: b.bidder }, { of: round.payAsset, to: b.bidder }]),
  ]
  return {
    asks: [askedAuction(at, { kind: 'clearRound', roundId }, {
      reads,
      rows,
      pays,
      signers: [caller],
      units: 16_000,
    })],
  }
}
