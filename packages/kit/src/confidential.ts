import {
  checkedUint, codec, compareBytes, concatBytes, equalBytes, fixedBytes, prefixedHash, utf8,
  type Of,
} from '@chronolog-ledger/core'
import { accountOf } from './accounts.js'
import type { Asking, IntentPlan, Party, Thing } from './intent.js'

/**
 * Post-quantum confidential rows, anti-MEV commit-reveal uniform batch auctions
 * (`crates/contracts/solver_auction`), and declarative intent solver competition (Spec 26).
 *
 * Strictly post-quantum (SHA-256 / BLAKE3 domain-separated commitments and hash-based STARK
 * proof envelopes; zero elliptic curves, zero trusted setup, zero floating-point arithmetic).
 */

const { amount, choice, flag, id, list, oneOf, raw, record, sized, u32, u64 } = codec

const U128_MAX = (1n << 128n) - 1n

/** Domain-separation prefix for 64-byte confidential row amount commitments (Spec 26 §2.2). */
export const HIDDEN_ROW_TAG = 'chronolog-ledger/hidden-row/v1'
/** Domain-separation prefix binding a hash-based STARK proof envelope to its public transfer fields (Spec 26 §2.4). */
export const CONFIDENTIAL_PROOF_TAG = 'chronolog-ledger/confidential-proof/v1'
/** Domain-separation prefix for commit-reveal auction bid commitments (Spec 26 §3.2). */
export const BID_COMMIT_TAG = 'chronolog-ledger/bid-commit/v1'
/** Domain-separation prefix for declarative intent solver competition hashes (Spec 26 §4.1). */
export const SOLVER_INTENT_TAG = 'chronolog-ledger/solver-intent/v1'

/** Fixed-point price denominator matching `auction::PRICE_SCALE` (`1_000_000`). Zero floats. */
export const AUCTION_PRICE_SCALE = 1_000_000n
/** Maximum bidders per batch auction round matching `solver_auction::MAX_BIDDERS`. */
export const AUCTION_MAX_BIDDERS = 6

// ---------------------------------------------------------------------------
// 1. Post-Quantum Confidential Rows (Hidden Amounts) — Spec 26 §2
// ---------------------------------------------------------------------------

/** Fixed-layout 64-byte confidential row record: `commitment (32 B) || asset (32 B)`. */
export const HiddenRowCommitment = record({
  asset: id,
  commitment: id,
  hashAlg: oneOf('sha256', 'blake3'),
  recordBytes: sized(64),
})
export type HiddenRowCommitment = Of<typeof HiddenRowCommitment>

/** Secret opening for a `HiddenRowCommitment`. */
export const HiddenAmountOpening = record({
  asset: id,
  amount,
  blinding: id,
})
export type HiddenAmountOpening = Of<typeof HiddenAmountOpening>

/** Hash-based STARK range and conservation proof envelope (zero elliptic curves, zero trusted setup). */
export const ConfidentialProofEnvelope = record({
  proofSystem: oneOf('hash-stark-blake3-v1', 'hash-stark-sha256-v1'),
  publicInputsHash: id,
  proofBytes: raw,
})
export type ConfidentialProofEnvelope = Of<typeof ConfidentialProofEnvelope>

/** Public fields of a confidential transfer that the STARK proof binds to. */
const ConfidentialTransferPublic = record({
  asset: id,
  inputs: list(HiddenRowCommitment),
  outputs: list(HiddenRowCommitment),
  publicDelta: amount,
  deltaDirection: oneOf('none', 'shield', 'unshield'),
  nullifiers: list(id),
})

/** Full confidential transfer envelope carrying commitments, nullifiers, and hash-based STARK proof. */
export const ConfidentialTransferEnvelope = record({
  asset: id,
  inputs: list(HiddenRowCommitment),
  outputs: list(HiddenRowCommitment),
  publicDelta: amount,
  deltaDirection: oneOf('none', 'shield', 'unshield'),
  nullifiers: list(id),
  proof: ConfidentialProofEnvelope,
})
export type ConfidentialTransferEnvelope = Of<typeof ConfidentialTransferEnvelope>

/** Encodes a 128-bit unsigned integer as 16 bytes little-endian (matching `PROOFS_BY_DESIGN.md` §3). */
export function encodeU128LE(n: bigint): Uint8Array {
  if (typeof n !== 'bigint' || n < 0n || n > U128_MAX) throw new RangeError('confidential: amount must be in [0, 2^128 - 1]')
  const out = new Uint8Array(16)
  let x = n
  for (let i = 0; i < 16; i++) {
    out[i] = Number(x & 0xffn)
    x >>= 8n
  }
  return out
}

/** Encodes a 64-bit unsigned integer as 8 bytes big-endian (matching Rust `u64::to_be_bytes`). */
function encodeU64BE(n: bigint): Uint8Array {
  checkedUint(n)
  const out = new Uint8Array(8)
  new DataView(out.buffer).setBigUint64(0, n, false)
  return out
}

/**
 * Commits to a hidden 128-bit amount under a post-quantum domain-separated hash
 * (`HIDDEN_ROW_TAG || asset || amount_le_u128 || blinding_32`) and packs the fixed 64-byte leaf record.
 */
export function commitHiddenAmount(asset: Uint8Array, amountVal: bigint, blinding: Uint8Array): HiddenRowCommitment {
  const assetBytes = fixedBytes(asset, 32)
  const blindBytes = fixedBytes(blinding, 32)
  const commitment = prefixedHash(HIDDEN_ROW_TAG, assetBytes, encodeU128LE(amountVal), blindBytes)
  const recordBytes = concatBytes(commitment, assetBytes)
  return { asset: assetBytes, commitment, hashAlg: 'sha256', recordBytes }
}

/** Verifies that `(amountVal, blinding)` validly opens `row` and that `row.recordBytes` matches `commitment || asset`. */
export function verifyHiddenAmountOpening(row: HiddenRowCommitment, amountVal: bigint, blinding: Uint8Array): boolean {
  if (row.asset.length !== 32 || row.commitment.length !== 32 || row.recordBytes.length !== 64 || blinding.length !== 32) {
    return false
  }
  if (amountVal < 0n || amountVal > U128_MAX) return false
  if (!equalBytes(row.recordBytes.subarray(0, 32), row.commitment)) return false
  if (!equalBytes(row.recordBytes.subarray(32, 64), row.asset)) return false
  const expected = prefixedHash(HIDDEN_ROW_TAG, row.asset, encodeU128LE(amountVal), blinding)
  return equalBytes(expected, row.commitment)
}

/** Canonical digest binding a confidential transfer's public commitments, delta, and nullifiers to its STARK proof. */
export function confidentialPublicInputsHash(
  transfer: Omit<ConfidentialTransferEnvelope, 'proof'>,
): Uint8Array {
  return prefixedHash(CONFIDENTIAL_PROOF_TAG, ConfidentialTransferPublic.encode({
    asset: transfer.asset,
    inputs: transfer.inputs,
    outputs: transfer.outputs,
    publicDelta: transfer.publicDelta,
    deltaDirection: transfer.deltaDirection,
    nullifiers: transfer.nullifiers,
  }))
}

export interface ConfidentialEnvelopeOpenings {
  readonly inputs: readonly { readonly amount: bigint; readonly blinding: Uint8Array }[]
  readonly outputs: readonly { readonly amount: bigint; readonly blinding: Uint8Array }[]
}

export type EnvelopeCheck = { readonly ok: true } | { readonly ok: false; readonly reason: string }

/**
 * Validates structural integrity, nullifier uniqueness, STARK public-input binding, and
 * (when selective-disclosure `openings` are supplied) exact 128-bit range and balance conservation
 * for a `ConfidentialTransferEnvelope` (Spec 26 §2.4).
 */
export function verifyConservationBalanceEnvelope(
  envelope: ConfidentialTransferEnvelope,
  openings?: ConfidentialEnvelopeOpenings,
): EnvelopeCheck {
  if (envelope.inputs.length === 0 && envelope.outputs.length === 0) {
    return { ok: false, reason: 'empty transfer' }
  }
  if (envelope.nullifiers.length !== envelope.inputs.length) {
    return { ok: false, reason: 'nullifier count mismatch' }
  }
  for (let i = 0; i < envelope.nullifiers.length; i++) {
    const ni = envelope.nullifiers[i]!
    if (ni.length !== 32) return { ok: false, reason: 'malformed nullifier' }
    for (let j = i + 1; j < envelope.nullifiers.length; j++) {
      if (equalBytes(ni, envelope.nullifiers[j]!)) return { ok: false, reason: 'duplicate nullifier' }
    }
  }
  for (const row of [...envelope.inputs, ...envelope.outputs]) {
    if (!equalBytes(row.asset, envelope.asset)) return { ok: false, reason: 'asset mismatch' }
    if (row.recordBytes.length !== 64 || !equalBytes(row.recordBytes.subarray(0, 32), row.commitment) || !equalBytes(row.recordBytes.subarray(32, 64), row.asset)) {
      return { ok: false, reason: 'malformed 64-byte record layout' }
    }
  }
  if (envelope.deltaDirection === 'none') {
    if (envelope.publicDelta !== 0n) return { ok: false, reason: 'non-zero publicDelta for none direction' }
  } else {
    if (envelope.publicDelta <= 0n || envelope.publicDelta > U128_MAX) {
      return { ok: false, reason: 'publicDelta out of (0, 2^128 - 1] range' }
    }
  }
  if (envelope.proof.proofBytes.length === 0) {
    return { ok: false, reason: 'empty STARK proof bytes' }
  }
  const expectedPubHash = confidentialPublicInputsHash(envelope)
  if (!equalBytes(envelope.proof.publicInputsHash, expectedPubHash)) {
    return { ok: false, reason: 'publicInputsHash mismatch' }
  }

  if (openings) {
    if (openings.inputs.length !== envelope.inputs.length || openings.outputs.length !== envelope.outputs.length) {
      return { ok: false, reason: 'opening count mismatch' }
    }
    let sumIn = 0n
    for (let i = 0; i < envelope.inputs.length; i++) {
      const opening = openings.inputs[i]!
      if (!verifyHiddenAmountOpening(envelope.inputs[i]!, opening.amount, opening.blinding)) {
        return { ok: false, reason: `invalid input opening at index ${i}` }
      }
      sumIn += opening.amount
    }
    let sumOut = 0n
    for (let i = 0; i < envelope.outputs.length; i++) {
      const opening = openings.outputs[i]!
      if (!verifyHiddenAmountOpening(envelope.outputs[i]!, opening.amount, opening.blinding)) {
        return { ok: false, reason: `invalid output opening at index ${i}` }
      }
      sumOut += opening.amount
    }
    const balanced =
      envelope.deltaDirection === 'none' ? sumIn === sumOut
        : envelope.deltaDirection === 'shield' ? sumIn + envelope.publicDelta === sumOut
          : sumIn === sumOut + envelope.publicDelta
    if (!balanced) return { ok: false, reason: 'balance conservation violated' }
  }

  return { ok: true }
}

// ---------------------------------------------------------------------------
// 2. Anti-MEV Commit-Reveal Uniform Batch Auction SDK (`solver_auction.wasm`)
// ---------------------------------------------------------------------------

/** Contract initialization marker state key (`b"init"`). */
export const AUCTION_INIT_KEY = utf8('init')
/** Per-round state key (`b"round/" || roundId`, 38 bytes). */
export const auctionRoundKey = (roundId: Uint8Array): Uint8Array =>
  concatBytes(utf8('round/'), fixedBytes(roundId, 32))
/** Per-bidder slot state key (`b"bid/" || roundId[..16] || bidder[..16]`, 36 bytes). */
export const auctionBidKey = (roundId: Uint8Array, bidder: Uint8Array): Uint8Array =>
  concatBytes(utf8('bid/'), fixedBytes(roundId, 32).subarray(0, 16), fixedBytes(bidder, 32).subarray(0, 16))

/** Canonical CBOR codec matching `solver_auction::Round`. */
export const AuctionRound = record({
  seller: id,
  supply: u64,
  bidders: list(id),
  cleared: flag,
  bidCount: u32,
  payAsset: id,
  sellAsset: id,
  commitEndMs: u64,
  revealEndMs: u64,
  clearingPrice: u64,
})
export type AuctionRound = Of<typeof AuctionRound>

/** Canonical CBOR codec matching `solver_auction::BidSlot`. */
export const BidSlot = record({
  deposit: amount,
  settled: flag,
  quantity: u64,
  revealed: flag,
  commitHash: id,
  maxPriceNum: u64,
})
export type BidSlot = Of<typeof BidSlot>

/** Canonical CBOR codec matching `solver_auction::Wish`. */
export const SolverAuctionWish = choice({
  begin: {},
  openRound: {
    seller: id,
    supply: u64,
    roundId: id,
    payAsset: id,
    sellAsset: id,
    commitEndMs: u64,
    revealEndMs: u64,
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
  reclaimUnrevealed: {
    bidder: id,
    roundId: id,
  },
})
export type SolverAuctionWish = Of<typeof SolverAuctionWish>

/** Exact ceiling payment `ceil(quantity * maxPriceNum / AUCTION_PRICE_SCALE)`, matching `auction::ceil_cost`. */
export function ceilBidCost(quantity: bigint, maxPriceNum: bigint): bigint {
  checkedUint(quantity)
  checkedUint(maxPriceNum)
  return (quantity * maxPriceNum + (AUCTION_PRICE_SCALE - 1n)) / AUCTION_PRICE_SCALE
}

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
    encodeU64BE(maxPriceNum),
    encodeU64BE(quantity),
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
}

/** Seller deposits `supply` of `sellAsset` and opens a commit-reveal batch auction round. */
export function openAuctionRound(at: Thing, params: OpenRoundParams): IntentPlan {
  const seller = accountOf(params.seller)
  return {
    asks: [askedAuction(at, {
      kind: 'openRound',
      seller,
      supply: params.supply,
      roundId: params.roundId,
      payAsset: params.payAsset,
      sellAsset: params.sellAsset,
      commitEndMs: params.commitEndMs,
      revealEndMs: params.revealEndMs,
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
  readonly payAsset: Uint8Array
  readonly commitHash: Uint8Array
  readonly deposit: bigint
}

/** Bidder deposits `deposit` of `payAsset` and commits to a sealed bid hash before `commitEndMs`. */
export function commitAuctionBid(at: Thing, params: CommitBidParams): IntentPlan {
  const bidder = accountOf(params.bidder)
  return {
    asks: [askedAuction(at, {
      kind: 'commitBid',
      bidder,
      deposit: params.deposit,
      roundId: params.roundId,
      commitHash: params.commitHash,
    }, { reads: [auctionRoundKey(params.roundId), auctionBidKey(params.roundId, bidder)] })],
    takes: [{
      from: { owner: bidder, resourceId: params.payAsset },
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

/** Bidder reveals `(maxPriceNum, quantity, salt)` during `[commitEndMs, revealEndMs)`. */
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
      reads: [auctionRoundKey(params.roundId), auctionBidKey(params.roundId, params.bidder)],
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
  const reads = [auctionRoundKey(roundId), ...round.bidders.map(b => auctionBidKey(roundId, b))]
  const rows = round.bidders.length > 0
    ? [{ owner: at.thing, resourceId: round.sellAsset }, { owner: at.thing, resourceId: round.payAsset }]
    : [{ owner: at.thing, resourceId: round.sellAsset }]
  const pays = [
    { of: round.sellAsset, to: round.seller },
    ...(round.bidders.length > 0 ? [{ of: round.payAsset, to: round.seller }] : []),
    ...round.bidders.flatMap(b => [{ of: round.sellAsset, to: b }, { of: round.payAsset, to: b }]),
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

/** Unconditional exit for a single unrevealed bidder after `revealEndMs` if not yet settled. */
export function reclaimUnrevealedBid(
  at: Thing,
  roundId: Uint8Array,
  round: AuctionRound,
  bidder: Uint8Array,
  caller: Uint8Array = bidder,
): IntentPlan {
  return {
    asks: [askedAuction(at, { kind: 'reclaimUnrevealed', bidder, roundId }, {
      reads: [auctionRoundKey(roundId), auctionBidKey(roundId, bidder)],
      rows: [{ owner: at.thing, resourceId: round.payAsset }],
      pays: [{ of: round.payAsset, to: bidder }],
      signers: [caller],
      units: 8_000,
    })],
  }
}

// ---------------------------------------------------------------------------
// 3. Declarative Intent Solver Competition — Spec 26 §4
// ---------------------------------------------------------------------------

/** User/agent declarative swap intent (`want >= minOut of outputAsset for <= maxIn of inputAsset`). */
export const SolverIntent = record({
  user: id,
  nonce: id,
  maxIn: amount,
  minOut: amount,
  inputAsset: id,
  deadlineMs: u64,
  outputAsset: id,
})
export type SolverIntent = Of<typeof SolverIntent>

/** Concrete price-improving offer submitted by a competing solver for a `SolverIntent`. */
export const SolverOffer = record({
  inAmount: amount,
  solverId: id,
  outAmount: amount,
  routeHint: raw,
  intentHash: id,
})
export type SolverOffer = Of<typeof SolverOffer>

/** Canonical 32-byte digest of a `SolverIntent` under `SOLVER_INTENT_TAG`. */
export const solverIntentHash = (intent: SolverIntent): Uint8Array =>
  prefixedHash(SOLVER_INTENT_TAG, SolverIntent.encode(intent))

/**
 * Deterministically selects the best qualifying solver offer for `intent`:
 * - Matches `intentHash`, satisfies `inAmount <= maxIn` and `outAmount >= minOut`.
 * - Maximizes `outAmount`, tie-breaking by lowest `inAmount`, then smallest `solverId`.
 * - Strictly order-independent across all permutations of `offers`.
 */
export function selectBestSolverOffer(
  intent: SolverIntent,
  offers: readonly SolverOffer[],
): SolverOffer | null {
  const expectedHash = solverIntentHash(intent)
  let best: SolverOffer | null = null
  for (const offer of offers) {
    if (!equalBytes(offer.intentHash, expectedHash)) continue
    if (offer.inAmount > intent.maxIn || offer.outAmount < intent.minOut) continue
    if (
      best === null
      || offer.outAmount > best.outAmount
      || (offer.outAmount === best.outAmount && offer.inAmount < best.inAmount)
      || (offer.outAmount === best.outAmount && offer.inAmount === best.inAmount && compareBytes(offer.solverId, best.solverId) < 0)
    ) {
      best = offer
    }
  }
  return best
}

/**
 * Low-level order-independent solver selector matching `auction::select_best_solver`:
 * highest `outAmount >= minOut`, tie-breaking by smallest `solverId`.
 */
export function selectBestSolver(
  minOut: bigint,
  offers: readonly (readonly [solverId: Uint8Array, outAmount: bigint])[],
): { readonly solverId: Uint8Array; readonly outAmount: bigint } | null {
  let best: { readonly solverId: Uint8Array; readonly outAmount: bigint } | null = null
  for (const [solverId, outAmount] of offers) {
    if (outAmount < minOut) continue
    if (
      best === null
      || outAmount > best.outAmount
      || (outAmount === best.outAmount && compareBytes(solverId, best.solverId) < 0)
    ) {
      best = { solverId, outAmount }
    }
  }
  return best
}
