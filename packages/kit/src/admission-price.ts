/**
 * Bigint twin of `crates/contracts/admission_rules` for client pricing, epoch snapshots,
 * seasoning buckets, slashing/deposit splits, and place state transitions (Design T §§2, 3.3, 4.1–4.2, 6.4).
 *
 * Every function uses exact `bigint` arithmetic matching the normative §2.6 specification and
 * `crates/contracts/admission_rules/src/lib.rs` to the last unit.
 */

/** Scale factor for Q16 fixed-point values (`2^16`). */
export const Q = 65_536n
/** Maximum allowed base price (`2^64 - 1`). */
export const MAX_BASE = (1n << 64n) - 1n
/** Maximum allowed exponent `40 * Q` in Q16 fixed point. */
export const MAX_EXPONENT_Q = 40n * Q
/** Largest Q16 excess accepted by `price`. */
export const MAX_ACCEPTED_EXCESS = 496_053n
/** First Q16 excess refused by `price`. */
export const FIRST_REFUSED_EXCESS = 496_054n
/** Maximum tree depth (`1..=32`). */
export const MAX_DEPTH = 32
/** Number of layer slots including unused index `0` (`0..=32`). */
export const LAYERS = 33
/** Maximum number of founder branches. */
export const MAX_BRANCHES = 64
/** Floor for per-layer subtree mean `M_j`. */
export const MIN_MEAN = 8n
/** Bond multiple of the admission fee (`bond = 2 * fee`). */
export const BOND_MULTIPLE = 2n
/** Epochs required before a non-founder place is seasoned. */
export const SEASONING_EPOCHS = 2n
/** Number of ring-buffer buckets for unseasoned places (`epoch % 4`). */
export const FRESH_BUCKETS = 4
/** Epochs required before a non-founder place enters `counted`. */
export const COUNTED_EPOCHS = 1n
/** Epochs required before a bond matures and a place enters `tenured`. */
export const TENURED_EPOCHS = 13n
/** Epochs a `careless` voucher is barred from vouching. */
export const BAR_CARELESS_EPOCHS = 6n
/** Epochs a `complicit` voucher (or earlier account of a `double`) is out of `counted` and `tenured`. */
export const PENALTY_COMPLICIT_EPOCHS = 13n
/** Epochs after a cleared challenge during which a new challenge requires the higher deposit (`8 b`). */
export const COOLING_EPOCHS = 6n
/** Epochs within which a named founder must claim their place via `found` (§6.4). */
export const FOUNDER_CLAIM_EPOCHS = 2n
/** Minimum epochs after `return` before a returned place counts or may vouch again (§3.3.1 rule 4). */
export const RETURN_COOLDOWN_EPOCHS = 1n
/** Standard challenge deposit multiple (`2 b`). */
export const DEPOSIT_MULTIPLE = 2n
/** Cooling-off challenge deposit multiple (`8 b`). */
export const COOLING_DEPOSIT_MULTIPLE = 8n
/** Challenger appeal deposit multiple (`4 b`). */
export const APPEAL_DEPOSIT_MULTIPLE = 4n
/** Maximum `u32` value (`2^32 - 1`). */
export const MAX_U32 = 4_294_967_295n
/** Sentinel `barredUntil` meaning permanently barred from vouching (`complicit`, §3.3). */
export const BARRED_FOREVER = MAX_U32
/** Maximum `u64` value (`2^64 - 1`). */
export const MAX_U64 = (1n << 64n) - 1n
/** Maximum `u128` value (`2^128 - 1`). */
export const MAX_U128 = (1n << 128n) - 1n

/** Piecewise-linear base-2 logarithm in Q16 fixed point (`Q = 65536`), exact at powers of two (§2.6). */
export function lg(n: bigint): bigint {
  if (n <= 1n) return 0n
  const k = BigInt(n.toString(2).length - 1)
  return k * Q + (((n - (1n << k)) * Q) >> k)
}

/**
 * Admission fee `base * 2^(E*(E+3)/2)` in integer arithmetic (§2.6).
 * Returns `null` if `base < 1`, `base > MAX_BASE`, `e < 0`, or the exponent exceeds `40 * Q`.
 */
export function price(base: bigint, e: bigint): bigint | null {
  if (base < 1n || base > MAX_BASE || e < 0n) return null
  const t = ((e * e) / Q + 3n * e) / 2n
  if (t > MAX_EXPONENT_Q) return null
  const i = t / Q
  const f = t % Q
  return ((base * (Q + f)) << i) / Q
}

/** Bond required for an admission fee (`2 * fee`), or `null` on overflow or negative input. */
export function bondOf(fee: bigint): bigint | null {
  if (fee < 0n || fee * BOND_MULTIPLE > MAX_U128) return null
  return fee * BOND_MULTIPLE
}

/** Total amount the voucher brings (`3 * fee = fee + bond`), or `null` on overflow or negative input. */
export function totalCost(fee: bigint): bigint | null {
  if (fee < 0n || fee * 3n > MAX_U128) return null
  return fee * 3n
}

/**
 * Refundable bond `pays - fee` when an admission brings `pays` for computed `fee` (§3.2).
 * Returns `null` if `3 * fee` overflows or `pays < 3 * fee`; any amount above `3 * fee`
 * is added to the refundable bond so nothing paid in is lost.
 */
export function admissionBond(fee: bigint, pays: bigint): bigint | null {
  const minPays = totalCost(fee)
  if (minPays === null || pays < minPays || pays > MAX_U128) return null
  return pays - fee
}

/** Whether a founder offer expiring at `untilEpoch` may still be claimed at `currentEpoch` (§6.4). */
export function founderOfferOpen(untilEpoch: bigint, currentEpoch: bigint): boolean {
  return currentEpoch < untilEpoch
}

export interface Snapshot {
  /** Global frontier `x` in Q16 fixed point. */
  readonly x: bigint
  /** Per-layer subtree means `means[d]` (`means[0] = 0n`; `means[d] >= 8n` for `d >= 1`). */
  readonly means: readonly bigint[]
}

/**
 * Compute the epoch snapshot `(x, means)` from `layers[d][r]`, where `layers[0]` is unused and
 * `layers[1]` holds the `R` founder branches (§2.6).
 */
export function snapshot(layers: readonly (readonly bigint[])[], foundersLive: bigint): Snapshot {
  const depthCount = Math.min(layers.length, LAYERS)
  const founderRow = layers[1]
  const branches = founderRow ? BigInt(founderRow.length) : 0n
  const means: bigint[] = new Array<bigint>(Math.max(depthCount, 1)).fill(MIN_MEAN)
  means[0] = 0n
  if (branches === 0n || depthCount <= 1) {
    return { x: Q, means }
  }

  let below = 0n
  for (let d = depthCount - 1; d >= 1; d--) {
    const row = layers[d]
    let rawD = 0n
    if (row) {
      for (let r = 0; r < row.length; r++) {
        rawD += row[r] ?? 0n
      }
    }
    below += rawD
    if (rawD > 0n) {
      const m = below / rawD
      means[d] = m > MAX_U64 ? MAX_U64 : m > MIN_MEAN ? m : MIN_MEAN
    } else {
      means[d] = MIN_MEAN
    }
  }

  let c = foundersLive
  let e = foundersLive
  let g = Q
  let x = Q
  for (let d = 2; d < depthCount && c > 0n && g > 0n; d++) {
    const fourE = 4n * e
    const twoC = 2n * c
    c = fourE > twoC ? fourE : twoC
    const cap = (c + branches - 1n) / branches
    const row = layers[d]
    let eNext = 0n
    if (row) {
      for (let r = 0; r < row.length; r++) {
        const v = row[r] ?? 0n
        eNext += v < cap ? v : cap
      }
    }
    e = eNext
    const phiRaw = (2n * e * Q) / c
    const phi = phiRaw < Q ? phiRaw : Q
    g = (g * phi) / Q
    if (g > 0n) x += g
  }
  return { x, means }
}

/** Compute layer capacities `c_d` (`d = 0..depthCount-1`, `c_0 = 0n`) for the same layer table (§2.2). */
export function layerCapacities(layers: readonly (readonly bigint[])[], foundersLive: bigint): readonly bigint[] {
  const depthCount = Math.min(layers.length, LAYERS)
  const caps: bigint[] = new Array<bigint>(Math.max(depthCount, 1)).fill(0n)
  const founderRow = layers[1]
  const branches = founderRow ? BigInt(founderRow.length) : 0n
  if (branches === 0n || depthCount <= 1) return caps

  let c = foundersLive
  let e = foundersLive
  caps[1] = c
  for (let d = 2; d < depthCount && c > 0n; d++) {
    const fourE = 4n * e
    const twoC = 2n * c
    c = fourE > twoC ? fourE : twoC
    caps[d] = c
    const cap = (c + branches - 1n) / branches
    const row = layers[d]
    let eNext = 0n
    if (row) {
      for (let r = 0; r < row.length; r++) {
        const v = row[r] ?? 0n
        eNext += v < cap ? v : cap
      }
    }
    e = eNext
  }
  return caps
}

export interface Ancestor {
  readonly depth: number
  readonly size: bigint
}

export interface ExcessParts {
  readonly deep: bigint
  readonly thin: bigint
  readonly fat: bigint
  readonly wide: bigint
  readonly value: bigint
}

/** Compute all four excess components (`deep`, `thin`, `fat`, `wide`) and their maximum `value` (§2.6). */
export function excessParts(
  depth: number,
  x: bigint,
  means: readonly bigint[],
  ancestors: readonly Ancestor[],
  openBonds: bigint,
): ExcessParts {
  const d = BigInt(depth)
  const deep = d <= 1n ? 0n : (d - 1n) * Q > x ? (d - 1n) * Q - x : 0n
  let thin = 0n
  let fat = 0n
  for (const anc of ancestors) {
    const j = anc.depth
    const s = anc.size < 1n ? 1n : anc.size
    const rawMean = j >= 0 && j < means.length ? (means[j] ?? MIN_MEAN) : MIN_MEAN
    const mean = rawMean === 0n ? MIN_MEAN : rawMean
    if (depth > j && depth - j >= 2) {
      const span = BigInt(depth - j - 2) * Q
      const ls = lg(s)
      if (span > ls && span - ls > thin) thin = span - ls
    }
    const ls1 = lg(s + 1n)
    const lm = lg(mean) + 2n * Q
    if (ls1 > lm && ls1 - lm > fat) fat = ls1 - lm
  }
  const lw = lg(openBonds + 1n)
  const wide = lw > 3n * Q ? lw - 3n * Q : 0n
  const m1 = deep > thin ? deep : thin
  const m2 = fat > wide ? fat : wide
  const value = m1 > m2 ? m1 : m2
  return { deep, thin, fat, wide, value }
}

/** Scalar Q16 excess `E = max(deep, thin, fat, wide)` (§2.6). */
export function excess(
  depth: number,
  x: bigint,
  means: readonly bigint[],
  ancestors: readonly Ancestor[],
  openBonds: bigint,
): bigint {
  return excessParts(depth, x, means, ancestors, openBonds).value
}

/** Effective epoch number at `atMs`, clamped below by `stored` and above by `MAX_U32` (§1.1). */
export function epochOf(begunMs: bigint, epochMs: bigint, atMs: bigint, stored: bigint): bigint {
  if (epochMs <= 0n || atMs < begunMs) return stored
  const raw = (atMs - begunMs) / epochMs
  if (raw >= MAX_U32) return MAX_U32
  return raw > stored ? raw : stored
}

function satAddU32(a: bigint, b: bigint): bigint {
  const s = a + b
  return s > MAX_U32 ? MAX_U32 : s
}

export interface Buckets {
  readonly epoch: bigint
  readonly seasoned: bigint
  readonly b0: bigint
  readonly b1: bigint
  readonly b2: bigint
  readonly b3: bigint
}

export interface Matured {
  readonly b0: boolean
  readonly b1: boolean
  readonly b2: boolean
  readonly b3: boolean
}

/** Record `count` newly admitted (unseasoned) places in the current epoch's bucket (`epoch % 4`). */
export function addFresh(b: Buckets, count: bigint): Buckets {
  const m = b.epoch % 4n
  if (m === 0n) return { ...b, b0: satAddU32(b.b0, count) }
  if (m === 1n) return { ...b, b1: satAddU32(b.b1, count) }
  if (m === 2n) return { ...b, b2: satAddU32(b.b2, count) }
  return { ...b, b3: satAddU32(b.b3, count) }
}

/** Which `fresh/<slot>` buckets come of age when advancing from `fromEpoch` to `toEpoch`. */
export function maturedBuckets(fromEpoch: bigint, toEpoch: bigint): Matured {
  if (toEpoch <= fromEpoch) return { b0: false, b1: false, b2: false, b3: false }
  const delta = toEpoch - fromEpoch
  if (delta >= 4n) return { b0: true, b1: true, b2: true, b3: true }
  const m = fromEpoch % 4n
  if (delta === 1n) {
    return { b0: m === 1n, b1: m === 2n, b2: m === 3n, b3: m === 0n }
  }
  if (delta === 2n) {
    return {
      b0: m === 0n || m === 1n,
      b1: m === 1n || m === 2n,
      b2: m === 2n || m === 3n,
      b3: m === 3n || m === 0n,
    }
  }
  return { b0: m !== 2n, b1: m !== 3n, b2: m !== 0n, b3: m !== 1n }
}

/** Advance a bucket cell by one epoch, maturing slot `((epoch % 4) + 3) % 4` into `seasoned`. */
export function turnOne(b: Buckets): Buckets {
  if (b.epoch >= MAX_U32) return b
  const m = b.epoch % 4n
  const epoch = b.epoch + 1n
  if (m === 1n) return { ...b, epoch, seasoned: satAddU32(b.seasoned, b.b0), b0: 0n }
  if (m === 2n) return { ...b, epoch, seasoned: satAddU32(b.seasoned, b.b1), b1: 0n }
  if (m === 3n) return { ...b, epoch, seasoned: satAddU32(b.seasoned, b.b2), b2: 0n }
  return { ...b, epoch, seasoned: satAddU32(b.seasoned, b.b3), b3: 0n }
}

/** Advance a bucket cell from `b.epoch` to `max(b.epoch, toEpoch)` in O(1) work (§6.4). */
export function turn(b: Buckets, toEpoch: bigint): Buckets {
  if (toEpoch <= b.epoch) return b
  const delta = toEpoch - b.epoch
  if (delta >= 4n) {
    const s1 = satAddU32(b.seasoned, b.b0)
    const s2 = satAddU32(s1, b.b1)
    const s3 = satAddU32(s2, b.b2)
    const s4 = satAddU32(s3, b.b3)
    return { epoch: toEpoch, seasoned: s4, b0: 0n, b1: 0n, b2: 0n, b3: 0n }
  }
  if (delta === 1n) return turnOne(b)
  if (delta === 2n) return turnOne(turnOne(b))
  return turnOne(turnOne(turnOne(b)))
}

export type BondState = 'held' | 'back' | 'slashed'

/**
 * Whether a bond counts in its poster's `open` count (§3.3.1 rule 1).
 * `open` follows `'held'` and nothing else (unaffected by place state or half-slash).
 */
export function bondCountsOpen(bondState: BondState): boolean {
  return bondState === 'held'
}

export interface SlashShares {
  readonly reporter: bigint
  readonly pool: bigint
}

/** Split a slashed bond between challenger (`reporter`) and pool (§3.3, §3.3.1 rule 8). Always sums to `bond`. */
export function slash(bond: bigint, reported: boolean): SlashShares {
  if (!reported) return { reporter: 0n, pool: bond }
  const reporter = bond / 2n
  return { reporter, pool: bond - reporter }
}

/**
 * Split a struck place's own bond (§3.3, §3.3.1 rules 6 & 8): the single reward is paid only
 * if that bond is still `'held'`; otherwise returns zero shares.
 */
export function slashHeld(bond: bigint, bondState: BondState, reported: boolean): SlashShares {
  if (bondState !== 'held') return { reporter: 0n, pool: 0n }
  return slash(bond, reported)
}

/**
 * Slash a bond posted for another place (e.g., bonds posted by a struck fake or complicit
 * voucher; §3.3, §3.3.1 rules 6–7): always goes whole to the pool (zero reporter reward) when
 * `'held'`, or zero if already settled/slashed.
 */
export function slashOtherBond(bond: bigint, bondState: BondState): SlashShares {
  if (bondState !== 'held') return { reporter: 0n, pool: 0n }
  return { reporter: 0n, pool: bond }
}

/**
 * Half-bond slash of a `complicit` voucher's own voucher (§3.3, §3.3.1 rules 1, 6 & 8).
 * `slashed` (rounded down) goes to the pool; `remaining` stays `'held'` (still counting in `open`).
 */
export function complicitParentSlash(bond: bigint): { readonly slashed: bigint; readonly remaining: bigint } {
  const slashed = bond / 2n
  return { slashed, remaining: bond - slashed }
}

export type DepositOutcome = 'upheld' | 'reasonable' | 'frivolous' | 'expired'

export interface DepositShares {
  readonly challenger: bigint
  readonly challenged: bigint
  readonly pool: bigint
}

/** Split a challenge deposit by case outcome (§4.1, §4.2). Always sums to `amount`. */
export function deposit(outcome: DepositOutcome, amount: bigint): DepositShares {
  if (outcome === 'frivolous') {
    const challenged = amount / 2n
    return { challenger: 0n, challenged, pool: amount - challenged }
  }
  return { challenger: amount, challenged: 0n, pool: 0n }
}

export type PlaceState = 'live' | 'dormant' | 'lapsed' | 'left' | 'struck'
export type VoucherVerdict = 'fair' | 'careless' | 'complicit' | 'none'
export type PlaceEvent = 'leave' | 'struck' | 'stays' | 'silent' | 'lapse' | 'answered'
export type FillingDelta = 'leave' | 'same' | 'enter'
export type BondAction = 'keep' | 'slash' | 'forfeit_to_pool'
export type SilenceAction = 'keep' | 'start_if_unset' | 'clear'

export interface PlaceTransition {
  readonly nextState: PlaceState
  readonly fillingDelta: FillingDelta
  readonly bondAction: BondAction
  readonly silenceAction: SilenceAction
}

/** Apply a `SilenceAction` to a place's `silentSince` at `epoch` (§3.3.1 rule 5). */
export function applySilence(
  silentSince: bigint | null,
  action: SilenceAction,
  epoch: bigint,
): bigint | null {
  if (action === 'keep') return silentSince
  if (action === 'clear') return null
  return silentSince !== null ? silentSince : epoch
}

/**
 * Whether a running silence (`silentSince`) has lasted at least 13 epochs so the bond goes to
 * the pool (and a dormant place lapses; §3.3.1 rule 5, §4.2).
 */
export function silenceLapsed(silentSince: bigint | null, currentEpoch: bigint): boolean {
  return silentSince !== null && currentEpoch >= silentSince && currentEpoch - silentSince >= TENURED_EPOCHS
}

/** Whether a place counts as filling (`live` or `dormant`; §1.1). */
export function fills(state: PlaceState): boolean {
  return state === 'live' || state === 'dormant'
}

/** Apply a lifecycle event to a place, returning `null` if refused (§3.3.1, §6.4). */
export function transitionPlace(
  state: PlaceState,
  hasCase: boolean,
  event: PlaceEvent,
): PlaceTransition | null {
  switch (event) {
    case 'leave':
      if (hasCase) return null
      if (state === 'live') {
        return { nextState: 'left', fillingDelta: 'leave', bondAction: 'keep', silenceAction: 'keep' }
      }
      if (state === 'lapsed') {
        return { nextState: 'lapsed', fillingDelta: 'same', bondAction: 'keep', silenceAction: 'keep' }
      }
      return null
    case 'struck':
      if (state === 'live' || state === 'dormant') {
        return { nextState: 'struck', fillingDelta: 'leave', bondAction: 'slash', silenceAction: 'clear' }
      }
      if (state === 'lapsed' || state === 'left') {
        return { nextState: 'struck', fillingDelta: 'same', bondAction: 'slash', silenceAction: 'clear' }
      }
      return null
    case 'stays':
      if (state === 'struck') return null
      return { nextState: state, fillingDelta: 'same', bondAction: 'keep', silenceAction: 'clear' }
    case 'silent':
      if (state === 'live' || state === 'dormant') {
        return { nextState: 'dormant', fillingDelta: 'same', bondAction: 'keep', silenceAction: 'start_if_unset' }
      }
      if (state === 'left') {
        return { nextState: 'left', fillingDelta: 'same', bondAction: 'keep', silenceAction: 'start_if_unset' }
      }
      return null
    case 'lapse':
      if (state === 'dormant') {
        return { nextState: 'lapsed', fillingDelta: 'leave', bondAction: 'forfeit_to_pool', silenceAction: 'clear' }
      }
      if (state === 'left') {
        return { nextState: 'lapsed', fillingDelta: 'same', bondAction: 'forfeit_to_pool', silenceAction: 'clear' }
      }
      return null
    case 'answered':
      if (state === 'live' || state === 'dormant') {
        return { nextState: 'live', fillingDelta: 'same', bondAction: 'keep', silenceAction: 'clear' }
      }
      if (state === 'lapsed' || state === 'left') {
        return { nextState: 'live', fillingDelta: 'enter', bondAction: 'keep', silenceAction: 'clear' }
      }
      return null
  }
}

/**
 * Whether a place may currently be challenged (§3.3.1 rule 3, §6.4).
 * Refused if a case is open, the place is `'struck'`, or `'left'` with no bond held.
 */
export function canChallenge(state: PlaceState, bondState: BondState, hasCase: boolean): boolean {
  if (hasCase) return false
  if (state === 'struck') return false
  if (state === 'left') return bondState === 'held'
  return true
}

/** Whether a place may be rekeyed via an `answered` verdict (§3.3.1 rule 4, §6.5). */
export function canRekey(state: PlaceState): boolean {
  return state !== 'struck'
}

/**
 * Resulting place state when a held bond ends (paid back or slashed by a bad poster) (§3.3.1 rule 4).
 * A `'left'` place becomes `'lapsed'` so it can return only via inspection (`answered`), not `return`.
 */
export function stateAfterBondEnd(state: PlaceState): PlaceState {
  return state === 'left' ? 'lapsed' : state
}

export interface ReturnResult {
  readonly nextState: PlaceState
  readonly fillingDelta: FillingDelta
  readonly epoch: bigint
  readonly bondEpoch: bigint
  readonly barredUntil: bigint
  readonly penalizedUntil: bigint
}

/**
 * Return a `'left'` place to `'live'` at `currentEpoch` (§3.3.1 rule 4, §6.4).
 * Refused (`null`) if not `'left'`, a case is open, `silentSince` is set, or `leftEpoch` is `null`.
 * Moves `epoch` and (if `'held'`) `bondEpoch` on by `away = currentEpoch - leftEpoch`, and raises
 * `barredUntil` and `penalizedUntil` to at least `currentEpoch + 1` without shortening penalties.
 */
export function returnPlace(
  state: PlaceState,
  hasCase: boolean,
  silentSince: bigint | null,
  leftEpoch: bigint | null,
  admittedEpoch: bigint,
  bondState: BondState,
  bondEpoch: bigint,
  barredUntil: bigint,
  penalizedUntil: bigint,
  currentEpoch: bigint,
): ReturnResult | null {
  if (state !== 'left' || hasCase || silentSince !== null || leftEpoch === null) return null
  const away = currentEpoch > leftEpoch ? currentEpoch - leftEpoch : 0n
  const epoch = satAddU32(admittedEpoch, away)
  const nextBondEpoch = bondState === 'held' ? satAddU32(bondEpoch, away) : bondEpoch
  const nextEp = satAddU32(currentEpoch, RETURN_COOLDOWN_EPOCHS)
  return {
    nextState: 'live',
    fillingDelta: 'enter',
    epoch,
    bondEpoch: nextBondEpoch,
    barredUntil: maxBigInt(barredUntil, nextEp),
    penalizedUntil: maxBigInt(penalizedUntil, nextEp),
  }
}

/**
 * Whether a held bond posted by `poster` for another place must be sent whole to the pool
 * (by `mark`, or before `settle`) because the poster was struck or found complicit (§3.3, §3.3.1 rules 6–7).
 */
export function childBondToPool(posterState: PlaceState, posterComplicit: boolean): boolean {
  return posterState === 'struck' || posterComplicit
}

export interface StruckEffects {
  readonly slashOwnBond: boolean
  readonly slashPostedBondsToPool: boolean
  readonly orphanChildren: boolean
}

/** Direct consequences applied when a place is struck (§3.3). */
export function struckEffects(): StruckEffects {
  return {
    slashOwnBond: true,
    slashPostedBondsToPool: true,
    orphanChildren: true,
  }
}

export function isSeasoned(admittedEpoch: bigint, currentEpoch: bigint, isFounder: boolean): boolean {
  return isFounder || (currentEpoch >= admittedEpoch && currentEpoch - admittedEpoch >= SEASONING_EPOCHS)
}

export function isBarred(barredUntil: bigint, currentEpoch: bigint): boolean {
  return barredUntil >= BARRED_FOREVER || currentEpoch < barredUntil
}

export function isCounted(
  state: PlaceState,
  admittedEpoch: bigint,
  currentEpoch: bigint,
  isFounder: boolean,
  orphan: boolean,
  penalizedUntil: bigint,
): boolean {
  if (state !== 'live' || orphan || currentEpoch < penalizedUntil) return false
  return isFounder || (currentEpoch >= admittedEpoch && currentEpoch - admittedEpoch >= COUNTED_EPOCHS)
}

/**
 * Whether a place belongs in `tenured` (§1.2, §1.5, §3.3.1 rule 2, §6.7).
 * Opening founders (`isOpeningFounder === true`) are tenured from epoch 0; founders added later
 * by governance and all other places require `bondState !== 'held'` (`'back'` or `'slashed'`) and
 * at least 13 epochs since admission.
 */
export function isTenured(
  state: PlaceState,
  admittedEpoch: bigint,
  currentEpoch: bigint,
  isOpeningFounder: boolean,
  bondState: BondState,
  orphan: boolean,
  penalizedUntil: bigint,
): boolean {
  if (state !== 'live' || orphan || currentEpoch < penalizedUntil) return false
  if (isOpeningFounder) return true
  return bondState !== 'held' && currentEpoch >= admittedEpoch && currentEpoch - admittedEpoch >= TENURED_EPOCHS
}

export function canVouch(
  state: PlaceState,
  admittedEpoch: bigint,
  currentEpoch: bigint,
  isFounder: boolean,
  hasCase: boolean,
  orphan: boolean,
  barredUntil: bigint,
): boolean {
  return (
    state === 'live' &&
    isSeasoned(admittedEpoch, currentEpoch, isFounder) &&
    !hasCase &&
    !orphan &&
    !isBarred(barredUntil, currentEpoch)
  )
}

/**
 * Whether a held bond may be returned to its voucher/guard (§1.4, §3.2, §3.3.1 rule 5, §6.4).
 * `bondEpoch` is when the bond was posted (admission, or adoption by a guard).
 * Refused while a case is open or while `silentSince` is set, however old the bond is.
 */
export function bondReleasable(
  bondState: BondState,
  bondEpoch: bigint,
  currentEpoch: bigint,
  hasCase: boolean,
  silentSince: bigint | null,
): boolean {
  return (
    bondState === 'held' &&
    !hasCase &&
    silentSince === null &&
    currentEpoch >= bondEpoch &&
    currentEpoch - bondEpoch >= TENURED_EPOCHS
  )
}

export interface VoucherPenalty {
  readonly slashThisBond: boolean
  readonly slashAllOpenBonds: boolean
  readonly inspectOpenChildren: boolean
  readonly barredUntil: bigint
  readonly outOfSetsUntil: bigint
  readonly penalizeParentVoucher: boolean
  readonly orphanChildren: boolean
}

function maxBigInt(a: bigint, b: bigint): bigint {
  return a > b ? a : b
}

export function voucherPenalty(
  verdict: VoucherVerdict,
  epoch: bigint,
  currentBarredUntil: bigint,
  currentOutUntil: bigint,
): VoucherPenalty {
  switch (verdict) {
    case 'none':
      return {
        slashThisBond: false,
        slashAllOpenBonds: false,
        inspectOpenChildren: false,
        barredUntil: currentBarredUntil,
        outOfSetsUntil: currentOutUntil,
        penalizeParentVoucher: false,
        orphanChildren: false,
      }
    case 'fair':
      return {
        slashThisBond: true,
        slashAllOpenBonds: false,
        inspectOpenChildren: false,
        barredUntil: currentBarredUntil,
        outOfSetsUntil: currentOutUntil,
        penalizeParentVoucher: false,
        orphanChildren: false,
      }
    case 'careless':
      return {
        slashThisBond: true,
        slashAllOpenBonds: false,
        inspectOpenChildren: true,
        barredUntil: maxBigInt(currentBarredUntil, satAddU32(epoch, BAR_CARELESS_EPOCHS)),
        outOfSetsUntil: currentOutUntil,
        penalizeParentVoucher: false,
        orphanChildren: false,
      }
    case 'complicit':
      return {
        slashThisBond: true,
        slashAllOpenBonds: true,
        inspectOpenChildren: true,
        barredUntil: BARRED_FOREVER,
        outOfSetsUntil: maxBigInt(currentOutUntil, satAddU32(epoch, PENALTY_COMPLICIT_EPOCHS)),
        penalizeParentVoucher: true,
        orphanChildren: true,
      }
  }
}

export function doubleEarlierPenalty(
  epoch: bigint,
  currentBarredUntil: bigint,
  currentOutUntil: bigint,
): { readonly barredUntil: bigint; readonly outOfSetsUntil: bigint } {
  const until = satAddU32(epoch, PENALTY_COMPLICIT_EPOCHS)
  return {
    barredUntil: maxBigInt(currentBarredUntil, until),
    outOfSetsUntil: maxBigInt(currentOutUntil, until),
  }
}
