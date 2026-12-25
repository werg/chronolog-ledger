/**
 * Free work-unit allowance per time window (`crates/core/tree/src/allowance.rs`,
 * `formal/lean/ChronologLedger/Allowance.lean`, Spec 13 §8 & Spec 14 §3) and
 * Spec 13 §8.3 work-fee calculation (`ceil(amount * declared / 1_000_000)`).
 *
 * Pure deterministic helpers matching the Rust and Lean models bit-for-bit,
 * usable in browsers and Node to preview allowance usage and payable fees
 * before signing.
 */

/** 366 days in milliseconds (`chronolog_tree::allowance::MAX_WINDOW`). */
export const ALLOWANCE_MAX_WINDOW = 31_622_400_000n
/** Last moment a JavaScript Date can name (`MAX_TIME`). */
export const ALLOWANCE_MAX_TIME = 8_640_000_000_000_000n
/** Largest exact JS integer (`MAX_UNITS = 2^53 - 1`). */
export const ALLOWANCE_MAX_UNITS = (1n << 53n) - 1n
/** Fixed size of an encoded allowance row: two little-endian u64 values (`window || used`). */
export const ALLOWANCE_ROW_BYTES = 16
/** Spec 13 §8.2-§8.3 fee divisor: `price.amount` is the fee for 1,000,000 work units. */
export const WORK_FEE_SCALE = 1_000_000n

const MAX_U64 = (1n << 64n) - 1n
const MAX_U256 = (1n << 256n) - 1n

/** Decoded allowance counter: window number (`floor(atMs / windowMs)`) and units spent in that window. */
export interface AllowanceRow {
  readonly window: bigint
  readonly used: bigint
}

/** Result of `spendAllowance`, matching `chronolog_tree::allowance::Spent` and `ChronologLedger.Allowance.Spent`. */
export interface AllowanceSpent {
  /** Encoded 16-byte row to keep, or the original row (possibly `null`) when `free === 0n`. */
  readonly row: Uint8Array | null
  /** Units covered for free in this window. */
  readonly free: bigint
  /** Free units remaining in this window after the spend. */
  readonly left: bigint
  /** Timestamp (ms) at which the next window starts with `most` free units again. */
  readonly again: bigint
}

/** Allowance schedule parameters for a ledger's free-transaction policy (Spec 14 §3). */
export interface AllowanceSchedule {
  readonly windowMs: bigint
  readonly most: bigint
}

/** Combined preview of allowance consumption and fee payable for the remaining units. */
export interface WorkFeeEstimate {
  readonly spent: AllowanceSpent
  /** Declared units not covered by the free allowance (`units - spent.free`). */
  readonly chargeableUnits: bigint
  /** Payable fee for `chargeableUnits` under `pricePerMillion` (Spec 13 §8.3). */
  readonly fee: bigint
}

/** Encode an `AllowanceRow` as 16 little-endian bytes (`u64le(window) || u64le(used)`). */
export function encodeAllowanceRow(row: AllowanceRow): Uint8Array {
  if (row.window < 0n || row.window > MAX_U64 || row.used < 0n || row.used > MAX_U64) {
    throw new RangeError('allowance: u64 out of range')
  }
  const out = new Uint8Array(ALLOWANCE_ROW_BYTES)
  const view = new DataView(out.buffer)
  view.setBigUint64(0, row.window, true)
  view.setBigUint64(8, row.used, true)
  return out
}

/** Decode a 16-byte little-endian allowance row, or `null` if the byte length is not 16. */
export function decodeAllowanceRow(bytes: Uint8Array): AllowanceRow | null {
  if (bytes.length !== ALLOWANCE_ROW_BYTES) return null
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength)
  return {
    window: view.getBigUint64(0, true),
    used: view.getBigUint64(8, true),
  }
}

/**
 * Spend `units` of free work at `atMs` (the entry's effective time), where `most` units are free
 * in each `windowMs`-millisecond window. Passing `units = 0n` queries remaining free units without
 * modifying `row`. Returns `null` if any parameter is out of range or `row` is malformed.
 */
export function spendAllowance(
  row: Uint8Array | null,
  atMs: bigint,
  units: bigint,
  windowMs: bigint,
  most: bigint,
): AllowanceSpent | null {
  if (
    atMs < 0n || atMs > ALLOWANCE_MAX_TIME
    || units < 0n || units > ALLOWANCE_MAX_UNITS
    || most < 0n || most > ALLOWANCE_MAX_UNITS
    || windowMs <= 0n || windowMs > ALLOWANCE_MAX_WINDOW
  ) {
    return null
  }
  let decoded: AllowanceRow | null = null
  if (row !== null) {
    decoded = decodeAllowanceRow(row)
    if (decoded === null) return null
  }
  const number = atMs / windowMs
  const used = decoded !== null && decoded.window === number ? decoded.used : 0n
  const left = most > used ? most - used : 0n
  const free = units < left ? units : left
  const nextRow = free === 0n
    ? (row !== null ? row.slice() : null)
    : encodeAllowanceRow({ window: number, used: used + free })
  return {
    row: nextRow,
    free,
    left: left - free,
    again: (number + 1n) * windowMs,
  }
}

/** Query how many free units remain in the current window without spending any (`units = 0n`). */
export const remainingAllowance = (
  row: Uint8Array | null,
  atMs: bigint,
  windowMs: bigint,
  most: bigint,
): AllowanceSpent | null => spendAllowance(row, atMs, 0n, windowMs, most)

/**
 * Compute the Spec 13 §8.3 work fee: `ceil(pricePerMillion * declaredUnits / 1_000_000)`.
 * Returns `null` if inputs are negative or `pricePerMillion * declaredUnits` overflows 256 bits (`fee:not_paid`).
 */
export function computeWorkFee(pricePerMillion: bigint, declaredUnits: bigint): bigint | null {
  if (pricePerMillion < 0n || declaredUnits < 0n) return null
  const product = pricePerMillion * declaredUnits
  if (product > MAX_U256) return null
  return product === 0n ? 0n : (product + (WORK_FEE_SCALE - 1n)) / WORK_FEE_SCALE
}

/**
 * Preview both free-allowance consumption and payable fee for a transaction of `units` declared work
 * at `atMs`. Returns `null` if the allowance parameters are out of range or the fee product overflows u256.
 */
export function estimateFeeWithAllowance(options: {
  readonly row: Uint8Array | null
  readonly atMs: bigint
  readonly units: bigint
  readonly windowMs: bigint
  readonly most: bigint
  readonly pricePerMillion: bigint
}): WorkFeeEstimate | null {
  const spent = spendAllowance(options.row, options.atMs, options.units, options.windowMs, options.most)
  if (spent === null) return null
  const chargeableUnits = options.units - spent.free
  const fee = computeWorkFee(options.pricePerMillion, chargeableUnits)
  if (fee === null) return null
  return { spent, chargeableUnits, fee }
}
