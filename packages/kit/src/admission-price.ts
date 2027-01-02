/**
 * Client-side admission quote math for `crates/contracts/admission` (Spec 31, Design T §2.6, §3.2).
 *
 * Exact `bigint` implementation of the quote functions a client shows a person before paying
 * (`excessParts`, `excess`, `price`, `bondOf`, `totalCost`, `admissionBond`, `quoteAdmission`),
 * matching `crates/contracts/admission_rules/src/lib.rs` to the last unit via `admission.vectors.json`.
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
/** Floor for per-layer subtree mean `M_j`. */
export const MIN_MEAN = 8n
/** Bond multiple of the admission fee (`bond = 2 * fee`). */
export const BOND_MULTIPLE = 2n

const MAX_U128 = (1n << 128n) - 1n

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

export interface AdmissionQuote {
  readonly excess: ExcessParts
  readonly fee: bigint
  readonly bond: bigint
  readonly minPays: bigint
}

/** Piecewise-linear base-2 logarithm in Q16 fixed point (`Q = 65536`), exact at powers of two (§2.6). */
export function lg(n: bigint): bigint {
  if (n <= 1n) return 0n
  const k = BigInt(n.toString(2).length - 1)
  return k * Q + (((n - (1n << k)) * Q) >> k)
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

/** Total minimum payment the voucher brings (`3 * fee = fee + bond`), or `null` on overflow or negative input. */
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

/**
 * Quote an admission before paying (§2.6, §3.2): computes excess parts, fee, minimum bond
 * (`2 * fee`), and minimum total payment `pays` (`3 * fee`), or `null` if refused.
 */
export function quoteAdmission(
  base: bigint,
  depth: number,
  x: bigint,
  means: readonly bigint[],
  ancestors: readonly Ancestor[],
  openBonds: bigint,
): AdmissionQuote | null {
  if (depth < 2 || depth > MAX_DEPTH) return null
  const ex = excessParts(depth, x, means, ancestors, openBonds)
  const fee = price(base, ex.value)
  if (fee === null) return null
  const bond = bondOf(fee)
  const minPays = totalCost(fee)
  if (bond === null || minPays === null) return null
  return { excess: ex, fee, bond, minPays }
}
