import { describe, expect, it } from 'vitest'
import {
  ALLOWANCE_MAX_TIME,
  ALLOWANCE_MAX_UNITS,
  ALLOWANCE_MAX_WINDOW,
  computeWorkFee,
  decodeAllowanceRow,
  encodeAllowanceRow,
  estimateFeeWithAllowance,
  remainingAllowance,
  spendAllowance,
} from './allowance.js'

describe('allowance (Spec 13 §8 & Spec 14 §3, matching Allowance.lean & allowance.rs)', () => {
  // Exact concrete values from formal/lean/Checks/Laws.lean (`allowWin`, `allowAt`, `allowS1..allowNext`)
  const allowWin = 2_592_000_000n // 30 days
  const allowAt = 1_798_074_813_436n
  const winNum = allowAt / allowWin

  it('round-trips 16-byte little-endian row encoding and rejects malformed lengths', () => {
    const encoded = encodeAllowanceRow({ window: 693n, used: 7n })
    expect(encoded).toHaveLength(16)
    expect(decodeAllowanceRow(encoded)).toEqual({ window: 693n, used: 7n })
    expect(decodeAllowanceRow(new Uint8Array(15))).toBeNull()
    expect(decodeAllowanceRow(new Uint8Array(17))).toBeNull()
    expect(() => encodeAllowanceRow({ window: -1n, used: 0n })).toThrow(RangeError)
    expect(() => encodeAllowanceRow({ window: 0n, used: 1n << 64n })).toThrow(RangeError)
  })

  it('matches Lean Allowance.lean laws: bounds, zero unchanged, same-window additivity, next-window reset, window cap', () => {
    const s1 = spendAllowance(null, allowAt, 3n, allowWin, 100n)!
    expect(decodeAllowanceRow(s1.row!)).toEqual({ window: winNum, used: 3n })
    expect(s1.free).toBe(3n)
    expect(s1.left).toBe(97n)
    expect(s1.again).toBe((winNum + 1n) * allowWin)

    // Zero-unit query leaves stored row unchanged
    const s0 = remainingAllowance(s1.row, allowAt, allowWin, 100n)!
    expect(s0.row).toEqual(s1.row)
    expect(s0.free).toBe(0n)
    expect(s0.left).toBe(97n)

    // Same-window additive spend
    const s2 = spendAllowance(s1.row, allowAt, 4n, allowWin, 100n)!
    expect(decodeAllowanceRow(s2.row!)).toEqual({ window: winNum, used: 7n })
    expect(s2.free).toBe(4n)
    expect(s2.left).toBe(93n)
    const combined = spendAllowance(null, allowAt, 7n, allowWin, 100n)!
    expect(s1.free + s2.free).toBe(combined.free)
    expect(s2.left).toBe(combined.left)
    expect(s2.row).toEqual(combined.row)

    // Window cap: requesting more than left grants only remaining free units, then 0
    const drain = spendAllowance(s2.row, allowAt + 1_000n, 200n, allowWin, 100n)!
    expect(drain.free).toBe(93n)
    expect(drain.left).toBe(0n)
    expect(decodeAllowanceRow(drain.row!)).toEqual({ window: winNum, used: 100n })

    const empty = spendAllowance(drain.row, allowAt + 2_000n, 10n, allowWin, 100n)!
    expect(empty.free).toBe(0n)
    expect(empty.left).toBe(0n)
    expect(empty.row).toEqual(drain.row)

    // Next window resets cleanly once time reaches `again`
    const next = spendAllowance(drain.row, s1.again, 5n, allowWin, 100n)!
    expect(decodeAllowanceRow(next.row!)).toEqual({ window: winNum + 1n, used: 5n })
    expect(next.free).toBe(5n)
    expect(next.left).toBe(95n)
    expect(next.again).toBe((winNum + 2n) * allowWin)
  })

  it('returns null on out-of-range parameters or malformed rows', () => {
    expect(spendAllowance(null, -1n, 1n, 1_000n, 10n)).toBeNull()
    expect(spendAllowance(null, ALLOWANCE_MAX_TIME + 1n, 1n, 1_000n, 10n)).toBeNull()
    expect(spendAllowance(null, 0n, ALLOWANCE_MAX_UNITS + 1n, 1_000n, 10n)).toBeNull()
    expect(spendAllowance(null, 0n, 1n, 1_000n, ALLOWANCE_MAX_UNITS + 1n)).toBeNull()
    expect(spendAllowance(null, 0n, 1n, 0n, 10n)).toBeNull()
    expect(spendAllowance(null, 0n, 1n, ALLOWANCE_MAX_WINDOW + 1n, 10n)).toBeNull()
    expect(spendAllowance(new Uint8Array(8), 0n, 1n, 1_000n, 10n)).toBeNull()
  })

  it('computes Spec 13 §8.3 work fees with ceiling division and u256 overflow refusal', () => {
    expect(computeWorkFee(0n, 50_000n)).toBe(0n)
    expect(computeWorkFee(500n, 0n)).toBe(0n)
    expect(computeWorkFee(1n, 1n)).toBe(1n)
    expect(computeWorkFee(1n, 1_000_000n)).toBe(1n)
    expect(computeWorkFee(1n, 1_000_001n)).toBe(2n)
    expect(computeWorkFee(2_500n, 40_000n)).toBe(100n)
    expect(computeWorkFee(-1n, 10n)).toBeNull()
    expect(computeWorkFee(1n << 255n, 2n)).toBeNull()
  })

  it('estimates payable fee after deducting free allowance units', () => {
    const freeRun = estimateFeeWithAllowance({
      row: null,
      atMs: allowAt,
      units: 50_000n,
      windowMs: allowWin,
      most: 100_000n,
      pricePerMillion: 1_000n,
    })!
    expect(freeRun.spent.free).toBe(50_000n)
    expect(freeRun.chargeableUnits).toBe(0n)
    expect(freeRun.fee).toBe(0n)

    const partialRun = estimateFeeWithAllowance({
      row: freeRun.spent.row,
      atMs: allowAt + 10_000n,
      units: 80_000n,
      windowMs: allowWin,
      most: 100_000n,
      pricePerMillion: 1_000n,
    })!
    expect(partialRun.spent.free).toBe(50_000n)
    expect(partialRun.spent.left).toBe(0n)
    expect(partialRun.chargeableUnits).toBe(30_000n)
    expect(partialRun.fee).toBe(30n)
  })
})
