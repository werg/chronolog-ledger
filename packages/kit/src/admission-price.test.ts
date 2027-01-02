import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { admissionPrice } from './index.js'
import {
  admissionBond,
  bondOf,
  excess,
  excessParts,
  FIRST_REFUSED_EXCESS,
  lg,
  MAX_ACCEPTED_EXCESS,
  MAX_BASE,
  MAX_DEPTH,
  price,
  Q,
  quoteAdmission,
  totalCost,
  type Ancestor,
} from './admission-price.js'

interface VectorsJson {
  readonly lg: readonly { readonly n: string | number; readonly expected: string | number }[]
  readonly price: readonly { readonly base: string; readonly e: number; readonly expected: string | null }[]
  readonly excess: readonly {
    readonly d: number
    readonly x: number
    readonly means: readonly number[]
    readonly ancestors: readonly (readonly [number, number])[]
    readonly open: number
    readonly deep: number
    readonly thin: number
    readonly fat: number
    readonly wide: number
    readonly expected: number
  }[]
  readonly admission_bond: readonly {
    readonly fee: string
    readonly pays: string
    readonly expected: string | null
  }[]
}

const VECTORS = JSON.parse(
  readFileSync(new URL('./admission.vectors.json', import.meta.url), 'utf8'),
) as VectorsJson

const MAX_U64 = (1n << 64n) - 1n
const MAX_U128 = (1n << 128n) - 1n

describe('admission-price client quote (Spec 31)', () => {
  it('re-exports quote helpers from the kit entrypoint', () => {
    expect(admissionPrice.price).toBe(price)
    expect(admissionPrice.excess).toBe(excess)
    expect(admissionPrice.excessParts).toBe(excessParts)
    expect(admissionPrice.bondOf).toBe(bondOf)
    expect(admissionPrice.totalCost).toBe(totalCost)
    expect(admissionPrice.admissionBond).toBe(admissionBond)
    expect(admissionPrice.quoteAdmission).toBe(quoteAdmission)
  })

  it('matches every shared quote vector in admission.vectors.json (§2.6, §3.2)', () => {
    for (const v of VECTORS.lg) {
      expect(lg(BigInt(v.n))).toBe(BigInt(v.expected))
    }

    for (const v of VECTORS.price) {
      expect(price(BigInt(v.base), BigInt(v.e))).toBe(v.expected === null ? null : BigInt(v.expected))
    }

    for (const v of VECTORS.excess) {
      const means = v.means.map(m => BigInt(m))
      const ancs: Ancestor[] = v.ancestors.map(([depth, size]) => ({ depth, size: BigInt(size) }))
      const parts = excessParts(v.d, BigInt(v.x), means, ancs, BigInt(v.open))
      expect(parts).toEqual({
        deep: BigInt(v.deep),
        thin: BigInt(v.thin),
        fat: BigInt(v.fat),
        wide: BigInt(v.wide),
        value: BigInt(v.expected),
      })
      expect(excess(v.d, BigInt(v.x), means, ancs, BigInt(v.open))).toBe(BigInt(v.expected))
    }

    for (const v of VECTORS.admission_bond) {
      expect(admissionBond(BigInt(v.fee), BigInt(v.pays))).toBe(
        v.expected === null ? null : BigInt(v.expected),
      )
    }
  })

  it('lg and price never fall for all n to 300,000 and all E to the refused one', () => {
    let prevLg = lg(0n)
    expect(prevLg).toBe(0n)
    let lgFellAt: number | null = null
    for (let n = 1; n <= 300_000; n++) {
      const cur = lg(BigInt(n))
      if (cur < prevLg) {
        lgFellAt = n
        break
      }
      prevLg = cur
    }
    expect(lgFellAt).toBeNull()
    for (let k = 0n; k < 64n; k++) {
      expect(lg(1n << k)).toBe(k * Q)
    }

    for (const base of [1n, 1_000_000n, MAX_BASE]) {
      let prev = 0n
      let failedAt: bigint | null = null
      for (let e = 0n; e <= MAX_ACCEPTED_EXCESS; e++) {
        const p = price(base, e)
        if (p === null || p < prev) {
          failedAt = e
          break
        }
        prev = p
      }
      expect(failedAt).toBeNull()
      expect(price(base, FIRST_REFUSED_EXCESS)).toBeNull()
    }
  })

  it('handles max base, overflow bounds, and quoteAdmission end to end', () => {
    const maxFee = price(MAX_BASE, MAX_ACCEPTED_EXCESS)
    expect(maxFee).toBe(20_281_326_406_117_295_715_107_261_644_800n)
    if (maxFee !== null) {
      expect(maxFee <= MAX_U128).toBe(true)
      expect(bondOf(maxFee)).toBe(2n * maxFee)
      expect(totalCost(maxFee)).toBe(3n * maxFee)
      expect(admissionBond(maxFee, 3n * maxFee + 7n)).toBe(2n * maxFee + 7n)
    }

    expect(price(MAX_BASE, FIRST_REFUSED_EXCESS)).toBeNull()
    expect(price(MAX_BASE + 1n, 0n)).toBeNull()
    expect(price(0n, 0n)).toBeNull()
    expect(price(1n, -1n)).toBeNull()
    expect(price(1n, MAX_U64)).toBeNull()
    expect(bondOf(-1n)).toBeNull()
    expect(totalCost(-1n)).toBeNull()
    expect(admissionBond(1_000n, 2_999n)).toBeNull()

    // quoteAdmission combines excessParts, price, bondOf, and totalCost and checks depth bounds
    const b = 1_000_000n
    const q = quoteAdmission(b, 2, Q, [0n, 8n], [{ depth: 1, size: 16n }], 15n)
    expect(q).toEqual({
      excess: { deep: 0n, thin: 0n, fat: 0n, wide: Q, value: Q },
      fee: 4_000_000n,
      bond: 8_000_000n,
      minPays: 12_000_000n,
    })
    expect(quoteAdmission(b, 1, Q, [0n, 8n], [], 0n)).toBeNull()
    expect(quoteAdmission(b, MAX_DEPTH + 1, 32n * Q, [0n, 8n], [], 0n)).toBeNull()
    expect(quoteAdmission(b, 10, Q, [0n, 8n], [], 0n)).toBeNull() // deep = 8*Q > MAX_ACCEPTED_EXCESS
  })
})
