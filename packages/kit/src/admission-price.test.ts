import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import {
  addFresh,
  admissionBond,
  applySilence,
  BARRED_FOREVER,
  bondCountsOpen,
  bondOf,
  bondReleasable,
  canChallenge,
  canRekey,
  canVouch,
  childBondToPool,
  complicitParentSlash,
  deposit,
  doubleEarlierPenalty,
  epochOf,
  excess,
  excessParts,
  fills,
  FIRST_REFUSED_EXCESS,
  founderOfferOpen,
  isCounted,
  isSeasoned,
  isTenured,
  layerCapacities,
  LAYERS,
  lg,
  maturedBuckets,
  MAX_ACCEPTED_EXCESS,
  MAX_BASE,
  MAX_DEPTH,
  MAX_U128,
  MAX_U32,
  MAX_U64,
  MIN_MEAN,
  price,
  Q,
  returnPlace,
  silenceLapsed,
  slash,
  slashHeld,
  slashOtherBond,
  snapshot,
  stateAfterBondEnd,
  struckEffects,
  totalCost,
  transitionPlace,
  turn,
  turnOne,
  voucherPenalty,
  type Ancestor,
  type BondAction,
  type BondState,
  type Buckets,
  type DepositOutcome,
  type FillingDelta,
  type PlaceEvent,
  type PlaceState,
  type SilenceAction,
  type Snapshot,
} from './admission-price.js'

interface BucketsJson {
  readonly epoch: number
  readonly seasoned: number
  readonly b0: number
  readonly b1: number
  readonly b2: number
  readonly b3: number
}

interface VectorsJson {
  readonly lg: readonly { readonly n: string | number; readonly expected: string | number }[]
  readonly price: readonly { readonly base: string; readonly e: number; readonly expected: string | null }[]
  readonly snapshot: readonly {
    readonly branches: number
    readonly founders_live: number
    readonly layers: readonly (readonly number[])[]
    readonly x: number
    readonly means: readonly number[]
  }[]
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
  readonly epoch_of: readonly {
    readonly begun_ms: string | number
    readonly epoch_ms: string | number
    readonly at_ms: string | number
    readonly stored: number
    readonly expected: number
  }[]
  readonly turn: readonly {
    readonly before: BucketsJson
    readonly to_epoch: number
    readonly after: BucketsJson
  }[]
  readonly slash: readonly {
    readonly bond: string
    readonly reported: boolean
    readonly reporter: string
    readonly pool: string
  }[]
  readonly slash_held: readonly {
    readonly bond: string
    readonly bond_state: BondState
    readonly reported: boolean
    readonly reporter: string
    readonly pool: string
  }[]
  readonly slash_other_bond: readonly {
    readonly bond: string
    readonly bond_state: BondState
    readonly reporter: string
    readonly pool: string
  }[]
  readonly complicit_parent_slash: readonly {
    readonly bond: string
    readonly slashed: string
    readonly remaining: string
  }[]
  readonly deposit: readonly {
    readonly outcome: DepositOutcome
    readonly amount: string
    readonly challenger: string
    readonly challenged: string
    readonly pool: string
  }[]
  readonly transitions: readonly {
    readonly state: PlaceState
    readonly has_case: boolean
    readonly event: PlaceEvent
    readonly expected: null | {
      readonly next_state: PlaceState
      readonly filling_delta: FillingDelta
      readonly bond_action: BondAction
      readonly silence_action: SilenceAction
    }
  }[]
  readonly bond_releasable: readonly {
    readonly bond_state: BondState
    readonly bond_epoch: number
    readonly current_epoch: number
    readonly has_case: boolean
    readonly silent_since: number | null
    readonly expected: boolean
  }[]
  readonly tenured: readonly {
    readonly state: PlaceState
    readonly admitted_epoch: number
    readonly current_epoch: number
    readonly is_opening_founder: boolean
    readonly bond_state: BondState
    readonly orphan: boolean
    readonly penalized_until: number
    readonly expected: boolean
  }[]
  readonly admission_bond: readonly {
    readonly fee: string
    readonly pays: string
    readonly expected: string | null
  }[]
  readonly return_place: readonly {
    readonly state: PlaceState
    readonly has_case: boolean
    readonly silent_since: number | null
    readonly left_epoch: number | null
    readonly admitted_epoch: number
    readonly bond_state: BondState
    readonly bond_epoch: number
    readonly barred_until: number
    readonly penalized_until: number
    readonly current_epoch: number
    readonly expected: null | {
      readonly next_state: PlaceState
      readonly filling_delta: FillingDelta
      readonly epoch: number
      readonly bond_epoch: number
      readonly barred_until: number
      readonly penalized_until: number
    }
  }[]
}

const VECTORS = JSON.parse(
  readFileSync(new URL('./admission.vectors.json', import.meta.url), 'utf8'),
) as VectorsJson

function toBuckets(b: BucketsJson): Buckets {
  return {
    epoch: BigInt(b.epoch),
    seasoned: BigInt(b.seasoned),
    b0: BigInt(b.b0),
    b1: BigInt(b.b1),
    b2: BigInt(b.b2),
    b3: BigInt(b.b3),
  }
}

function roundDiv(num: bigint, den: bigint): bigint {
  return (num + den / 2n) / den
}

interface SimNode {
  readonly parent: number | null
  readonly depth: number
  readonly branch: number
  size: bigint
  open: bigint
}

class SimTree {
  readonly branches: number
  readonly nodes: SimNode[]
  seasoned: bigint[][]

  constructor(branches: number) {
    this.branches = branches
    this.nodes = Array.from({ length: branches }, (_, r) => ({
      parent: null,
      depth: 1,
      branch: r,
      size: 1n,
      open: 0n,
    }))
    this.seasoned = [
      new Array<bigint>(branches).fill(0n),
      new Array<bigint>(branches).fill(1n),
    ]
  }

  snap(): Snapshot {
    const founderRow = this.seasoned[1] ?? []
    let foundersLive = 0n
    for (const v of founderRow) foundersLive += v
    return snapshot(this.seasoned, foundersLive)
  }

  ancestorsOf(voucher: number): Ancestor[] {
    const out: Ancestor[] = []
    let cur: number | null = voucher
    while (cur !== null) {
      const n: SimNode | undefined = this.nodes[cur]
      if (!n) break
      out.push({ depth: n.depth, size: n.size })
      cur = n.parent
    }
    return out
  }

  admit(voucher: number, snap: Snapshot, base: bigint, seasonNow: boolean): { readonly id: number; readonly fee: bigint } {
    const vNode = this.nodes[voucher]
    if (!vNode) throw new Error(`missing voucher ${voucher}`)
    const depth = vNode.depth + 1
    const branch = vNode.branch
    const ancs = this.ancestorsOf(voucher)
    const e = excess(depth, snap.x, snap.means, ancs, vNode.open)
    const fee = price(base, e)
    if (fee === null) throw new Error(`refused at depth=${depth} E=${e}`)
    const id = this.nodes.length
    this.nodes.push({ parent: voucher, depth, branch, size: 1n, open: 0n })
    vNode.open += 1n
    let cur: number | null = voucher
    while (cur !== null) {
      const n: SimNode | undefined = this.nodes[cur]
      if (!n) break
      n.size += 1n
      cur = n.parent
    }
    if (seasonNow) {
      while (this.seasoned.length <= depth) {
        this.seasoned.push(new Array<bigint>(this.branches).fill(0n))
      }
      const row = this.seasoned[depth]
      if (row) row[branch] = (row[branch] ?? 0n) + 1n
    }
    return { id, fee }
  }

  seasonAll(): void {
    let maxD = 1
    for (const n of this.nodes) {
      if (n.depth > maxD) maxD = n.depth
    }
    this.seasoned = Array.from({ length: maxD + 1 }, () => new Array<bigint>(this.branches).fill(0n))
    for (const n of this.nodes) {
      const row = this.seasoned[n.depth]
      if (row) row[n.branch] = (row[n.branch] ?? 0n) + 1n
    }
  }

  clearAllOpen(): void {
    for (const n of this.nodes) n.open = 0n
  }
}

function buildBalancedBinary(branches: number, maxDepth: number): SimTree {
  const tree = new SimTree(branches)
  const b = 1_000_000n
  let prevLayer = Array.from({ length: branches }, (_, i) => i)
  for (let d = 2; d <= maxDepth; d++) {
    const snap = tree.snap()
    const nextLayer: number[] = []
    for (const v of prevLayer) {
      for (let c = 0; c < 2; c++) {
        const { id, fee } = tree.admit(v, snap, b, false)
        if (fee !== b) throw new Error(`balanced binary fee mismatch at depth ${d}: ${fee}`)
        nextLayer.push(id)
      }
    }
    tree.seasonAll()
    prevLayer = nextLayer
  }
  return tree
}

describe('admission-price (Design T unit T1)', () => {
  it('matches every shared vector in admission.vectors.json (§2.6, §3.3, §4.1-4.2)', () => {
    for (const v of VECTORS.lg) {
      expect(lg(BigInt(v.n))).toBe(BigInt(v.expected))
    }

    for (const v of VECTORS.price) {
      expect(price(BigInt(v.base), BigInt(v.e))).toBe(v.expected === null ? null : BigInt(v.expected))
    }

    for (const v of VECTORS.snapshot) {
      const layers = v.layers.map(row => row.map(c => BigInt(c)))
      const snap = snapshot(layers, BigInt(v.founders_live))
      expect(snap.x).toBe(BigInt(v.x))
      expect(snap.means).toEqual(v.means.map(m => BigInt(m)))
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

    for (const v of VECTORS.epoch_of) {
      expect(epochOf(BigInt(v.begun_ms), BigInt(v.epoch_ms), BigInt(v.at_ms), BigInt(v.stored))).toBe(
        BigInt(v.expected),
      )
    }

    for (const v of VECTORS.turn) {
      expect(turn(toBuckets(v.before), BigInt(v.to_epoch))).toEqual(toBuckets(v.after))
    }

    for (const v of VECTORS.slash) {
      const bond = BigInt(v.bond)
      const res = slash(bond, v.reported)
      expect(res).toEqual({ reporter: BigInt(v.reporter), pool: BigInt(v.pool) })
      expect(res.reporter + res.pool).toBe(bond)
      expect(res.reporter <= res.pool).toBe(true)
    }

    for (const v of VECTORS.slash_held) {
      const bond = BigInt(v.bond)
      expect(slashHeld(bond, v.bond_state, v.reported)).toEqual({
        reporter: BigInt(v.reporter),
        pool: BigInt(v.pool),
      })
    }

    for (const v of VECTORS.slash_other_bond) {
      const bond = BigInt(v.bond)
      expect(slashOtherBond(bond, v.bond_state)).toEqual({
        reporter: BigInt(v.reporter),
        pool: BigInt(v.pool),
      })
    }

    for (const v of VECTORS.complicit_parent_slash) {
      const bond = BigInt(v.bond)
      const res = complicitParentSlash(bond)
      expect(res).toEqual({ slashed: BigInt(v.slashed), remaining: BigInt(v.remaining) })
      expect(res.slashed + res.remaining).toBe(bond)
      expect(res.slashed <= res.remaining).toBe(true)
    }

    for (const v of VECTORS.deposit) {
      const amount = BigInt(v.amount)
      const res = deposit(v.outcome, amount)
      expect(res).toEqual({
        challenger: BigInt(v.challenger),
        challenged: BigInt(v.challenged),
        pool: BigInt(v.pool),
      })
      expect(res.challenger + res.challenged + res.pool).toBe(amount)
    }

    for (const v of VECTORS.transitions) {
      const res = transitionPlace(v.state, v.has_case, v.event)
      if (v.expected === null) {
        expect(res).toBeNull()
      } else {
        expect(res).toEqual({
          nextState: v.expected.next_state,
          fillingDelta: v.expected.filling_delta,
          bondAction: v.expected.bond_action,
          silenceAction: v.expected.silence_action,
        })
      }
    }

    for (const v of VECTORS.bond_releasable) {
      expect(
        bondReleasable(
          v.bond_state,
          BigInt(v.bond_epoch),
          BigInt(v.current_epoch),
          v.has_case,
          v.silent_since === null ? null : BigInt(v.silent_since),
        ),
      ).toBe(v.expected)
    }

    for (const v of VECTORS.tenured) {
      expect(
        isTenured(
          v.state,
          BigInt(v.admitted_epoch),
          BigInt(v.current_epoch),
          v.is_opening_founder,
          v.bond_state,
          v.orphan,
          BigInt(v.penalized_until),
        ),
      ).toBe(v.expected)
    }

    for (const v of VECTORS.admission_bond) {
      expect(admissionBond(BigInt(v.fee), BigInt(v.pays))).toBe(
        v.expected === null ? null : BigInt(v.expected),
      )
    }

    for (const v of VECTORS.return_place) {
      const res = returnPlace(
        v.state,
        v.has_case,
        v.silent_since === null ? null : BigInt(v.silent_since),
        v.left_epoch === null ? null : BigInt(v.left_epoch),
        BigInt(v.admitted_epoch),
        v.bond_state,
        BigInt(v.bond_epoch),
        BigInt(v.barred_until),
        BigInt(v.penalized_until),
        BigInt(v.current_epoch),
      )
      if (v.expected === null) {
        expect(res).toBeNull()
      } else {
        expect(res).toEqual({
          nextState: v.expected.next_state,
          fillingDelta: v.expected.filling_delta,
          epoch: BigInt(v.expected.epoch),
          bondEpoch: BigInt(v.expected.bond_epoch),
          barredUntil: BigInt(v.expected.barred_until),
          penalizedUntil: BigInt(v.expected.penalized_until),
        })
      }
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

  it('largest base and E do not overflow u128, and one more is refused', () => {
    const maxFee = price(MAX_BASE, MAX_ACCEPTED_EXCESS)
    expect(maxFee).toBe(20_281_326_406_117_295_715_107_261_644_800n)
    if (maxFee !== null) {
      expect(maxFee <= MAX_U128).toBe(true)
      expect(bondOf(maxFee)).toBe(2n * maxFee)
      expect(totalCost(maxFee)).toBe(3n * maxFee)
    }

    expect(price(MAX_BASE, FIRST_REFUSED_EXCESS)).toBeNull()
    expect(price(MAX_BASE + 1n, 0n)).toBeNull()
    expect(price(0n, 0n)).toBeNull()
    expect(price(1n, -1n)).toBeNull()
    expect(price(1n, MAX_U64)).toBeNull()
  })

  it('reproduces the worked tables of §2.7', () => {
    const b = 1_000_000n

    // 1. Balanced trees (12 founders): 2 to layer 11, 3 to layer 8, 4 to layer 8
    const balancedCases: readonly (readonly [number, number, number, bigint])[] = [
      [2, 11, 12_288, 1_000_000n],
      [3, 8, 26_244, 1_000_000n],
      [4, 8, 196_608, 1_023_559n],
    ]
    for (const [k, maxD, expectedLast, expectedHighest] of balancedCases) {
      const tree = new SimTree(12)
      let prevLayer = Array.from({ length: 12 }, (_, i) => i)
      let highest = 0n
      for (let d = 2; d <= maxD; d++) {
        const snap = tree.snap()
        const nextLayer: number[] = []
        let layerSum = 0n
        for (const v of prevLayer) {
          for (let c = 0; c < k; c++) {
            const { id, fee } = tree.admit(v, snap, b, false)
            if (fee > highest) highest = fee
            layerSum += fee
            nextLayer.push(id)
          }
        }
        expect(roundDiv(layerSum * 10n, BigInt(nextLayer.length) * b)).toBe(10n)
        tree.seasonAll()
        prevLayer = nextLayer
      }
      expect(prevLayer.length).toBe(expectedLast)
      expect(highest).toBe(expectedHighest)
      expect(roundDiv(highest * 100n, b)).toBe(k === 4 ? 102n : 100n)
    }

    // 2. One long chain in a young tree (12 founders, everything seasoned at once)
    {
      const tree = new SimTree(12)
      let tip = 0
      const fees: bigint[] = []
      for (let d = 2; d <= 8; d++) {
        const snap = tree.snap()
        const res = tree.admit(tip, snap, b, true)
        fees.push(res.fee)
        tip = res.id
      }
      expect(fees[0]).toBe(1_000_000n) // d=2: 1.0 b
      expect(roundDiv((fees[1] ?? 0n) * 10n, b)).toBe(38n) // d=3: 3.8 b
      expect(roundDiv((fees[2] ?? 0n) * 10n, b)).toBe(296n) // d=4: 29.6 b
      expect(roundDiv(fees[3] ?? 0n, b)).toBe(463n) // d=5: 463 b
      expect(roundDiv(fees[4] ?? 0n, b)).toBe(14_476n) // d=6: 14,476 b
      expect((fees[5] ?? 0n) / b).toBe(904_176n) // d=7: 904,176 b (exact integer multiple)
      expect((fees[5] ?? 0n) % b).toBe(0n)
      const d8Units = (fees[6] ?? 0n) / b
      expect(d8Units >= 110_000_000n && d8Units <= 115_000_000n).toBe(true) // d=8: 1.1e8 b
    }

    // 3. One long chain in a grown tree (6,132 places, frontier 9) hanging from depth 3
    {
      const tree = buildBalancedBinary(12, 9)
      expect(tree.nodes.length).toBe(6_132)
      const snap = tree.snap()
      expect(snap.x).toBe(9n * Q)
      let tip = tree.nodes.findIndex(n => n.depth === 3)
      expect(tip).toBeGreaterThanOrEqual(0)
      const fees: bigint[] = []
      for (let d = 4; d <= 13; d++) {
        const res = tree.admit(tip, snap, b, false)
        fees.push(res.fee)
        tip = res.id
      }
      for (let i = 0; i < 5; i++) expect(fees[i]).toBe(b)
      expect(fees[5]).toBe(2_812_500n) // d=9: 2.8125 b (2.8 b)
      expect(fees[6]).toBe(11n * b) // d=10: 11 b
      expect(fees[7]).toBe(61n * b) // d=11: 61 b
      expect(fees[8]).toBe(512n * b) // d=12: 512 b
      expect(fees[9]).toBe(10_816n * b) // d=13: 10,816 b
    }

    // 4. Dense clusters below a place of depth 4 (BFS, immediate seasoning)
    {
      const runCluster = (baseDepth: number, k: number, totalAdds: number): readonly bigint[] => {
        const tree = buildBalancedBinary(12, baseDepth)
        tree.clearAllOpen()
        const root = tree.nodes.findIndex(n => n.depth === 4)
        const queue: { id: number; used: number }[] = [{ id: root, used: 0 }]
        let head = 0
        let sum = 0n
        const checkpoints: bigint[] = []
        for (let added = 1; added <= totalAdds; added++) {
          const entry = queue[head]
          if (!entry) throw new Error('empty cluster queue')
          const snap = tree.snap()
          const { id: child, fee } = tree.admit(entry.id, snap, b, true)
          sum += fee
          entry.used += 1
          if (entry.used >= k) head += 1
          queue.push({ id: child, used: 0 })
          if (
            added === 64 ||
            added === 256 ||
            added === 512 ||
            added === 1_024 ||
            added === 2_048 ||
            added === 4_096
          ) {
            checkpoints.push(sum)
          }
        }
        return checkpoints
      }

      const r1 = runCluster(9, 4, 4_096)
      expect(roundDiv(r1[0] ?? 0n, b)).toBe(64n)
      expect(roundDiv(r1[1] ?? 0n, b)).toBe(267n)
      expect((r1[2] ?? 0n) > 900n * b && (r1[2] ?? 0n) < 1_100n * b).toBe(true)
      expect((r1[3] ?? 0n) > 7_000n * b && (r1[3] ?? 0n) < 9_000n * b).toBe(true)
      expect((r1[4] ?? 0n) > 90_000n * b && (r1[4] ?? 0n) < 130_000n * b).toBe(true)
      expect((r1[5] ?? 0n) > 1_400_000n * b && (r1[5] ?? 0n) < 2_100_000n * b).toBe(true)

      const r2 = runCluster(9, 2, 4_096)
      expect(roundDiv(r2[0] ?? 0n, b)).toBe(64n)
      expect(roundDiv(r2[1] ?? 0n, b)).toBe(694n)
      expect((r2[2] ?? 0n) > 8_500n * b && (r2[2] ?? 0n) < 11_000n * b).toBe(true)
      expect((r2[3] ?? 0n) > 260_000n * b && (r2[3] ?? 0n) < 340_000n * b).toBe(true)
      expect((r2[4] ?? 0n) > 15_000_000n * b && (r2[4] ?? 0n) < 24_000_000n * b).toBe(true)
      expect((r2[5] ?? 0n) > 1_800_000_000n * b && (r2[5] ?? 0n) < 2_900_000_000n * b).toBe(true)

      const r3 = runCluster(11, 4, 4_096)
      expect(roundDiv(r3[0] ?? 0n, b)).toBe(64n)
      expect(roundDiv(r3[1] ?? 0n, b)).toBe(256n)
      expect(roundDiv(r3[2] ?? 0n, b)).toBe(512n)
      expect(roundDiv(r3[3] ?? 0n, b)).toBe(1_062n)
      expect((r3[4] ?? 0n) > 3_400n * b && (r3[4] ?? 0n) < 4_400n * b).toBe(true)
      expect((r3[5] ?? 0n) > 25_000n * b && (r3[5] ?? 0n) < 36_000n * b).toBe(true)
    }

    // 5. A star: fresh voucher (open = 0, §2.5) and binary-tree voucher (open = 2, §2.7)
    {
      const means = [0n, 1_000n, 1_000n]
      const ancs: readonly Ancestor[] = [{ depth: 1, size: 1n }]
      const feeAt = (open: bigint): bigint => {
        const f = price(b, excess(2, Q, means, ancs, open))
        if (f === null) throw new Error('star fee refused')
        return f
      }

      // §2.5: 7 open free, 15 -> 4 b, 31 -> 32 b
      expect(feeAt(0n)).toBe(b)
      expect(feeAt(7n)).toBe(b)
      expect(feeAt(9n)).toBe(1_406_250n)
      expect(feeAt(15n)).toBe(4n * b)
      expect(feeAt(31n)).toBe(32n * b)
      expect(feeAt(63n)).toBe(512n * b)

      // §2.7 "A star" (voucher starting with 2 open bonds: 1, 1.9, 5.3, 39, 584 b; total 7,099 b)
      let sum64 = 0n
      for (let k = 1n; k <= 64n; k++) sum64 += feeAt(2n + k - 1n)
      expect(feeAt(2n)).toBe(b)
      expect(feeAt(11n)).toBe(1_875_000n)
      expect(feeAt(17n)).toBe(5_281_250n)
      expect(feeAt(33n)).toBe(39_062_500n)
      expect(feeAt(65n)).toBe(584_250_000n)
      expect(roundDiv(sum64, b)).toBe(7_099n)
    }

    // 6. Spread-out attacker table (§2.7)
    const spreadCases: readonly (readonly [bigint, bigint, bigint, bigint])[] = [
      [1_000n, 53n, 112n, 500n],
      [10_000n, 527n, 1_112n, 5_000n],
      [100_000n, 5_264n, 11_112n, 50_000n],
    ]
    for (const [real, e5, e10, e3] of spreadCases) {
      const f5 = (real + 18n) / 19n
      const f10 = (real + 8n) / 9n
      const f3 = (real + 1n) / 2n
      expect([f5, f10, f3]).toEqual([e5, e10, e3])
      expect(bondOf(f5 * b)).toBe(2n * f5 * b)
      expect(bondOf(f10 * b)).toBe(2n * f10 * b)
      expect(bondOf(f3 * b)).toBe(2n * f3 * b)
    }
  })

  it('one captured branch never moves x above 1.21 with 12 founders', () => {
    const branches = 12
    const bound121 = (121n * Q) / 100n
    for (let maxD = 2; maxD <= MAX_DEPTH; maxD++) {
      const layers: bigint[][] = Array.from({ length: maxD + 1 }, () => new Array<bigint>(branches).fill(0n))
      layers[1] = new Array<bigint>(branches).fill(1n)
      for (let d = 2; d <= maxD; d++) {
        const row = layers[d]
        if (row) row[0] = MAX_U32
      }
      const snap = snapshot(layers, 12n)
      expect(snap.x <= 78_640n).toBe(true)
      expect(snap.x <= bound121).toBe(true)
    }

    const capturedX = (k: number): bigint => {
      const layers: bigint[][] = Array.from({ length: LAYERS }, () => new Array<bigint>(branches).fill(0n))
      layers[1] = new Array<bigint>(branches).fill(1n)
      for (let d = 2; d < LAYERS; d++) {
        const row = layers[d]
        if (row) {
          for (let r = 0; r < k; r++) row[r] = MAX_U32
        }
      }
      return snapshot(layers, 12n).x
    }
    expect(capturedX(2) <= (3n * Q) / 2n && capturedX(2) >= (3n * Q) / 2n - 20n).toBe(true)
    expect(capturedX(3) <= 2n * Q && capturedX(3) >= 2n * Q - 20n).toBe(true)
    expect(capturedX(4) <= 3n * Q && capturedX(4) >= 196_000n).toBe(true)
    // 6 branches at MAX_U32: c_d = 12*2^d, cap_d = 2^d <= MAX_U32 for d=2..=31 (phi_d = Q),
    // but at d=32 cap_32 = 2^32 = MAX_U32 + 1, so e_32 = 6*(2^32 - 1), phi_32 = Q - 1,
    // and x = 32*Q - 1 (still making deep(32) = 0).
    const x6 = capturedX(6)
    expect(x6).toBe(32n * Q - 1n)
    expect(excessParts(32, x6, new Array<bigint>(LAYERS).fill(MIN_MEAN), [], 0n).deep).toBe(0n)
  })

  it('adding places in one branch never lowers the capacity of any layer', () => {
    for (const branches of [7, 12, 64]) {
      const baseLayers: bigint[][] = Array.from({ length: 10 }, () => new Array<bigint>(branches).fill(0n))
      baseLayers[1] = new Array<bigint>(branches).fill(1n)
      for (let d = 2; d < 10; d++) {
        const row = baseLayers[d]
        if (row) {
          for (let r = 0; r < branches; r++) {
            row[r] = BigInt((d * 7 + r * 3) % (1 << (d - 1)))
          }
        }
      }
      const baseCaps = layerCapacities(baseLayers, BigInt(branches))
      for (let dMod = 2; dMod < 10; dMod++) {
        for (const rMod of [0, Math.floor(branches / 2), branches - 1]) {
          for (const delta of [1n, 5n, 100n, 100_000n]) {
            const next = baseLayers.map(row => [...row])
            const modRow = next[dMod]
            if (modRow) modRow[rMod] = (modRow[rMod] ?? 0n) + delta
            const nextCaps = layerCapacities(next, BigInt(branches))
            for (let d = 1; d < 10; d++) {
              expect((nextCaps[d] ?? 0n) >= (baseCaps[d] ?? 0n)).toBe(true)
            }
          }
        }
      }
    }
  })

  it('an unseasoned place changes nothing in x until 2 epochs turn', () => {
    const branches = 12
    let cells: Buckets[] = Array.from({ length: branches }, () => ({
      epoch: 0n,
      seasoned: 0n,
      b0: 0n,
      b1: 0n,
      b2: 0n,
      b3: 0n,
    }))
    const snapFrom = (cs: readonly Buckets[]): Snapshot => {
      const layers: bigint[][] = [
        new Array<bigint>(branches).fill(0n),
        new Array<bigint>(branches).fill(1n),
        cs.map(c => c.seasoned),
      ]
      return snapshot(layers, 12n)
    }
    const before = snapFrom(cells)
    expect(before.x).toBe(Q)

    cells = cells.map(c => addFresh(c, 2n))
    expect(snapFrom(cells).x).toBe(before.x)

    cells = cells.map(c => turn(c, 1n))
    expect(snapFrom(cells).x).toBe(before.x)

    cells = cells.map(c => turn(c, 2n))
    expect(snapFrom(cells).x).toBe(2n * Q)
  })

  it('turning 1, 3, 4 and 1,000 epochs at once gives the same as one by one', () => {
    const seeds: readonly Buckets[] = [
      { epoch: 0n, seasoned: 0n, b0: 3n, b1: 5n, b2: 7n, b3: 11n },
      { epoch: 1n, seasoned: 10n, b0: 2n, b1: 4n, b2: 6n, b3: 8n },
      { epoch: 2n, seasoned: 100n, b0: 11n, b1: 13n, b2: 17n, b3: 19n },
      { epoch: 3n, seasoned: 50n, b0: 1n, b1: 0n, b2: 9n, b3: 4n },
      { epoch: 100n, seasoned: MAX_U32 - 5n, b0: 3n, b1: 3n, b2: 3n, b3: 3n },
    ]
    for (const start of seeds) {
      for (const jump of [0n, 1n, 2n, 3n, 4n, 1_000n]) {
        const target = start.epoch + jump
        const direct = turn(start, target)
        let stepped = start
        for (let k = 0n; k < jump; k++) stepped = turnOne(stepped)
        expect(direct).toEqual(stepped)

        const m = maturedBuckets(start.epoch, target)
        const probe = turn(
          { epoch: start.epoch, seasoned: 0n, b0: 1n, b1: 1n, b2: 1n, b3: 1n },
          target,
        )
        expect(m).toEqual({
          b0: probe.b0 === 0n,
          b1: probe.b1 === 0n,
          b2: probe.b2 === 0n,
          b3: probe.b3 === 0n,
        })
        expect(direct.b0).toBe(m.b0 ? 0n : start.b0)
        expect(direct.b1).toBe(m.b1 ? 0n : start.b1)
        expect(direct.b2).toBe(m.b2 ? 0n : start.b2)
        expect(direct.b3).toBe(m.b3 ? 0n : start.b3)
      }
    }
  })

  it('a clock that goes back changes nothing', () => {
    const begun = 1_000_000n
    const epochMs = 2_419_200_000n
    const e5 = epochOf(begun, epochMs, begun + 5n * epochMs + 123n, 0n)
    expect(e5).toBe(5n)
    expect(epochOf(begun, epochMs, begun + 2n * epochMs, e5)).toBe(5n)
    expect(epochOf(begun, epochMs, 0n, e5)).toBe(5n)
    expect(epochOf(begun, 0n, begun + 99n * epochMs, e5)).toBe(5n)

    const b: Buckets = { epoch: 5n, seasoned: 20n, b0: 1n, b1: 2n, b2: 3n, b3: 4n }
    expect(turn(b, 5n)).toEqual(b)
    expect(turn(b, 4n)).toEqual(b)
    expect(turn(b, 0n)).toEqual(b)
    expect(maturedBuckets(5n, 3n)).toEqual({ b0: false, b1: false, b2: false, b3: false })
  })

  it('handles no founder alive, 7 founders, and 64 founders', () => {
    for (const branches of [7, 12, 64]) {
      const layers: bigint[][] = Array.from({ length: 5 }, () => new Array<bigint>(branches).fill(0n))
      layers[2] = new Array<bigint>(branches).fill(2n)
      const snap = snapshot(layers, 0n)
      expect(snap.x).toBe(Q)
      expect(snap.means[1]).toBe(MIN_MEAN)
      const caps = layerCapacities(layers, 0n)
      expect(caps[1]).toBe(0n)
      expect(caps[2]).toBe(0n)
    }

    const emptySnap = snapshot([], 0n)
    expect(emptySnap.x).toBe(Q)

    for (const branches of [7, 64]) {
      const tree = buildBalancedBinary(branches, 5)
      const snap = tree.snap()
      expect(snap.x).toBe(5n * Q)
      const v = tree.nodes.findIndex(n => n.depth === 5)
      expect(excess(6, snap.x, snap.means, tree.ancestorsOf(v), 0n)).toBe(0n)

      const layers: bigint[][] = Array.from({ length: LAYERS }, () => new Array<bigint>(branches).fill(0n))
      layers[1] = new Array<bigint>(branches).fill(1n)
      for (let d = 2; d < LAYERS; d++) {
        const row = layers[d]
        if (row) row[0] = MAX_U32
      }
      const capSnap = snapshot(layers, BigInt(branches))
      if (branches === 7) {
        expect(capSnap.x <= 91_751n && capSnap.x >= 91_700n).toBe(true)
      } else {
        expect(capSnap.x <= 67_651n && capSnap.x >= 67_640n).toBe(true)
      }
    }
  })

  it('sums of all shares equal the bond/deposit for 0..1,000 and at the u128 limit', () => {
    const amounts: bigint[] = []
    for (let i = 0n; i <= 1_000n; i++) amounts.push(i)
    amounts.push(MAX_U128 - 2n, MAX_U128 - 1n, MAX_U128)

    const outcomes: readonly DepositOutcome[] = ['upheld', 'reasonable', 'frivolous', 'expired']
    for (const amt of amounts) {
      const sr = slash(amt, true)
      expect(sr.reporter + sr.pool).toBe(amt)
      expect(sr.reporter <= sr.pool && sr.pool - sr.reporter <= 1n).toBe(true)

      const su = slash(amt, false)
      expect(su).toEqual({ reporter: 0n, pool: amt })

      expect(slashHeld(amt, 'held', true)).toEqual(sr)
      expect(slashHeld(amt, 'back', true)).toEqual({ reporter: 0n, pool: 0n })
      expect(slashHeld(amt, 'slashed', true)).toEqual({ reporter: 0n, pool: 0n })

      expect(slashOtherBond(amt, 'held')).toEqual({ reporter: 0n, pool: amt })
      expect(slashOtherBond(amt, 'back')).toEqual({ reporter: 0n, pool: 0n })
      expect(slashOtherBond(amt, 'slashed')).toEqual({ reporter: 0n, pool: 0n })

      const cp = complicitParentSlash(amt)
      expect(cp.slashed + cp.remaining).toBe(amt)
      expect(cp.slashed <= cp.remaining && cp.remaining - cp.slashed <= 1n).toBe(true)

      for (const outcome of outcomes) {
        const d = deposit(outcome, amt)
        expect(d.challenger + d.challenged + d.pool).toBe(amt)
        if (outcome === 'frivolous') {
          expect(d.challenged <= d.pool && d.pool - d.challenged <= 1n).toBe(true)
        }
      }
    }
  })

  it('enforces place state transitions and every §3.3.1 rule', () => {
    const states: readonly PlaceState[] = ['live', 'dormant', 'lapsed', 'left', 'struck']
    const events: readonly PlaceEvent[] = ['leave', 'struck', 'stays', 'silent', 'lapse', 'answered']
    for (const st of states) {
      for (const hasCase of [false, true]) {
        for (const ev of events) {
          const tr = transitionPlace(st, hasCase, ev)
          if (tr !== null) {
            const before = fills(st)
            const after = fills(tr.nextState)
            const expectedDelta: FillingDelta =
              before && !after ? 'leave' : !before && after ? 'enter' : 'same'
            expect(tr.fillingDelta).toBe(expectedDelta)
            if (ev === 'leave') {
              expect(hasCase).toBe(false)
              expect(st).not.toBe('dormant')
            }
            if (ev === 'lapse') {
              expect(st === 'dormant' || st === 'left').toBe(true)
              expect(tr.nextState).toBe('lapsed')
              expect(tr.bondAction).toBe('forfeit_to_pool')
              expect(tr.silenceAction).toBe('clear')
            }
            if (st === 'left' && ev !== 'answered') {
              expect(fills(tr.nextState)).toBe(false)
            }
          }
        }
      }
      expect(transitionPlace('struck', false, 'answered')).toBeNull()
      expect(transitionPlace(st, true, 'leave')).toBeNull()
    }

    // §3.3.1 Rule 1: `open` follows `'held'` only (unaffected by half-slash or leave)
    expect(bondCountsOpen('held')).toBe(true)
    expect(bondCountsOpen('back')).toBe(false)
    expect(bondCountsOpen('slashed')).toBe(false)
    expect(complicitParentSlash(101n)).toEqual({ slashed: 50n, remaining: 51n })

    // §3.3.1 Rule 2: Lapsed and back again without a bond, re-enters filling, tenured by age
    const lapse = transitionPlace('dormant', false, 'lapse')
    expect(lapse).toEqual({
      nextState: 'lapsed',
      fillingDelta: 'leave',
      bondAction: 'forfeit_to_pool',
      silenceAction: 'clear',
    })
    const back = transitionPlace('lapsed', false, 'answered')
    expect(back).toEqual({
      nextState: 'live',
      fillingDelta: 'enter',
      bondAction: 'keep',
      silenceAction: 'clear',
    })
    expect(bondCountsOpen('slashed')).toBe(false)
    expect(isCounted('live', 0n, 1n, false, false, 0n)).toBe(true)
    expect(isTenured('live', 0n, 12n, false, 'slashed', false, 0n)).toBe(false)
    expect(isTenured('live', 0n, 13n, false, 'slashed', false, 0n)).toBe(true)

    // §3.3.1 Rule 3: Leave keeps bond held; Left can be challenged iff bond held; Left -> Struck
    expect(transitionPlace('live', false, 'leave')).toEqual({
      nextState: 'left',
      fillingDelta: 'leave',
      bondAction: 'keep',
      silenceAction: 'keep',
    })
    expect(canChallenge('left', 'held', false)).toBe(true)
    expect(canChallenge('left', 'held', true)).toBe(false)
    expect(canChallenge('left', 'back', false)).toBe(false)
    expect(canChallenge('left', 'slashed', false)).toBe(false)
    expect(canChallenge('struck', 'held', false)).toBe(false)
    expect(transitionPlace('left', true, 'struck')).toEqual({
      nextState: 'struck',
      fillingDelta: 'same',
      bondAction: 'slash',
      silenceAction: 'clear',
    })

    // §3.3.1 Rule 4: One place for life; `return` shifts age & held bond by time away, keeps penalties,
    // counts from next epoch; bond ending while left -> lapsed (`return` refused); lapsed + leave stays lapsed (`return` refused);
    // `answered` and `rekey` bring Left back to Live; `stays` keeps Left.
    const rr = returnPlace('left', false, null, 5n, 2n, 'held', 3n, BARRED_FOREVER, 20n, 10n)
    expect(rr).toEqual({
      nextState: 'live',
      fillingDelta: 'enter',
      epoch: 7n,
      bondEpoch: 8n,
      barredUntil: BARRED_FOREVER,
      penalizedUntil: 20n,
    })
    const rr2 = returnPlace('left', false, null, 4n, 0n, 'back', 0n, 0n, 0n, 9n)
    expect(rr2).toEqual({
      nextState: 'live',
      fillingDelta: 'enter',
      epoch: 5n,
      bondEpoch: 0n,
      barredUntil: 10n,
      penalizedUntil: 10n,
    })
    expect(isCounted('live', 5n, 9n, false, false, 10n)).toBe(false)
    expect(isCounted('live', 5n, 10n, false, false, 10n)).toBe(true)
    expect(canVouch('live', 5n, 9n, false, false, false, 10n)).toBe(false)
    expect(canVouch('live', 5n, 10n, false, false, false, 10n)).toBe(true)
    expect(returnPlace('left', true, null, 4n, 0n, 'held', 0n, 0n, 0n, 9n)).toBeNull()
    expect(returnPlace('left', false, 6n, 4n, 0n, 'held', 0n, 0n, 0n, 9n)).toBeNull()

    const afterPayback = stateAfterBondEnd('left')
    expect(afterPayback).toBe('lapsed')
    expect(returnPlace(afterPayback, false, null, 4n, 0n, 'back', 0n, 0n, 0n, 15n)).toBeNull()
    expect(stateAfterBondEnd('live')).toBe('live')

    const lapsedLeave = transitionPlace('lapsed', false, 'leave')
    expect(lapsedLeave).toEqual({
      nextState: 'lapsed',
      fillingDelta: 'same',
      bondAction: 'keep',
      silenceAction: 'keep',
    })
    expect(returnPlace('lapsed', false, null, null, 0n, 'slashed', 0n, 0n, 0n, 20n)).toBeNull()

    expect(transitionPlace('left', true, 'answered')).toEqual({
      nextState: 'live',
      fillingDelta: 'enter',
      bondAction: 'keep',
      silenceAction: 'clear',
    })
    expect(canRekey('left')).toBe(true)
    expect(canRekey('struck')).toBe(false)
    expect(canRekey('live')).toBe(true)
    expect(canRekey('dormant')).toBe(true)
    expect(canRekey('lapsed')).toBe(true)
    const leftStays = transitionPlace('left', true, 'stays')
    expect(leftStays).toEqual({
      nextState: 'left',
      fillingDelta: 'same',
      bondAction: 'keep',
      silenceAction: 'clear',
    })

    // §3.3.1 Rule 5: Leaving while dormant refused; Left -> Silent -> Lapse sends bond to pool & becomes Lapsed
    expect(transitionPlace('dormant', false, 'leave')).toBeNull()
    expect(transitionPlace('dormant', true, 'leave')).toBeNull()
    const leftSilent = transitionPlace('left', true, 'silent')
    expect(leftSilent).toEqual({
      nextState: 'left',
      fillingDelta: 'same',
      bondAction: 'keep',
      silenceAction: 'start_if_unset',
    })
    const s10 = applySilence(null, 'start_if_unset', 10n)
    expect(s10).toBe(10n)
    expect(applySilence(s10, 'start_if_unset', 15n)).toBe(10n)
    expect(bondReleasable('held', 0n, 100n, false, s10)).toBe(false)
    expect(silenceLapsed(s10, 22n)).toBe(false)
    expect(silenceLapsed(s10, 23n)).toBe(true)
    const leftLapse = transitionPlace('left', false, 'lapse')
    expect(leftLapse).toEqual({
      nextState: 'lapsed',
      fillingDelta: 'same',
      bondAction: 'forfeit_to_pool',
      silenceAction: 'clear',
    })
    expect(applySilence(s10, 'clear', 23n)).toBeNull()
    expect(returnPlace('lapsed', false, null, null, 0n, 'slashed', 0n, 0n, 0n, 25n)).toBeNull()
    expect(bondReleasable('held', 0n, 13n, false, applySilence(s10, 'clear', 12n))).toBe(true)

    // §3.2 exact payment `admissionBond` & §6.4 `founderOfferOpen`
    expect(admissionBond(1_000n, 2_999n)).toBeNull()
    expect(admissionBond(1_000n, 3_000n)).toBe(2_000n)
    expect(admissionBond(1_000n, 3_500n)).toBe(2_500n)
    expect(founderOfferOpen(2n, 0n)).toBe(true)
    expect(founderOfferOpen(2n, 1n)).toBe(true)
    expect(founderOfferOpen(2n, 2n)).toBe(false)

    // §3.3.1 Rules 6–7 & §3.3: Struck fake's bonds for others go to pool; never paid back to struck/complicit
    expect(struckEffects()).toEqual({
      slashOwnBond: true,
      slashPostedBondsToPool: true,
      orphanChildren: true,
    })
    expect(childBondToPool('struck', false)).toBe(true)
    expect(childBondToPool('live', true)).toBe(true)
    expect(childBondToPool('live', false)).toBe(false)
    expect(childBondToPool('left', false)).toBe(false)

    // §1.4 & §3.2: Adopter's bond matures 13 epochs after `bondEpoch` (adoption), not `admittedEpoch`
    expect(bondReleasable('held', 10n, 22n, false, null)).toBe(false)
    expect(bondReleasable('held', 10n, 23n, false, null)).toBe(true)
    expect(bondReleasable('held', 10n, 23n, true, null)).toBe(false)
    expect(bondReleasable('back', 10n, 23n, false, null)).toBe(false)
    expect(bondReleasable('held', 10n, 15n, false, null)).toBe(false)

    // §1.2: Opening founder tenured at epoch 0; governance-added founder only after 13 epochs
    expect(isSeasoned(0n, 0n, true)).toBe(true)
    expect(isCounted('live', 0n, 0n, true, false, 0n)).toBe(true)
    expect(isTenured('live', 0n, 0n, true, 'back', false, 0n)).toBe(true)
    expect(isSeasoned(5n, 5n, true)).toBe(true)
    expect(isCounted('live', 5n, 5n, true, false, 0n)).toBe(true)
    expect(isTenured('live', 5n, 5n, false, 'back', false, 0n)).toBe(false)
    expect(isTenured('live', 5n, 17n, false, 'back', false, 0n)).toBe(false)
    expect(isTenured('live', 5n, 18n, false, 'back', false, 0n)).toBe(true)

    // Ordinary eligibility & voucher penalties
    expect(isSeasoned(5n, 6n, false)).toBe(false)
    expect(isSeasoned(5n, 7n, false)).toBe(true)
    expect(isCounted('live', 5n, 5n, false, false, 0n)).toBe(false)
    expect(isCounted('live', 5n, 6n, false, false, 0n)).toBe(true)
    expect(isCounted('live', 5n, 6n, false, true, 0n)).toBe(false)
    expect(isCounted('dormant', 5n, 6n, false, false, 0n)).toBe(false)

    expect(canVouch('live', 0n, 2n, false, false, false, 0n)).toBe(true)
    expect(canVouch('live', 0n, 2n, false, true, false, 0n)).toBe(false)
    expect(canVouch('live', 0n, 2n, false, false, true, 0n)).toBe(false)
    expect(canVouch('live', 0n, 2n, false, false, false, 3n)).toBe(false)
    expect(canVouch('live', 0n, MAX_U32, true, false, false, BARRED_FOREVER)).toBe(false)

    expect(isTenured('live', 10n, 23n, false, 'held', false, 0n)).toBe(false)
    expect(isTenured('live', 10n, 23n, false, 'back', false, 0n)).toBe(true)

    expect(voucherPenalty('fair', 10n, 0n, 0n)).toEqual({
      slashThisBond: true,
      slashAllOpenBonds: false,
      inspectOpenChildren: false,
      barredUntil: 0n,
      outOfSetsUntil: 0n,
      penalizeParentVoucher: false,
      orphanChildren: false,
    })
    expect(voucherPenalty('careless', 10n, 0n, 0n).barredUntil).toBe(16n)
    const complicit = voucherPenalty('complicit', 10n, 0n, 0n)
    expect(complicit.barredUntil).toBe(BARRED_FOREVER)
    expect(complicit.outOfSetsUntil).toBe(23n)
    expect(complicit.slashAllOpenBonds).toBe(true)
    expect(complicit.penalizeParentVoucher).toBe(true)
    expect(complicit.orphanChildren).toBe(true)
    expect(doubleEarlierPenalty(10n, 0n, 0n)).toEqual({ barredUntil: 23n, outOfSetsUntil: 23n })
  })
})
