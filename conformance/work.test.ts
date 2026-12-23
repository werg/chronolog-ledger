import { readFileSync } from 'node:fs'
import { expect, it } from 'vitest'
import { toHex } from '@chronolog-ledger/core'
import { instrumentWasmModule, WASM_FUEL_GLOBAL_EXPORT } from '@chronolog/peer-session/kernel'
import { badTransactions, brim } from './bad-transactions.js'
import { asLean, kernelRows, leanRequest, leanRows, named, rustRows, type Scenario } from './ledger-fixtures.js'
import { vectors } from './ledger-scenarios.js'
import { MODULE } from './rust-oracle.js'

/**
 * What a transition takes the rules' module, in the instructions Chronolog's meter counts, for each unit it
 * counts itself (Spec 03 §2.2). A replica that judges a batch stops one that takes more than `GUARD` a unit,
 * and judges it again by itself with twice that. So two things must hold, and hold with room to spare:
 *
 * - nothing takes a fourth of the guard, or somebody could make replicas judge everything twice;
 * - nothing takes twice as much alone as in company, or one replica could refuse what another accepted.
 */
const GUARD = 2_000, ROOM = 4
/** Memory that judging one transition may add. */
const GROWS = 16 << 20

const module = new WebAssembly.Module(instrumentWasmModule(new Uint8Array(readFileSync(MODULE))).bytes as BufferSource)
type Exports = { memory: WebAssembly.Memory } & Record<string, WebAssembly.Global & ((...x: number[]) => number | bigint)>
interface Taken { name: string; bound: number; asked: number; fuel: number; used: number; grew: number }
const MOST = 1n << 60n
const instance = () => new WebAssembly.Instance(module).exports as unknown as Exports
/** Judge each step of a scenario; signatures are checked by the host and not counted. */
function judge(e: Exports, s: Scenario): Taken[] {
  const meter = e[WASM_FUEL_GLOBAL_EXPORT]!, line = new TextEncoder().encode(toHex(leanRequest(s)))
  const metered = (f: () => number | bigint) => { meter.value = MOST; const x = f(); return [Number(MOST - (meter.value as bigint)), Number(x ?? 0)] as const }
  meter.value = MOST
  // First the room, since memory that grows is another buffer
  const at = (e.alloc!(line.length) as number) >>> 0
  new Uint8Array(e.memory.buffer, at, line.length).set(line)
  if (!e.work_open!()) throw new Error('no request: ' + s.name)
  const out: Taken[] = []
  for (let i = 0; e.work_ready!(); i++) {
    const [asked, bound] = metered(() => e.work_bound!()), before = e.memory.buffer.byteLength, [used] = metered(() => e.work_judge!())
    out.push({ name: s.steps.length > 1 ? s.name + ': ' + s.steps[i]!.name : s.name, bound, asked, fuel: Number(e.work_fuel!()), used, grew: e.memory.buffer.byteLength - before })
    meter.value = MOST
  }
  return out
}
const per = (n: number, of: number) => Math.round(n / of)

it('takes no more for what it counts than the guard leaves room for', { timeout: 600_000 }, async () => {
  const bad = badTransactions(), together = instance(), all: (Taken & { alone: number })[] = []
  for (const s of [...bad, ...vectors()]) {
    const company = judge(together, s), alone = judge(instance(), s)
    company.forEach((x, i) => all.push({ ...x, alone: alone[i]!.used }))
    await new Promise<void>(done => { setImmediate(done) })
  }
  const worst = all.sort((a, b) => b.used / b.fuel - a.used / a.fuel)
  console.info(['instructions a unit, instructions, units', ...worst.slice(0, 40).map(x => `${String(per(x.used, x.fuel)).padStart(5)} ${String(x.used).padStart(11)} ${String(x.fuel).padStart(8)}  ${x.name}`)].join('\n'))
  for (const x of all) {
    expect(x.used * ROOM, x.name).toBeLessThanOrEqual(GUARD * x.fuel)
    expect(x.alone, x.name + ', alone').toBeLessThanOrEqual(x.used * 2)
    expect(x.used, x.name + ', in company').toBeLessThanOrEqual(x.alone * 2)
    expect(x.grew, x.name).toBeLessThanOrEqual(GROWS)
  }
  // Whoever orders asks for the bound of anything, before anybody checked it
  const dearest = all.sort((a, b) => b.asked / b.bound - a.asked / a.bound)[0]!
  console.info('the bound takes at most', per(dearest.asked, dearest.bound), 'a unit:', dearest.name)
  for (const x of all) {
    expect(x.fuel, x.name).toBeLessThanOrEqual(x.bound)
    expect(x.asked * ROOM, x.name + ', the bound').toBeLessThanOrEqual(GUARD * x.bound)
  }
})

it('decides them alike in the kernel, in Lean and in Rust', { timeout: 600_000 }, async () => {
  // Lean takes "this finding holds" as given, and its oracle says that none does (Spec 07 §11.1). So one that is
  // shown is compared between the kernel and Rust alone
  let stood = 0
  // Between any two of them the worker answers, or the runner takes it for dead after a minute
  const pause = () => new Promise<void>(done => { setImmediate(done) }), took: [number, string][] = []
  for (const s of badTransactions(2)) {
    const began = performance.now(), rows = kernelRows(s), stands = rows.some((r, i) => r.code === 'accepted' && s.steps[i]!.evidence.length > 0)
    if (stands) stood++
    const kernel = performance.now()
    await pause()
    expect(named(s, (stands ? rustRows : leanRows)([s])[0]!)).toEqual(named(s, rows.map(asLean)))
    took.push([kernel - began, 'kernel, ' + s.name], [performance.now() - kernel, 'Lean and Rust, ' + s.name])
    await pause()
  }
  console.info('longest without a pause, ms:', took.sort(([a], [b]) => b - a).slice(0, 4))
  expect(stood).toBe(1)
})

it('decides alike what counts exactly the most there may be, one step less and one more', { timeout: 600_000 }, () => {
  const all = brim(), rows = all.flatMap(s => kernelRows(s))
  expect(rows.map(r => [r.code, r.fuel])).toEqual([['accepted', 4_000_000n], ['predicate:fuel_exhausted@5', 3_999_999n], ['bounds:exceeded@1', expect.any(BigInt)]])
  expect(leanRows(all)).toEqual(all.map(s => kernelRows(s).map(asLean)))
})
