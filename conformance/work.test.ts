import { readFileSync } from 'node:fs'
import { expect, it } from 'vitest'
import { fromHex, toHex } from '@chronolog-ledger/core'
import { put, taken, type Exports } from '@chronolog-ledger/ledger-program/wasm'
import { instrumentWasmModule, WASM_FUEL_GLOBAL_EXPORT } from '@chronolog/peer-session/kernel'
import { badTransactions, brim } from './bad-transactions.js'
import { rustRows, type Scenario } from './ledger-fixtures.js'
import { vectors } from './ledger-scenarios.js'
import { inCompany, MODULE, transcript } from './rust-oracle.js'
import { shownCommittee, shownToHome } from './shown-steps.js'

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
interface Taken { name: string; bound: number; room: number; asked: number; fuel: number; used: number; grew: number }
const MOST = 1n << 60n
/** One instance of the program, and what each message takes it. */
class Metered {
  private readonly e = new WebAssembly.Instance(module).exports as unknown as Exports & { [WASM_FUEL_GLOBAL_EXPORT]: WebAssembly.Global }
  get size(): number { return this.e.memory.buffer.byteLength }
  call(message: Uint8Array): { answer: Uint8Array; used: number } {
    const meter = this.e[WASM_FUEL_GLOBAL_EXPORT]
    // What a host does itself, putting bytes in and taking them out, is not counted
    meter.value = MOST
    const at = put(this.e, message)
    meter.value = MOST
    const said = this.e.call!(at, message.length), used = Number(MOST - (meter.value as bigint))
    meter.value = MOST
    return { answer: taken(this.e, said), used }
  }
}
/** The most a fact may count, and the memory it may take, from the answer to `bound` about it alone. The program writes its messages in an order of their own, so it is found and not decoded. */
function mostOf(answer: Uint8Array): { bound: number; room: number } {
  const number = '(?:([01].)|1[89ab]((?:..){1,8}?))'
  const said = new RegExp(`646675656c${number}64726f6f6d${number}64757365`).exec(toHex(answer))
  if (!said) throw new Error('no bound: ' + toHex(answer))
  return { bound: parseInt(said[1] ?? said[2]!, 16), room: parseInt(said[3] ?? said[4]!, 16) }
}
/** All that the program says in judging each step, with the parts of the tree that a host brings it. The host itself checks signatures, which is not counted. */
function judge(e: Metered, s: Scenario, talks = transcript(s.request())): Taken[] {
  const rows = rustRows([s])[0]!
  return talks.map((talk, i) => {
    const step = s.steps[i]!, before = e.size, all = talk.map(([message, answer]) => {
      const x = e.call(fromHex(message))
      if (toHex(x.answer) !== answer) throw new Error(`${s.name}: ${step.name}: another answer`)
      return x
    })
    return { name: s.steps.length > 1 ? s.name + ': ' + step.name : s.name, ...mostOf(all[0]!.answer), asked: all[0]!.used, fuel: Number(rows[i]!.fuel),
      used: all.slice(1).reduce((n, x) => n + x.used, 0), grew: e.size - before }
  })
}
const per = (n: number, of: number) => Math.round(n / of)

it('takes no more for what it counts than the guard leaves room for', { timeout: 600_000 }, async () => {
  const bad = badTransactions(), homes = [...shownToHome(bad), ...shownCommittee()]
  // What a home pays for being shown a step or a refusal: the dearest there are, and the largest that fits
  expect(homes.length).toBeGreaterThan(bad.length / 2)
  const scenarios = [...bad, ...homes, ...vectors()], all: (Taken & { alone: number })[] = []
  for (let at = 0; at < scenarios.length; at += 8) {
    const some = scenarios.slice(at, at + 8), together = new Metered(), talks = inCompany(some.map(s => s.request()))
    for (const [i, s] of some.entries()) {
      const company = judge(together, s, talks[i]!), alone = judge(new Metered(), s)
      company.forEach((x, j) => all.push({ ...x, alone: alone[j]!.used }))
      await new Promise<void>(done => { setImmediate(done) })
    }
  }
  const worst = all.sort((a, b) => b.used / b.fuel - a.used / a.fuel)
  console.info(['instructions a unit, instructions, units', ...worst.slice(0, 40).map(x => `${String(per(x.used, x.fuel)).padStart(5)} ${String(x.used).padStart(11)} ${String(x.fuel).padStart(8)}  ${x.name}`)].join('\n'))
  for (const x of all) {
    expect(x.used * ROOM, x.name).toBeLessThanOrEqual(GUARD * x.fuel)
    expect(x.alone, x.name + ', alone').toBeLessThanOrEqual(x.used * 2)
    expect(x.used, x.name + ', in company').toBeLessThanOrEqual(x.alone * 2)
    expect(x.grew, x.name).toBeLessThanOrEqual(GROWS)
    expect(x.room, x.name).toBeGreaterThanOrEqual(GROWS)
  }
  // Whoever orders asks for the bound of anything, before anybody checked it
  const dearest = all.sort((a, b) => b.asked / b.bound - a.asked / a.bound)[0]!
  console.info('the bound takes at most', per(dearest.asked, dearest.bound), 'a unit:', dearest.name)
  for (const x of all) {
    expect(x.fuel, x.name).toBeLessThanOrEqual(x.bound)
    expect(x.asked * ROOM, x.name + ', the bound').toBeLessThanOrEqual(GUARD * x.bound)
  }
})

it('counts to the unit where the most there may be ends', { timeout: 600_000 }, () => {
  expect(rustRows(brim()).flat().map(r => [r.code, r.fuel])).toEqual([['accepted', 4_000_000n], ['predicate:fuel_exhausted@5', 3_999_999n], ['bounds:exceeded@1', expect.any(BigInt)]])
})
