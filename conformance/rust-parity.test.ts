import { afterEach, expect, it } from 'vitest'
import { fromHex, toHex } from '@chronolog-ledger/core'
import { named, rustRows, type Scenario } from './ledger-fixtures.js'
import { generated, vectors } from './ledger-scenarios.js'
import { generatedDeals, rowVectors } from './row-scenarios.js'
import { shownSteps } from './shown-steps.js'
import { inModule, Program, shownTo, transcript } from './rust-oracle.js'

/**
 * The program a replica runs is a WebAssembly module, and what is compared with Lean is the same Rust built for this
 * machine. So both get the same messages here, and every answer has to be the same to the byte: what the module asks
 * for, the outcomes, the roots and the new nodes. Whoever is shown a step, accepted or not, comes to the same outcome and
 * the same count from its evidence alone. That the rules decide as Lean does is checked wherever a suite asks
 * for `leanRows`.
 */
const cases: [string, () => Scenario[]][] = [['every vector', () => [...vectors(), ...rowVectors(), ...shownSteps()]], ['generated transitions', () => Array.from({ length: 8 }, (_, i) => generated(i, 25))],
  ['generated deals', () => Array.from({ length: 8 }, (_, i) => generatedDeals(i, 40))]]

// These tests compute without a pause; vitest's worker answers its host only when the event loop turns
const pause = () => new Promise<void>(done => { setImmediate(done) })
afterEach(pause)

it.each(cases)('answers every message alike natively and as a module: %s', async (_, make) => {
  // The program knows no authority beside the ledger's own config, and is never told of a time before the last one
  const scenarios = make().filter(s => s.steps.every(({ time, binding: b }, i) => b.cut === 0n && !b.revoked.length && !b.caps.length && time >= (s.steps[i - 1]?.time ?? 0n)))
  let messages = 0, judged = 0, steps = 0
  for (const s of scenarios) {
    const talk = transcript(s.request()).flat(), program = new Program()
    expect(talk.length, s.name).toBeGreaterThan(0)
    talk.forEach(([message, answer], i) => { expect(toHex(program.call(fromHex(message))), `${s.name}: message ${i}`).toBe(answer) })
    messages += talk.length
    const shown = shownTo(s.request())
    shown.flat().forEach(([message, answer], i) => { expect(toHex(program.call(fromHex(message))), `${s.name}: shown, message ${i}`).toBe(answer) })
    judged += shown.filter(t => t.length).length
    steps += s.steps.length
    await pause()
  }
  expect(messages).toBeGreaterThan(100)
  // All but what brings evidence, cannot be read or is larger than anybody would run for others
  expect(judged / steps).toBeGreaterThan(0.9)
}, 240_000)

it.each(cases)('decides alike natively and as a module: %s', async (_, make) => {
  const scenarios = make(), expected = rustRows(scenarios)
  for (const [i, s] of scenarios.entries()) {
    expect(named(s, expected[i]!.map(({ code }, j) => ({ code: s.steps[j]!.expected === null ? null : code })))).toEqual(named(s, s.steps.map(x => ({ code: x.expected }))))
    const rows = inModule('run', s.request()) as { code: string; stage: number; root: string }[]
    expect(named(s, rows.map(({ code, stage, root }) => ({ code: code === 'accepted' ? code : `${code}@${stage}`, root })))).toEqual(named(s, expected[i]!.map(({ code, root }) => ({ code, root }))))
    await pause()
  }
}, 240_000)

it('gives a request it cannot read no answer', () => {
  expect(inModule('run', new Uint8Array([0xa0]))).toBe(null)
})
