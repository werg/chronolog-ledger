import { expect, it } from 'vitest'
import { named, rustRows, type Scenario } from './ledger-fixtures.js'
import { fees, generatedFees } from './fee-scenarios.js'
import { generated, vectors } from './ledger-scenarios.js'
import { generatedDeals, rowVectors } from './row-scenarios.js'
import { alike, inModule } from './rust-oracle.js'
import { turn } from './turn.js'

/**
 * The program a replica runs is a WebAssembly module, and what is compared with Lean is the same Rust built for this
 * machine. So both get the same messages here, and every answer has to be the same to the byte: what the module asks
 * for, the outcomes, the roots and the new nodes. Whoever is shown a step, accepted or not, comes to the same outcome and
 * the same count from its evidence alone. That the rules decide as Lean does is checked wherever a suite asks
 * for `leanRows`.
 */
const cases: [string, () => Scenario[]][] = [['every vector', () => [...vectors(), ...rowVectors(), ...fees()]], ['generated transitions', () => Array.from({ length: 8 }, (_, i) => generated(i, 25))],
  ['generated entries that pay', () => Array.from({ length: 8 }, (_, i) => generatedFees(i, 25))], ['generated deals', () => Array.from({ length: 8 }, (_, i) => generatedDeals(i, 40))]]

it.each(cases)('answers every message alike natively and as a module: %s', async (_, make) => {
  // The program is never told of a time before the last one
  const scenarios = make().filter(s => s.steps.every(({ time }, i) => time >= (s.steps[i - 1]?.time ?? 0n)))
  let messages = 0, judged = 0, steps = 0
  for (const s of scenarios) {
    const did = alike(s.request())
    expect(did.messages, s.name).toBeGreaterThan(0)
    messages += did.messages
    judged += did.judged
    // A ledger that takes fees shows nobody its steps
    steps += s.binding.fees ? 0 : s.steps.length
    await turn()
  }
  expect(messages).toBeGreaterThan(100)
  // All but what brings evidence, cannot be read or is larger than anybody would run for others
  if (steps > 0) expect(judged / steps).toBeGreaterThan(0.9)
}, 240_000)

it.each(cases)('decides alike natively and as a module: %s', async (_, make) => {
  const scenarios = make(), expected = rustRows(scenarios)
  for (const [i, s] of scenarios.entries()) {
    expect(named(s, expected[i]!.map(({ code }, j) => ({ code: s.steps[j]!.expected === null ? null : code })))).toEqual(named(s, s.steps.map(x => ({ code: x.expected }))))
    const rows = inModule('run', s.request()) as { code: string; stage: number; root: string }[]
    expect(named(s, rows.map(({ code, stage, root }) => ({ code: code === 'accepted' ? code : `${code}@${stage}`, root })))).toEqual(named(s, expected[i]!.map(({ code, root }) => ({ code, root }))))
    await turn()
  }
}, 240_000)

it('gives a request it cannot read no answer', () => {
  expect(inModule('run', new Uint8Array([0xa0]))).toBe(null)
})
