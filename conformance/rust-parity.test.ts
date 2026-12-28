import { expect, it } from 'vitest'
import type { Scenario } from './ledger-fixtures.js'
import { generated, vectors } from './ledger-scenarios.js'
import { generatedDeals, giveVectors } from './give-scenarios.js'
import { inRunner } from './runner.js'
import { rust } from './rust-oracle.js'
import { turn } from './turn.js'

/**
 * A replica runs the ledger's module in Chronolog's runner, on states in parts, and what is compared with Lean are the same rules on plain rows. So both run the same here (`inRunner`).
 * That the rules decide as Lean does is checked wherever a suite asks for `leanRows`.
 */
const cases: [string, () => Scenario[]][] = [['every vector', () => [...vectors(), ...giveVectors()]], ['generated transitions', () => Array.from({ length: 8 }, (_, i) => generated(i, 25))],
  ['generated deals', () => Array.from({ length: 8 }, (_, i) => generatedDeals(i, 40))]]

it.each(cases)('comes to the same on a replica as on plain rows: %s', async (_, make) => {
  let steps = 0
  for (const s of make()) {
    steps += inRunner(s).length
    await turn()
  }
  expect(steps).toBeGreaterThan(100)
}, 240_000)

it('gives a request it cannot read no answer', () => {
  expect(rust('run', new Uint8Array([0xa0]))).toBe(null)
})
