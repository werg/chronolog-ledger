import { expect, it } from 'vitest'
import { leanRequest, named, type Scenario } from './ledger-fixtures.js'
import { generated, vectors } from './ledger-scenarios.js'
import { metered, native } from './rust-oracle.js'

/**
 * The rules in Rust decide the same natively and as the module a replica runs, metered and without SIMD.
 * That they decide as Lean does is checked wherever a suite asks the Lean oracle (`oracle` in
 * `ledger-fixtures.ts`), on every scenario of `transition-parity.test.ts` among them.
 */
it.each([['every vector', vectors], ['generated transitions', () => Array.from({ length: 8 }, (_, i) => generated(i, 25))]] as [string, () => Scenario[]][])(
  'decides alike natively and in the sandbox: %s', async (_, make) => {
    const scenarios = make(), lines = scenarios.map(leanRequest), expected = native('run', lines), sandbox = await metered()
    scenarios.forEach((s, i) => {
      const { answer, fuel } = sandbox.ask('run', lines[i]!)
      expect(fuel).toBeGreaterThan(0)
      expect(named(s, answer as object[])).toEqual(named(s, JSON.parse(expected[i]!) as object[]))
    })
  }, 240_000)
it('gives a request it cannot read no answer', async () => {
  expect((await metered()).ask('run', new Uint8Array([0xa0])).answer).toBe(null)
})
