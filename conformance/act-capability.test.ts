import { afterEach, describe, expect, it } from 'vitest'
import { asLean, kernelRows, leanRows, named, reducerRows } from './ledger-fixtures.js'
import { actScenarios } from './ledger-scenarios.js'

/**
 * Delegated acts: an escrow's arbiter lets someone else release it with an `ActCap`, which names a
 * scope and may name the object, the agreement, a total and further holders. Each scenario differs from
 * one that is accepted in one thing, and gives the same outcome, code, stage, statement fuel, effects
 * and tables root in the kernel with either evaluator, in the reducer and in Lean.
 */
const scenarios = actScenarios()

// These tests compute without a pause; vitest's worker answers its host only when the event loop turns
afterEach(() => new Promise<void>(done => { setImmediate(done) }))

describe('act capabilities: Lean oracle, kernel (reference and wasm CRL), reducer', () => {
  it.each(scenarios.map(s => [s.name, s] as const))('%s', (_name, s) => {
    const rows = kernelRows(s), brief = rows.map(({ code, root }) => ({ code, root }))
    expect(named(s, rows.map(({ code }) => ({ code })))).toEqual(named(s, s.steps.map(x => ({ code: x.expected }))))
    expect(named(s, kernelRows(s, 'wasm'))).toEqual(named(s, rows))
    for (const predicates of ['reference', 'wasm'] as const) expect(named(s, reducerRows(s, predicates)), predicates).toEqual(named(s, brief))
    expect(named(s, leanRows([s])[0]!)).toEqual(named(s, rows.map(asLean)))
  })

  it('a refused act changes nothing, and an accepted release names the escrow it settled', () => {
    for (const s of scenarios) {
      const rows = kernelRows(s)
      rows.forEach((row, i) => {
        if (i > 0 && row.code !== 'accepted') expect(named(s, rows)[i]).toMatchObject({ root: rows[i - 1]!.root, effects: [] })
        if (/^released/.test(s.steps[i]!.name)) expect(row).toMatchObject({ code: 'accepted', effects: [{ topic: 'ledger.consumed' }] })
      })
    }
  })
})
