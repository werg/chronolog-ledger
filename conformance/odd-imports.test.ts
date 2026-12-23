import { expect, it } from 'vitest'
import { asLean, kernelRows, leanRequest, leanRows, named, reducerRows } from './ledger-fixtures.js'
import { oddImports } from './odd-imports.js'
import { metered } from './rust-oracle.js'

/** `ODD_IMPORTS=1000:500` starts at another seed and makes more. */
const [first, count] = (process.env.ODD_IMPORTS ?? '1:120').split(':').map(Number) as [number, number]
const seen: Record<string, number> = {}

// A few to a test: a worker that computes for a minute without a pause fails its run
it.each(Array.from({ length: Math.ceil(count / 40) }, (_, i) => first + i * 40))('decides alike what no ledger would show another, from seed %i', async from => {
  const scenarios = await Promise.all(Array.from({ length: Math.min(40, first + count - from) }, (_, i) => oddImports(from + i)))
  const lean = leanRows(scenarios), sandbox = await metered()
  for (const [i, s] of scenarios.entries()) {
    const rows = kernelRows(s), brief = named(s, rows.map(({ code, root }) => ({ code, root })))
    expect(named(s, lean[i]!)).toEqual(named(s, rows.map(asLean)))
    expect(named(s, reducerRows(s, 'wasm'))).toEqual(brief)
    expect((sandbox.ask('run', leanRequest(s)).answer as { fuel: number }[]).map(r => BigInt(r.fuel))).toEqual(rows.map(r => r.fuel))
    for (const { code } of rows) seen[code] = (seen[code] ?? 0) + 1
    await new Promise<void>(done => { setImmediate(done) })
  }
}, 240_000)
it('meets with every kind of outcome', () => {
  console.info('odd imports', JSON.stringify(seen))
  for (const code of ['accepted', 'codec:invalid_cbor@0', 'bounds:exceeded@5', 'import:not_in_state@3']) expect(seen[code], code).toBeGreaterThan(count / 100)
})
