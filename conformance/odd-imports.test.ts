import { expect, it } from 'vitest'
import { leanRows } from './ledger-fixtures.js'
import { oddImports } from './odd-imports.js'

/** `ODD_IMPORTS=1000:500` starts at another seed and makes more. */
const [first, count] = (process.env.ODD_IMPORTS ?? '1:120').split(':').map(Number) as [number, number]
const seen: Record<string, number> = {}

// A few to a test: a worker that computes for a minute without a pause fails its run. `leanRows` fails where Lean and Rust differ
it.each(Array.from({ length: Math.ceil(count / 40) }, (_, i) => first + i * 40))('decides alike what no ledger would show another, from seed %i', from => {
  const scenarios = Array.from({ length: Math.min(40, first + count - from) }, (_, i) => oddImports(from + i))
  for (const { code } of leanRows(scenarios).flat()) seen[code] = (seen[code] ?? 0) + 1
}, 240_000)
it('meets with every kind of outcome', () => {
  console.info('odd imports', JSON.stringify(seen))
  for (const code of ['accepted', 'codec:invalid_cbor@0', 'bounds:exceeded@5', 'import:not_in_state@3']) expect(seen[code], code).toBeGreaterThan(count / 100)
})
