import { readFileSync, writeFileSync } from 'node:fs'
import { expect, it } from 'vitest'
import { rustRows } from './ledger-fixtures.js'
import { imports, vectors } from './ledger-scenarios.js'
import { rowVectors } from './row-scenarios.js'

/**
 * The root of the ledger's state after each step of every vector, as recorded. Others hold such roots signed, and rely on what they show. So one that changes
 * must be meant: `RECORD=1 npx vitest run conformance/state-roots.test.ts` writes them anew. The certificates of `imports` are not among them, as they go.
 */
const file = new URL('./vectors/ledger-roots-v1.json', import.meta.url)

it('comes to the recorded root after every step', () => {
  const scenarios = [...vectors(), ...rowVectors()].filter(s => s.name !== imports().name), rows = rustRows(scenarios)
  const roots: Record<string, string[]> = {}
  for (const [i, { name }] of scenarios.entries()) {
    expect(roots, 'two scenarios of one name').not.toHaveProperty([name])
    roots[name] = rows[i]!.map(({ root }) => root)
  }
  if (process.env.RECORD) writeFileSync(file, JSON.stringify(roots, null, 1) + '\n')
  expect(roots).toEqual(JSON.parse(readFileSync(file, 'utf8')))
  expect(new Set(Object.values(roots).flat()).size).toBeGreaterThan(100)
}, 120_000)
