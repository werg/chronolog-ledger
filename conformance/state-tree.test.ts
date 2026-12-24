/**
 * The state tree in Lean (`formal/lean/ChronologLedger/StateTree.lean`) against Chronolog's own vectors: roots, proofs in
 * the same bytes, changes on the whole tree and through a witness, private states, the keys of an edit and whether they
 * cover it, and what must be refused.
 * `vectors/state-tree-v1.json` is Chronolog's `packages/state-tree/vectors/tree-v1.json`.
 */
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { expect, it } from 'vitest'

it('Lean agrees with the vectors of the state tree', () => {
  const oracle = fileURLToPath(new URL('../formal/lean/.lake/build/bin/ledger-oracle', import.meta.url))
  const vectors = fileURLToPath(new URL('./vectors/state-tree-v1.json', import.meta.url))
  const { checked, leftOut, wrong } = JSON.parse(execFileSync(oracle, ['tree-check', vectors], { encoding: 'utf8' })) as { checked: number; leftOut: number; wrong: string[] }
  expect(wrong).toEqual([])
  // Left out: private states that were written under several state keys, one after another. No ledger that others check is private
  expect([checked, leftOut]).toEqual([2754, 56])
}, 60_000)
