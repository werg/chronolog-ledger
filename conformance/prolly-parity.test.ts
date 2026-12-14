import { describe, expect, it } from 'vitest'
import { ContentAddressedStore, MemoryBytesStore, QuickJsSandbox } from '@chronolog/peer-session/kernel'
import { createBuiltinRuntime, sqliteProvider } from '@chronolog/peer-session'
import { utf8 } from '@chronolog-ledger/core'
import { createEmptyProllyTreeSync, mutateProllyTreeSync, prollyTreeRoot } from '@chronolog-ledger/core/prolly'

/**
 * The vendored @chronolog/prolly (packages/core/src/chronolog-prolly, byte-identical to a20f857a)
 * and Chronolog's `chronolog:prolly` reducer builtin compute the same roots: both run the same code
 * over the same bytes. The builtin takes strings and stores utf8(key) -> utf8(value), order-keyed.
 */
const PROLLY_BUILTIN = 'prolly@1#sha256-d5a9b73a3ac4d89843ad3af35a9adf18a6ba4a2c3d200c3f256bc200cd92fad9'
const DOMAIN = 'chronolog-ledger/tables/v1'

const SOURCE = `import * as prolly from 'chronolog:prolly'
export default {
  reduce(state, tx) {
    const empty = prolly.createEmpty({ domain: ${JSON.stringify(DOMAIN)} })
    const ops = tx.payload.sets.map(([key, value]) => ({ type: 'set', key, value }))
    const full = prolly.mutate(empty, ops)
    const trimmed = prolly.mutate(full, tx.payload.deletes.map(key => ({ type: 'delete', key })))
    return { empty, full, trimmed, count: prolly.count(full) }
  },
}`

async function builtinRoots(sets: readonly (readonly [string, string])[], deletes: readonly string[]) {
  const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
  const module = 'cas:sha256-' + await cas.put(utf8(SOURCE), [], 'public')
  const sandbox = new QuickJsSandbox({ builtins: createBuiltinRuntime({ providers: [sqliteProvider()] }) })
  try {
    const result = await sandbox.invoke({
      imports: {}, builtins: { 'chronolog:prolly': PROLLY_BUILTIN }, moduleSpecifier: module, exportName: 'default',
      method: 'reduce', logId: null, state: null, payload: { sets, deletes },
      tx: { opId: 'probe', author: 'probe', authorTimestampMs: 1, operationId: 'probe' },
      executionState: null, publicOnly: false, topics: {}, cas, casPartition: 'public', readOnly: false,
      maxMemoryBytes: 64 << 20, maxFuel: 1e9,
    } as Parameters<QuickJsSandbox['invoke']>[0])
    if (!result.ok) throw new Error(result.code + ' ' + result.detail)
    return result.value as { empty: string; full: string; trimmed: string; count: number }
  } finally { sandbox.dispose() }
}

function nodeRoots(sets: readonly (readonly [string, string])[], deletes: readonly string[]) {
  const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
  const empty = createEmptyProllyTreeSync(cas, { keyMode: 'order-keyed', domain: DOMAIN, partition: 'public' })
  const full = mutateProllyTreeSync(cas, empty, sets.map(([k, v]) => ({ type: 'set' as const, key: utf8(k), value: utf8(v) })), { partition: 'public' })
  const trimmed = mutateProllyTreeSync(cas, full, deletes.map(k => ({ type: 'delete' as const, key: utf8(k) })), { partition: 'public' })
  // The batch builder agrees with incremental mutation
  const built = prollyTreeRoot(sets.filter(([k]) => !deletes.includes(k)).map(([k, v]) => ({ key: utf8(k), value: utf8(v) })), { keyMode: 'order-keyed', domain: DOMAIN })
  return { empty: 'cas:sha256-' + empty, full: 'cas:sha256-' + full, trimmed: 'cas:sha256-' + trimmed, built: 'cas:sha256-' + built }
}

const hex = (i: number, salt: string) => Buffer.from(utf8(salt + i)).toString('hex').padEnd(64, '0').slice(0, 64)
const entries = (n: number) => Array.from({ length: n }, (_, i) => [`objects/${hex(i, 'k')}`, hex(i, 'v')] as const)

describe('vendored prolly against the chronolog:prolly builtin', () => {
  for (const n of [0, 3, 40, 300]) {
    it(`computes the same roots for ${n} entries, set and then partly deleted`, async () => {
      const sets = entries(n)
      const deletes = sets.filter((_, i) => i % 3 === 0).map(([k]) => k)
      const quickjs = await builtinRoots(sets, deletes)
      const node = nodeRoots(sets, deletes)
      expect(quickjs.count).toBe(n)
      expect({ empty: quickjs.empty, full: quickjs.full, trimmed: quickjs.trimmed })
        .toEqual({ empty: node.empty, full: node.full, trimmed: node.trimmed })
      expect(node.built).toBe(node.trimmed)
    })
  }
})
