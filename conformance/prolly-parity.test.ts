import { describe, expect, it } from 'vitest'
import { ContentAddressedStore, MemoryBytesStore, QuickJsSandbox } from '@chronolog/peer-session/kernel'
import { createBuiltinRuntime, sqliteProvider } from '@chronolog/peer-session'
import { utf8 } from '@chronolog-ledger/core'
import { createEmptyProllyTreeSync, mutateProllyTreeSync, prollyTreeRoot } from '@chronolog/peer-session'
import {
  EMPTY_TABLES_ROOT, executeTransition, genesisState, LedgerState, materializeOutputs, prollyTablesBackend,
  type LedgerTablesBackend, type TableOp,
} from '@chronolog-ledger/ledger-program'
import {
  batchContext, BOB, fixed, ledgerGenesis, LOG_ID, makeAgreement, makeFund, makeGenesis, makeSpend,
} from './ledger-fixtures.js'

/**
 * @chronolog/prolly as @chronolog/peer-session exports it to Node and Chronolog's `chronolog:prolly`
 * reducer builtin compute the same roots: both run the same code over the same bytes. The builtin takes strings and stores utf8(key) -> utf8(value), order-keyed.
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

describe('Node prolly against the chronolog:prolly builtin', () => {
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

const REPLAY_SOURCE = `import * as prolly from 'chronolog:prolly'
export default {
  reduce(state, tx) {
    let root = prolly.createEmpty({ keyMode: 'order-keyed', domain: ${JSON.stringify(DOMAIN)} })
    const roots = []
    for (const batch of tx.payload.batches) {
      root = prolly.mutate(root, batch.map(([key, value]) => value === null ? { type: 'delete', key } : { type: 'set', key, value }))
      roots.push(root)
    }
    return roots
  },
}`

describe("the ledger kernel's tables in Node and in the chronolog:prolly builtin", () => {
  it('agree root for root after the same transitions (genesis, GV-09 fund, GV-10 release)', async () => {
    const a = makeAgreement(500n), ctx = batchContext({ agreements: [a] })
    const genesis = makeGenesis(a)
    const batch = (s: LedgerState) => [...s.pendingEntries()].sort(([x], [y]) => x < y ? -1 : 1)
    const batches = [batch(genesis)]
    const roots = [genesis.tablesRoot()]
    const init = makeFund(a)
    const funded = executeTransition(genesis, init, ctx)
    if (!funded.ok) throw new Error(funded.code)
    batches.push(batch(funded.state))
    roots.push(funded.state.tablesRoot())
    const o = materializeOutputs(init.body)[0]!
    const released = executeTransition(funded.state, makeSpend({ objectId: o.objectId, version: o.version },
      { kind: 'Release', agreementSignedByBoth: false }, { kind: 'ownedByPrincipal', principalId: BOB }),
      { ...ctx, effectiveTimeMs: 300n, factId: fixed(17) })
    if (!released.ok) throw new Error(released.code)
    batches.push(batch(released.state))
    roots.push(released.state.tablesRoot())
    const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
    const module = 'cas:sha256-' + await cas.put(utf8(REPLAY_SOURCE), [], 'public')
    const sandbox = new QuickJsSandbox({ builtins: createBuiltinRuntime({ providers: [sqliteProvider()] }) })
    try {
      const result = await sandbox.invoke({
        imports: {}, builtins: { 'chronolog:prolly': PROLLY_BUILTIN }, moduleSpecifier: module, exportName: 'default',
        method: 'reduce', logId: null, state: null, payload: { batches },
        tx: { opId: 'replay', author: 'replay', authorTimestampMs: 1, operationId: 'replay' },
        executionState: null, publicOnly: false, topics: {}, cas, casPartition: 'public', readOnly: false,
        maxMemoryBytes: 64 << 20, maxFuel: 1e9,
      } as Parameters<QuickJsSandbox['invoke']>[0])
      if (!result.ok) throw new Error(result.code + ' ' + result.detail)
      expect(result.value).toEqual(roots)
      // The Lean oracle's GV-09 and GV-10 tables roots
      expect(roots.slice(1)).toEqual(['cas:sha256-79fbba16e5ca0d369f33d747d5c74a7ececdf86881fa9d2f43aa98ac23e09b40',
        'cas:sha256-c870ca51918c4e8d72c5219b57645a3d3b394f405e974b0a744eae1eb44cb69d'])
    } finally { sandbox.dispose() }
  })

  it('pins the empty tables root both backings create', async () => {
    expect((await builtinRoots([], [])).empty).toBe(EMPTY_TABLES_ROOT)
    expect(prollyTablesBackend().empty()).toBe(EMPTY_TABLES_ROOT)
  })
})

const CALLS_SOURCE = `import * as prolly from 'chronolog:prolly'
export default {
  reduce(state, tx) {
    let last = null
    for (const c of tx.payload.calls) last = c.op === 'get' ? prolly.get(c.root, c.key) : prolly.mutate(c.root, c.ops)
    return last
  },
}`

describe('the tables\' prolly fuel per fact', () => {
  it('funds and releases an escrow well inside a page-log fact\'s 1,000,000 fuel', async () => {
    type Call = { op: 'get'; root: string; key: string } | { op: 'mutate'; root: string; ops: TableOp[] }
    const node = prollyTablesBackend()
    let calls: Call[] = []
    const recorder: LedgerTablesBackend = {
      empty: () => node.empty(),
      get: (root, key) => { calls.push({ op: 'get', root, key }); return node.get(root, key) },
      mutate: (root, ops) => { calls.push({ op: 'mutate', root, ops: [...ops] }); return node.mutate(root, ops) },
      range: (root, prefix) => node.range(root, prefix),
    }
    const a = makeAgreement(500n), ctx = batchContext({ agreements: [a] })
    const at = (s: LedgerState) => new LedgerState(LOG_ID, 'escrow', s.toJson(), recorder)
    const genesis = new LedgerState(LOG_ID, 'escrow', genesisState(ledgerGenesis(a)), recorder)
    genesis.tablesRoot()
    calls = []
    const init = makeFund(a)
    const funded = executeTransition(at(genesis), init, ctx)
    if (!funded.ok) throw new Error(funded.code)
    funded.state.tablesRoot()
    const fundCalls = calls
    calls = []
    const o = materializeOutputs(init.body)[0]!
    const released = executeTransition(at(funded.state), makeSpend({ objectId: o.objectId, version: o.version },
      { kind: 'Release', agreementSignedByBoth: false }, { kind: 'ownedByPrincipal', principalId: BOB }),
      { ...ctx, effectiveTimeMs: 300n, factId: fixed(17) })
    if (!released.ok) throw new Error(released.code)
    released.state.tablesRoot()
    const releaseCalls = calls

    const cas = node.cas
    const module = 'cas:sha256-' + await cas.put(utf8(CALLS_SOURCE), [], 'public')
    const sandbox = new QuickJsSandbox({ builtins: createBuiltinRuntime({ providers: [sqliteProvider()] }) })
    const run = async (c: readonly Call[], maxFuel: number) => await sandbox.invoke({
      imports: {}, builtins: { 'chronolog:prolly': PROLLY_BUILTIN }, moduleSpecifier: module, exportName: 'default',
      method: 'reduce', logId: null, state: null, payload: { calls: c } as never,
      tx: { opId: 'fuel', author: 'fuel', authorTimestampMs: 1, operationId: 'fuel' },
      executionState: null, publicOnly: false, topics: {}, cas, casPartition: 'public', readOnly: false,
      maxMemoryBytes: 64 << 20, maxFuel,
    } as Parameters<QuickJsSandbox['invoke']>[0])
    /** The least fuel the invocation completes in: what it charges against a fact's budget. */
    const fuelOf = async (c: readonly Call[]) => {
      let lo = 0, hi = 1_000_000
      expect((await run(c, hi)).ok).toBe(true)
      while (hi - lo > 1) { const mid = (lo + hi) >> 1; if ((await run(c, mid)).ok) hi = mid; else lo = mid }
      return hi
    }
    try {
      const baseline = await fuelOf([])
      const measured = {
        fund: { calls: fundCalls.length, fuel: await fuelOf(fundCalls) - baseline },
        release: { calls: releaseCalls.length, fuel: await fuelOf(releaseCalls) - baseline },
      }
      console.info('tables prolly fuel per fact (page-log fact cap 1,000,000):', JSON.stringify(measured))
      // Deterministic: one fuel per prolly node read or written (plus one per 32 KiB) and per QuickJS tick
      expect(measured).toEqual({ fund: { calls: 9, fuel: 50 }, release: { calls: 8, fuel: 44 } })
    } finally { sandbox.dispose() }
  }, 120_000)
})
