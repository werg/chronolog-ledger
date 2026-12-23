import { describe, expect, it } from 'vitest'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { fileURLToPath } from 'node:url'
import { ContentAddressedStore, MemoryBytesStore, QuickJsSandbox } from '@chronolog/peer-session/kernel'
import { createBuiltinRuntime, sqliteProvider } from '@chronolog/peer-session'
import { fromHex, toHex, utf8 } from '@chronolog-ledger/core'
import {
  computeProllyRootHeaderHash, createEmptyProllyTreeSync, decodeProllyProof, encodeProllyProof, isProllyBoundary, mutateProllyTreeSync, prollyTreeRoot, proveProllyLookup, verifyProllyProof,
  type ProllyProof,
} from '@chronolog/peer-session'
import { EMPTY_TABLES_ROOT, genesisState, LedgerState, prollyTablesBackend, type LedgerTablesBackend, type TableOp } from '@chronolog-ledger/ledger-program'
import { encode, kernelStep, leanRows, LEDGER, oracle, type Step } from './ledger-fixtures.js'
import { lockAndRelease } from './ledger-scenarios.js'

/**
 * @chronolog/prolly as @chronolog/peer-session exports it to Node and Chronolog's `chronolog:prolly`
 * reducer builtin compute the same roots: both run the same code over the same bytes. The builtin takes strings and stores utf8(key) -> utf8(value), order-keyed.
 */
const PROLLY_BUILTIN = 'prolly@1#sha256-d5a9b73a3ac4d89843ad3af35a9adf18a6ba4a2c3d200c3f256bc200cd92fad9'
const DOMAIN = 'chronolog-ledger/tables/v1'
const ORACLE_BIN = fileURLToPath(new URL('../formal/lean/.lake/build/bin/crl-oracle', import.meta.url))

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

/** The state an accepted step leaves. */
function after(state: LedgerState, step: Step): LedgerState {
  const { result } = kernelStep(state, step)
  if (!result.ok) throw new Error(step.name + ': ' + result.code)
  return result.state
}

describe("the ledger kernel's tables in Node and in the chronolog:prolly builtin", () => {
  it('agree root for root after the same transitions (genesis, GV-09 lock, GV-10 release)', async () => {
    const { s } = lockAndRelease()
    const batch = (state: LedgerState) => [...state.pendingEntries()].sort(([x], [y]) => x < y ? -1 : 1)
    let state = s.start()
    const batches = [batch(state)], roots = [state.tablesRoot()]
    for (const step of s.steps) {
      state = after(state, step)
      batches.push(batch(state))
      roots.push(state.tablesRoot())
    }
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
      // The GV-09 and GV-10 tables roots, as Lean computes them, pinned so that both cannot drift together (Spec 06 §5)
      expect(roots.slice(1)).toEqual(leanRows([s])[0]!.map(r => 'cas:sha256-' + r.root))
      expect(roots.slice(1)).toEqual(['cas:sha256-75d86f8868c83b424156a0b6a6dc60581972e441396020089ed8c8cce0c1d937',
        'cas:sha256-de41039d7571d178bf29ca34ebcfbb977293786765ed751033a51f4183745446'])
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
  it('locks and releases an escrow well inside a ledger fact\'s fuel', async () => {
    type Call = { op: 'get'; root: string; key: string } | { op: 'mutate'; root: string; ops: TableOp[] }
    const node = prollyTablesBackend()
    let calls: Call[] = []
    const recorder: LedgerTablesBackend = {
      empty: () => node.empty(),
      get: (root, key) => { calls.push({ op: 'get', root, key }); return node.get(root, key) },
      mutate: (root, ops) => { calls.push({ op: 'mutate', root, ops: [...ops] }); return node.mutate(root, ops) },
      range: (root, prefix) => node.range(root, prefix),
      node: hash => node.node(hash),
    }
    const at = (state: LedgerState) => new LedgerState(LEDGER.logId, LEDGER.domainId, state.toJson(), recorder)
    const { s } = lockAndRelease()
    let state = new LedgerState(LEDGER.logId, LEDGER.domainId, genesisState({ ...LEDGER, ...s.genesis }), recorder)
    state.tablesRoot()
    const [lockCalls, releaseCalls] = s.steps.map(step => {
      calls = []
      state = after(at(state), step)
      state.tablesRoot()
      return calls
    }) as [Call[], Call[]]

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
        lock: { calls: lockCalls.length, fuel: await fuelOf(lockCalls) - baseline },
        release: { calls: releaseCalls.length, fuel: await fuelOf(releaseCalls) - baseline },
      }
      console.info('tables prolly fuel per fact (fact budget 5,000,000):', JSON.stringify(measured))
      // Deterministic: one fuel per prolly node read or written (plus one per 32 KiB) and per QuickJS tick
      expect(measured).toEqual({ lock: { calls: 10, fuel: 69 }, release: { calls: 9, fuel: 65 } })
    } finally { sandbox.dispose() }
  }, 120_000)
})

/**
 * The published tree vectors (Spec 05 §2.4): the package's prolly, Lean's `Prolly.lean`
 * (`crl-oracle prolly-check`) and the pinned roots agree. Entry i of an n-entry vector is
 * `objects/<h("key"+i)>` -> `h("value"+i)`, h = hex SHA-256 of the UTF-8 string; `maxsize` keeps the
 * first 300 keys that are no level-0 boundary, the j-th kept key valued `h("value"+j)`, so its leaf
 * closes at maxSize.
 */
describe('tree vectors: package prolly, Lean Prolly.lean and the pinned roots', () => {
  const sha = (s: string) => createHash('sha256').update(s).digest('hex')
  const vector = (n: number) => Array.from({ length: n }, (_, i) => ({ key: utf8('objects/' + sha('key' + i)), value: utf8(sha('value' + i)) }))
  function maxsize() {
    const out: { key: Uint8Array; value: Uint8Array }[] = []
    for (let i = 0; out.length < 300; i++) {
      const key = utf8('objects/' + sha('key' + i))
      if (!isProllyBoundary(key, 0)) out.push({ key, value: utf8(sha('value' + out.length)) })
    }
    return out
  }
  const PINNED: Record<string, readonly [string, number, () => { key: Uint8Array; value: Uint8Array }[]]> = {
    empty: ['c8d2a2faffac41f71f26c294b42fd997ce116a1c15dc9bcbf768baf30e05b840', 0, () => []],
    n3: ['d31ad2bebd47e9999a1490ef1a0df8317a985ba7be75b6d94743dfaff4fbafa2', 0, () => vector(3)],
    n40: ['e21c559f9f5bb1bc93dd911f715d3d7d90ffd643144394f7ced43699221e4f9f', 0, () => vector(40)],
    n58: ['4ae5f1509645512d828a2de1ab699625ef639c89669abaaf2e3681f9e54fc484', 1, () => vector(58)],
    n300: ['59e7f1ad1f1e5b40f39e9bc07c9ea510e47dc1c77c628b5a2f3b3bed60e4ddaa', 1, () => vector(300)],
    n1000: ['e37422fe4f8e85e7de2e8bf95954138c93dcda0b0b08be951bea2b792bc48115', 2, () => vector(1000)],
    maxsize: ['31cb090a81dc9deb8507dc728c2d8cf754c3111757cd5a3f06acf0fbd177a4ee', 1, maxsize],
  }

  it('computes every pinned root with the package prolly', () => {
    for (const [name, [root, , entries]] of Object.entries(PINNED))
      expect(prollyTreeRoot(entries(), { keyMode: 'order-keyed', domain: DOMAIN }), name).toBe(root)
    expect(EMPTY_TABLES_ROOT).toBe('cas:sha256-' + PINNED.empty![0])
  })

  it('computes every pinned root and height in Lean', () => {
    const lines = execFileSync(ORACLE_BIN, ['prolly-check'], { encoding: 'utf8' }).trim().split('\n')
      .map(l => JSON.parse(l) as { vector: string; root: string; height: number; matches: boolean })
    expect(lines.map(l => l.vector)).toEqual(Object.keys(PINNED))
    for (const l of lines) expect([l.vector, l.root, l.height, l.matches]).toEqual([l.vector, PINNED[l.vector]![0], PINNED[l.vector]![1], true])
  })

  /**
   * What `proof_sound` (`ProllyPath.lean`) is about: Lean's transcription of `decodeProllyProof` and
   * `verifyProllyProof` accepts the same bytes, asked as an import's check asks (`imports.ts`).
   */
  interface Asked { name: string; root: string; key: Uint8Array; value: Uint8Array | null; proof: Uint8Array }
  const accepts = ({ root, key, value, proof }: Asked) => {
    try {
      const p = decodeProllyProof(proof)
      return verifyProllyProof(root, p, { expectedKey: key, expectedKeyMode: 'order-keyed', expectedDomain: DOMAIN, ...(value ? { expectedValue: value } : {}) }).valid &&
        p.kind === (value ? 'inclusion' : 'absence')
    } catch { return false }
  }
  /** Every proof with one number, byte string, side, reason or list of it changed; with `rehash`, asked against the root the changed header has. */
  function* changed(asked: Asked): Generator<Asked> {
    const proof = decodeProllyProof(asked.proof)
    function* variants(x: unknown, path: string): Generator<[string, unknown]> {
      if (x instanceof Uint8Array) {
        if (x.length > 0) yield [path + ' flipped', x.map((b, i) => i === x.length - 1 ? b ^ 1 : b)]
        yield [path + ' longer', new Uint8Array([...x, 0])]
      } else if (typeof x === 'number') { yield [path + ' + 1', x + 1]; yield [path + ' - 1', x - 1] }
      else if (typeof x === 'string') {
        for (const other of x === 'left' || x === 'right' ? ['left', 'right'] : /^[0-9a-f]{64}$/.test(x) ? ['0'.repeat(64)] :
          ['order-keyed', 'hash-keyed'].includes(x) ? ['order-keyed', 'hash-keyed'] : ['empty', 'below-min', 'above-max', 'between'].includes(x) ? ['empty', 'below-min', 'above-max', 'between'] : [])
          if (other !== x) yield [`${path} as ${other}`, other]
      } else if (Array.isArray(x)) {
        if (x.length > 0) { yield [path + ' shorter', x.slice(1)]; yield [path + ' cut', x.slice(0, -1)]; yield [path + ' doubled', [...x, x[x.length - 1]]] }
        if (x.length > 1) yield [path + ' reversed', [...x].reverse()]
        for (const [i, y] of x.entries()) for (const [n, z] of variants(y, `${path}[${i}]`)) yield [n, x.map((old: unknown, j) => i === j ? z : old)]
      } else if (typeof x === 'object' && x !== null)
        for (const [k, y] of Object.entries(x)) if (k !== 'kind') for (const [n, z] of variants(y, `${path}.${k}`)) yield [n, { ...x, [k]: z }]
    }
    for (const [name, x] of variants(proof, '')) {
      const p = x as ProllyProof
      let bytes: Uint8Array
      try { bytes = encodeProllyProof(p) } catch { continue }
      yield { ...asked, name: `${asked.name}: ${name}`, proof: bytes }
      if (!name.startsWith('.rootHeader')) continue
      try { yield { ...asked, name: `${asked.name}: ${name}, root too`, proof: bytes, root: computeProllyRootHeaderHash(p.rootHeader) } } catch { continue }
    }
    const { left, right } = proof as { left?: unknown; right?: unknown }
    if (left && right) yield { ...asked, name: asked.name + ': neighbours swapped', proof: encodeProllyProof({ ...proof, left: right, right: left } as ProllyProof) }
    for (const cut of [0, asked.proof.length - 1]) yield { ...asked, name: `${asked.name}: ${cut} bytes`, proof: asked.proof.slice(0, cut) }
    yield { ...asked, name: asked.name + ': another root', root: PINNED.n3![0] === asked.root ? PINNED.n40![0] : PINNED.n3![0] }
    yield { ...asked, name: asked.name + ': another key', key: utf8('objects/x') }
    yield { ...asked, name: asked.name + ': another value', value: utf8('00') }
    yield { ...asked, name: asked.name + ': the other kind', value: asked.value ? null : utf8('00') }
  }

  it('accepts the same proofs in Lean and in the package, real and changed', async () => {
    const real: Asked[] = [], tampered: Asked[] = []
    for (const [name, [root, , entries]] of Object.entries(PINNED)) {
      const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
      const all = [...entries()].sort((a, b) => toHex(a.key) < toHex(b.key) ? -1 : 1)
      const tree = mutateProllyTreeSync(cas, createEmptyProllyTreeSync(cas, { keyMode: 'order-keyed', domain: DOMAIN, partition: 'public' }),
        all.map(e => ({ type: 'set' as const, ...e })), { partition: 'public' })
      expect(tree).toBe(root)
      const at = [...new Set([0, 1, 18, 19, 255, 256, all.length >> 1, all.length - 1])].filter(i => i >= 0 && i < all.length)
      const keys = [...at.map(i => [`entry ${i}`, all[i]!.key, all[i]!.value] as const), ['below', utf8('a'), null] as const, ['above', utf8('z'), null] as const,
        ...at.map(i => [`after ${i}`, new Uint8Array([...all[i]!.key, 0]), null] as const)]
      for (const [where, key, value] of keys) {
        const asked = { name: `${name} ${where}`, root, key, value, proof: encodeProllyProof(await proveProllyLookup(cas, root, key)) }
        real.push(asked)
        if (['empty', 'n3', 'n58'].includes(name)) tampered.push(...changed(asked))
      }
    }
    const kernel = (all: readonly Asked[]) => all.map(x => [x.name, accepts(x)])
    const lean = (all: readonly Asked[]) => {
      const verdicts = oracle(['proof-check'], all.map(x => encode([fromHex(x.root), x.key, x.value, x.proof])))
      return all.map((x, i) => [x.name, verdicts[i]])
    }
    expect(kernel(real)).toEqual(real.map(x => [x.name, true]))
    expect(lean(real)).toEqual(kernel(real))
    console.info('prolly proofs compared:', real.length, 'real,', tampered.length, 'changed,', kernel(tampered).filter(x => x[1]).length, 'of them still true')
    expect(tampered.length).toBeGreaterThan(500)
    expect(lean(tampered)).toEqual(kernel(tampered))
  }, 120_000)
})
