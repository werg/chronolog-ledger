import { describe, expect, it } from 'vitest'
import { ContentAddressedStore, MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { sha256, toHex, utf8, type VersionedObject } from '@chronolog-ledger/core'
import { ESCROW_REF, HOLD_REF } from '@chronolog-ledger/kit'
import { LedgerState, MissingTableNode, prollyTablesBackend, tableKey, type LedgerStateJson } from '@chronolog-ledger/ledger-program'
import { ObjectIndex, type ObjectFilter } from './object-index.js'
import { readEntries } from './table-reads.js'

const h = (s: string) => sha256(utf8(s)), people = ['ann', 'ben', 'cho'].map(h), refs = [HOLD_REF, ESCROW_REF]
const object = (n: number, r: number): VersionedObject => ({ objectId: h('object ' + n), version: 0n, domainId: 'ledger',
  ownership: r % 2 ? { kind: 'ownedByPrincipal', principalId: people[r % 3]! } : { kind: 'sharedByPredicate', domainId: 'ledger', predicateRef: refs[r % 4 / 2]!, paramsDigest: h('') },
  resources: [], datum: Uint8Array.of(0xf6), provenance: { originLogId: h('log'), originDomainId: 'ledger', createdTxId: h('tx') },
  capability: r % 5 ? null : { spec: { kind: 'SpendCap', grantor: people[(r + 1) % 3]!, resourceIds: [h('usd')], allowedRecipients: null }, lineage: [], delegationDepth: 0, minAuthorityCutMs: 0n,
    limits: { total: null, perTx: null, period: null }, temporalBound: { validFromMs: null, expiresAtMs: null, expiresAtAuthorityCutMs: null } } })
const filters: ObjectFilter[] = [{}, ...people.flatMap(p => [{ owner: p }, { grantor: p }]), ...refs.map(guard => ({ guard })), { owner: people[0]!, grantor: people[1]! }, { guard: HOLD_REF, grantor: people[2]! }, { owner: h('nobody') }]
/** The same answer, read from the whole table. */
function scan(state: LedgerState, f: ObjectFilter): VersionedObject[] {
  const same = (x: Uint8Array | undefined, y: Uint8Array) => !x || toHex(x) === toHex(y), none = new Uint8Array()
  return state.objects.keys().map(k => state.objects.get(k)!).filter(o => same(f.owner, o.ownership.kind === 'ownedByPrincipal' ? o.ownership.principalId : none) &&
    same(f.guard?.[1], 'predicateRef' in o.ownership ? o.ownership.predicateRef[1] : none) && same(f.grantor, o.capability?.spec.kind === 'SpendCap' ? o.capability.spec.grantor : none))
}
function random(seed: number) { let x = seed; return (n: number) => { x = Math.imul(x ^ x >>> 15, 0x2c1b3c6d) + 0x9e3779b9 | 0; return ((x ^ x >>> 13) >>> 0) % n } }

describe('the index of live objects', () => {
  it('answers as the whole table does, whatever state comes next', async () => {
    const store = new MemoryBytesStore(), backend = prollyTablesBackend(new ContentAddressedStore({ store })), next = random(7)
    const load = (s: LedgerStateJson) => new LedgerState(h('log'), 'ledger', s, backend)
    let state = load(new LedgerState(h('log'), 'ledger', undefined, backend).toJson())
    const states: LedgerStateJson[] = [{ ...state.toJson(), pending: Object.fromEntries((() => { const g = state.fork(); g.objects.set(toHex(h('object 0')), object(0, 1)); return g.pendingEntries() })()) as Record<string, string> }, state.toJson()]
    for (let i = 0; i < 40; i++) {
      state = state.fork()
      for (let j = 0; j < 8; j++) { const n = next(120), id = toHex(h('object ' + n)); if (next(3)) state.objects.set(id, object(n, next(60))); else state.objects.delete(id) }
      states.push(state.toJson())
    }
    const index = new ObjectIndex(backend.cas)
    // On, back and sideways, as late facts move a replica
    for (const at of [...states.keys(), ...Array.from({ length: 60 }, () => next(states.length))]) {
      const now = load(states[at]!), f = filters[next(filters.length)]!
      expect(await index.find(states[at]!, f)).toEqual(scan(now, f))
      expect(await index.find(states[at]!)).toEqual(scan(now, {}))
    }
    // Asked all at once, each gets the answer for its own state
    const asked = filters.map((f, i) => [states[i * 3]!, f] as const)
    expect(await Promise.all(asked.map(([s, f]) => index.find(s, f)))).toEqual(asked.map(([s, f]) => scan(load(s), f)))
    // What a caller does to an answer stays with the caller
    const [mine] = await index.find(states.at(-1)!); mine!.objectId.fill(0)
    expect(await index.find(states.at(-1)!)).toEqual(scan(load(states.at(-1)!), {}))
  })
  it('reads only what changed, and everything again when it must', async () => {
    let reads = 0
    const inner = new MemoryBytesStore(), store = new Proxy(inner, { get: (t, k) => { const v = Reflect.get(t, k); return typeof v !== 'function' ? v : (...a: unknown[]) => { if (k === 'get' || k === 'getSync') reads++; return v.apply(t, a) } } })
    const backend = prollyTablesBackend(new ContentAddressedStore({ store })), first = new LedgerState(h('log'), 'ledger', undefined, backend)
    for (let n = 0; n < 2000; n++) first.objects.set(toHex(h('object ' + n)), object(n, n))
    const s1 = first.toJson(), second = first.fork()
    second.objects.set(toHex(h('object 5')), object(5, 8))
    const s2 = second.toJson(), fresh = () => new ContentAddressedStore({ store }), count = async (work: () => Promise<unknown>) => { reads = 0; await work(); return reads }
    await backend.cas.looseSettled
    // What is only on disk is out of reach of the kernel's own, synchronous reads
    expect(() => new LedgerState(h('log'), 'ledger', s1, prollyTablesBackend(fresh())).objects.keys()).toThrow(MissingTableNode)
    const key = tableKey('objects', toHex(h('object 5')))
    expect(await readEntries(fresh(), s1, [key, tableKey('objects', toHex(h('nothing'))), tableKey('grants', '')])).toEqual({ [key]: toHex(first.objects.bytes(toHex(h('object 5')))!) })
    const index = new ObjectIndex(fresh()), whole = await count(() => index.find(s1)), step = await count(() => index.find(s2))
    expect(whole).toBeGreaterThan(2000)
    expect(step).toBeLessThan(20)
    // A device that has dropped the older tree reads the new one whole
    const lost = new ObjectIndex(backend.cas)
    await lost.find(s1);
    (lost as unknown as { at: LedgerStateJson }).at = { ...s1, tables: 'cas:sha256-' + 'ab'.repeat(32) }
    expect(await lost.find(s2, { guard: HOLD_REF })).toEqual(scan(second, { guard: HOLD_REF }))
  })
})
