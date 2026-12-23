import {
  array, asRecord, bytes, committeeConfigHash, committeeOf, decodeVersionedObject, encodeLedgerCbor, encodeLedgerImport, encodeVersionedObject, equalBytes, executionAttestationPreimage, fromHex, importIdOf, record, settlementQC, sha256, toCbor, toHex, U64_MAX, uint, utf8,
  type CborVal, type ExecutionSignable, type ImportedRow, type LedgerImport, type OwnershipGuard, type VersionedObject,
} from '@chronolog-ledger/core'
import { Bool, Bytes32Ty, recordTy, U64Ty, UnitTy } from '@chronolog-ledger/crl-ref'
import { digestOf, id, predicate, recordOf, rules, tx, type IntentPlan, type Term } from '@chronolog-ledger/kit'
import { capability, owned } from '@chronolog-ledger/kit/testing'
import { emptyState, LedgerState, ledgerStateRoot, prollyTablesBackend, rowEntry, tableKey } from '@chronolog-ledger/ledger-program'
import { encodeProllyProof, proveProllyLookup } from '@chronolog/prolly'
import { alice, bob, bySort, descriptor, encode, fixed, fixtureSigner, genesisObject, LEDGER, random, Scenario, type Random } from './ledger-fixtures.js'
import type { Carried } from './source-ledger.js'

/**
 * Imports no honest ledger would show. What an import says was checked by its own ledger's rules, or by
 * nobody's: a committee can sign a state with any bytes in it, and prove them. So the rows here have any part
 * of them changed before they are put in the tables and signed. Every engine must come to the same outcome,
 * and none may stop: a ledger that another's committee can stop is theirs.
 */

const times = <T>(n: number, f: (i: number) => T) => Array.from({ length: n }, (_, i) => f(i))

// ---- A predicate that is told, and checks, all that an import shows ----

const Told = recordTy({ configured: Bool, ids: Bytes32Ty, row: Bytes32Ty, target: Bytes32Ty, throughMs: U64Ty })
const Pair = recordTy({ a: Bytes32Ty, b: Bytes32Ty }), pair = (a: Term, b: Term) => digestOf(recordOf(Pair, { a, b }))
const ThingTy = recordTy({ hasCapability: Bool, ids: Bytes32Ty, ownership: Bytes32Ty, resources: Bytes32Ty, version: U64Ty })
const start = id(new Uint8Array(32))
const row = (x: Term) => x.get('row').cases({
  Account: a => digestOf(a), Unused: u => digestOf(u),
  Object: o => digestOf(recordOf(ThingTy, { hasCapability: o.get('hasCapability'), version: o.get('version'), ownership: digestOf(o.get('ownership')),
    ids: pair(o.get('objectId'), pair(o.get('datumHash'), o.get('datumBytes').sha256())), resources: o.get('resources').fold(start, (r, seen) => pair(seen, digestOf(r))) })) })
const told = (x: Term) => digestOf(recordOf(Told, { configured: x.get('configured'), row: row(x), target: digestOf(x.get('target')), throughMs: x.get('throughMs'),
  ids: [x.get('committee'), x.get('sourceDomainIdHash'), x.get('sourceLogId'), x.get('stateRoot')].reduce(pair, x.get('importId')) }))
/** Accepts when its redeemer is the digest of every import as the transition shows them. */
const telling = predicate(UnitTy, Bytes32Ty, (_, digest) => rules([tx.imports.fold(start, (x, seen) => pair(seen, told(x))).eq(digest), 9]))

// The same digest, made here
const digest = (x: unknown) => sha256(encode(x)), both = (a: Uint8Array, b: Uint8Array) => digest({ a, b }), word = (n: bigint) => fromHex(n.toString(16).padStart(64, '0'))
const guard = (g: OwnershipGuard) => g.kind === 'immutable' ? ['Immutable', { _unit: true }] : g.kind === 'ownedByPrincipal' ? ['OwnedByPrincipal', g.principalId]
  : g.kind === 'ownedByPredicate' ? ['OwnedByPredicate', { checkOnInit: g.checkOnInit, paramsDigest: g.paramsDigest, predicateRef: g.predicateRef[1] }]
    : ['SharedByPredicate', { domainIdHash: sha256(utf8(g.domainId)), paramsDigest: g.paramsDigest, predicateRef: g.predicateRef[1] }]
function digestOfRow(x: ImportedRow): Uint8Array {
  if (x.kind === 'account') return digest({ balance: word(x.balance), owner: x.principalId, resourceId: x.resourceId })
  if (x.kind === 'unused') return digest({ actor: x.actor, importId: x.importId })
  const o = x.object, resources = o.resources.map(r => 'units' in r ? { amount: word(BigInt(r.units.length)), resourceId: r.resourceId, units: r.units } : { amount: word(r.amount), resourceId: r.resourceId, units: [] })
  return digest({ hasCapability: o.capability !== null, version: o.version, ownership: digest(guard(o.ownership)), ids: both(o.objectId, both(sha256(o.datum), sha256(o.datum))),
    resources: resources.reduce<Uint8Array>((seen, r) => both(seen, digest(r)), new Uint8Array(32)) })
}
const digestOfAll = (all: readonly LedgerImport[], configured: (x: LedgerImport) => boolean) => all.reduce<Uint8Array>((seen, x, i) => {
  const a = x.attestation
  return both(seen, digest({ configured: configured(x), row: digestOfRow(x.row), target: digest(['ResourceDelta', i]), throughMs: a.executedThroughMs,
    ids: [a.committeeConfigHash, sha256(utf8(a.domainId)), a.logId, a.domainStateRoot].reduce(both, importIdOf(x)) }))
}, new Uint8Array(32))

// ---- Rows with any part of them changed ----

const EDGES = [0n, 1n, 8n, 9n, 16n, 17n, 23n, 24n, 255n, 256n, 2n ** 31n, 2n ** 32n - 1n, 2n ** 32n, 2n ** 53n, 2n ** 63n, U64_MAX]
const TEXTS = ['', 'a', 'escrow', 'mint', 'object', 'ownedByPrincipal', 'ownedByPredicate', 'sharedByPredicate', 'immutable', 'MintCap', 'BurnCap', 'SpendCap', 'ActCap', 'amount', 'units', '__proto__', 'constructor',
  'é', '\u{10ffff}', '\u0000', 'x'.repeat(65), 'x'.repeat(10_000)]
const nested = (n: number): CborVal => times(n, i => i).reduce<CborVal>(x => array([x]), uint(1n))
const bytesLike = (r: Random, b: Uint8Array) => r.pick([() => new Uint8Array(), () => b.slice(1), () => Uint8Array.from([...b, 0]), () => new Uint8Array(b.length).fill(255), () => new Uint8Array(b.length),
  () => encodeLedgerCbor(nested(r.pick([1, 30, 31, 32]))), () => encode(new Uint8Array(r.pick([20, 4092, 4093, 4094, 8000, 70_000]))), () => b.map(x => x ^ 1), () => encode(TEXTS), () => encode({ kind: 'outputOrdinal', index: 0n })])()
/** Another value in place of `x`, or `x` with something in it changed. */
function changed(r: Random, x: CborVal): CborVal {
  const inside = r.chance(0.75)
  switch (x.tag) {
    case 'uint': return uint(r.chance(0.5) ? r.pick(EDGES) : x.value + 1n > U64_MAX ? 0n : x.value + 1n)
    case 'bytes': return bytes(bytesLike(r, x.value))
    case 'text': return { tag: 'text', value: r.pick(TEXTS) }
    case 'bool': return { tag: 'bool', value: !x.value }
    case 'null': return r.pick([() => uint(r.pick(EDGES)), () => bytes(fixed(5)), () => array([]), () => bytes(word(7n))])()
    case 'array': {
      const { items } = x
      if (inside && items.length) { const at = r.below(items.length); return array(items.map((y, i) => i === at ? changed(r, y) : y)) }
      // Longer than any rule lets it be, of things that differ or are the same
      const more = (n: number, y: CborVal | undefined) => array([...items, ...times(Math.max(0, n - items.length), i => y && r.chance(0.85) ? y : bytes(fixed(100 + i)))])
      return r.pick([() => array([]), () => array(items.slice(1)), () => array([...items].reverse()), () => array([...items, ...items]), () => more(r.pick([2, 9, 15, 16, 17, 33, 300]), items.at(-1))])()
    }
    case 'map': {
      const { entries } = x, at = r.below(entries.length), put = (y: CborVal): CborVal => ({ tag: 'map', entries: entries.map(([k, v], i) => [k, i === at ? y : v]) })
      if (r.chance(0.92)) return put(changed(r, entries[at]![1]))
      return r.pick([() => put({ tag: 'null' }), () => put(uint(1n)), (): CborVal => ({ tag: 'map', entries: entries.filter((_, i) => i !== at) }), (): CborVal => ({ tag: 'map', entries: [...entries, [{ tag: 'text', value: 'zzz' }, uint(0n)]] })])()
    }
  }
}
function oddObject(r: Random, name: string, more: Pick<VersionedObject, 'domainId' | 'provenance'>): VersionedObject {
  const ref: OwnershipGuard & { kind: 'ownedByPredicate' } = { kind: 'ownedByPredicate', predicateRef: telling.ref, paramsDigest: fixed(8), checkOnInit: true }
  const ids = (n: number) => times(n, i => fixed(20 + i)), limits = { total: 5n, perTx: r.chance(0.5) ? 1n : null, period: r.chance(0.5) ? { lengthMs: 1000n, amount: 3n } : null }
  return genesisObject(name, { version: r.pick([0n, 0n, 3n, U64_MAX]), ownership: r.pick([owned(alice), { kind: 'immutable' as const }, ref, { kind: 'sharedByPredicate' as const, domainId: 'x', paramsDigest: fixed(9), predicateRef: telling.ref }]),
    resources: times(r.pick([0, 1, 2, 16, 16, 17, 40]), i => r.chance(0.6) ? { resourceId: fixed(30 + i), amount: r.pick([0n, 1n, 2n ** 64n, 2n ** 128n, 2n ** 256n - 1n]) } : { resourceId: fixed(30 + i), units: ids(r.pick([0, 1, 1, 2, 16, 16, 16, 17])) }),
    datum: r.pick([encode(1n), encode(new Uint8Array(4093)), encode(new Uint8Array(r.pick([4094, 70_000]))), encode({ says: 'ground' })]),
    capability: r.chance(0.5) ? null : capability(r.pick([{ kind: 'MintCap' as const, resourceIds: ids(2) }, { kind: 'SpendCap' as const, grantor: bob.principalId, resourceIds: ids(1), allowedRecipients: r.chance(0.5) ? null : ids(3) },
      { kind: 'ActCap' as const, grantor: bob.principalId, scope: 'enter', targetObjectId: null, boundDigest: fixed(4) }]), { lineage: ids(r.pick([0, 1, 2, 8, 9, 100])), limits }), ...more })
}

/** One ledger with one state and as many rows of it as a transition may import, each as a fact carries it. */
async function abroad(r: Random): Promise<{ carried: Carried[]; source: { logId: Uint8Array; domainId: string; committeeConfigHash: Uint8Array } }> {
  const logId = fixed(r.pick([1, 31, 32])), domainId = r.pick(['mint', 'mint', 'escrow', ...TEXTS]), signers = times(r.pick([1, 1, 2, 3, 4, 58]), i => fixtureSigner(100 + i))
  const committee = committeeOf(signers.map(({ publicKey }) => ({ publicKey, weight: r.pick([1n, 1n, 7n, 2n ** 57n]) })))
  const provenance = { originLogId: logId, originDomainId: r.pick([domainId, 'elsewhere']), createdTxId: fixed(0) }
  const rows = times(r.pick([1, 1, 2, 8]), (i): { typed: ImportedRow; wire: CborVal | null; key: string; value: Uint8Array | null } => {
    if (r.chance(0.15)) {
      const typed: ImportedRow = r.chance(0.5) ? { kind: 'unused', actor: fixed(40 + i), importId: fixed(r.below(255)) } : { kind: 'account', principalId: fixed(40 + i), resourceId: fixed(41), balance: r.pick([1n, 2n ** 128n, 2n ** 256n - 1n]) }
      return { typed, wire: null, ...rowEntry(typed) }
    }
    const base = oddObject(r, 'odd ' + i, { domainId, provenance })
    let object = encodeVersionedObject(base)
    for (let n = r.pick([0, 0, 1, 1, 2, 3]); n > 0; n--) {
      const next = changed(r, object)
      // Nobody can write some down: a map with one key twice, or values deeper than the codec goes
      try { encodeLedgerCbor(next); if (next.tag === 'map') asRecord(next) } catch { continue }
      object = next
    }
    const { objectId, version } = object.tag === 'map' ? asRecord(object) : {}, value = encodeLedgerCbor(object)
    // Under the id it says, if that is one
    const named = { ...base, objectId: objectId?.tag === 'bytes' && objectId.value.length === 32 ? objectId.value : base.objectId, version: version?.tag === 'uint' ? version.value : base.version }
    let whole = named
    try { whole = decodeVersionedObject(object) } catch { /* no engine reads it either */ }
    return { typed: { kind: 'object', object: whole }, wire: object, key: tableKey('objects', toHex(named.objectId)), value }
  }).filter((x, i, all) => all.findIndex(y => y.key === x.key) === i)
  // Never empty, or there would be no root to prove an absence under
  const backend = prollyTablesBackend(), state = new LedgerState(logId, domainId, { ...emptyState(), pending: Object.fromEntries([['objects/' + 'ff'.repeat(32), '00'], ...rows.flatMap(x => x.value ? [[x.key, toHex(x.value)]] : [])] as [string, string][]) }, backend)
  const attestation: ExecutionSignable = { logId, domainId, contractHash: fixed(21), committeeConfigHash: committeeConfigHash(committee), executedThroughMs: r.pick([0n, 5n, 2n ** 53n, U64_MAX]),
    executedInputFrontierHash: fixed(22), executionFrontierHash: fixed(23), domainStateRoot: ledgerStateRoot(state) }
  const certificate = settlementQC(committee, 'execution', m => signers.find(s => s.publicKey === m.pubKey)?.sign(executionAttestationPreimage(attestation)))
  const carried = await Promise.all(rows.map(async ({ typed, wire, key }) => {
    const value: LedgerImport = { attestation, certificate, committee, row: typed, proof: encodeProllyProof(await proveProllyLookup(backend.cas, toHex(attestation.domainStateRoot), utf8(key))) }
    const { row, ...rest } = asRecord(encodeLedgerImport(value.row.kind === 'object' ? { ...value, row: { kind: 'unused', actor: fixed(0), importId: fixed(0) } } : value))
    return { value, bytes: encodeLedgerCbor(record({ ...rest, row: wire === null ? row! : record({ kind: toCbor('object'), object: wire }) })) }
  }))
  return { carried, source: { logId, domainId, committeeConfigHash: attestation.committeeConfigHash } }
}

/** Mints that each stand on one import of a ledger made up from `seed`. The predicate accepts when it sees what is there. */
export async function oddImports(seed: number): Promise<Scenario> {
  // No ledger may be bound to trust itself, so what comes from there is always a stranger's
  const r = random(seed), { carried, source } = await abroad(r), itself = source.domainId === LEDGER.domainId && equalBytes(source.logId, LEDGER.logId), trusted = r.chance(0.5) && !itself
  const tokens = times(8, i => descriptor(alice, 'token ' + i, { supplyPolicy: 'predicate-controlled', policyPredicateRef: telling.ref })).sort((a, b) => bySort(a.resourceId, b.resourceId))
  const s = new Scenario('odd imports ' + seed, { programs: [telling.program], resources: tokens }, { sources: trusted ? [source] : [] })
  const mint = (name: string, all: readonly Carried[]) => {
    const entries = tokens.slice(0, all.length).map(d => ({ resourceId: d.resourceId, amount: 1n })), redeemer = encode(digestOfAll(all.map(x => x.value), () => trusted))
    const plan: IntentPlan = { signers: [alice.principalId], imports: all.map((x, delta) => ({ from: x.value, to: { delta } })),
      deltas: entries.map(entry => ({ entry, direction: 'mint', capability: null, redeemer })), outputs: [{ ownership: owned(alice), resources: entries }] }
    s.run(name, plan, null, { imports: all })
  }
  if (carried.length > 1 && r.chance(0.7)) mint('all rows', carried)
  carried.forEach((x, i) => { mint('row ' + i, [x]) })
  return s
}
