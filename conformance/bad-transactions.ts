import {
  encodeEvidence, encodeFinding, encodeLedgerCbor, encodeTransitionIntent, FINDING, rowId, sha256, stepInputHash, stepsRoot, txId, utf8,
  type Capability, type Claim, type IntentBody, type ResourceEntry, type RowTerms, type SignedStatement, type VersionedObject,
} from '@chronolog-ledger/core'
import { bytesTy, encodeProgram, programRef, recordTy, U64Ty, UnitTy, vec, Bool, ObjectView, type Expr, type Program, type Ty } from '@chronolog-ledger/crl-ref'
import { signStatement, type IntentPlan, type NewOutput } from '@chronolog-ledger/kit'
import { capability, owned } from '@chronolog-ledger/kit/testing'
import { alice, bob, bySort, bytesOf, carol, dave, descriptor, encode, fixed, fixtureSigner, genesisObject, LEDGER, Scenario, SIGNERS } from './ledger-fixtures.js'
import { SourceLedger } from './source-ledger.js'

/**
 * Transitions made to take as much work as they can for what they count (`crates/ledger/src/work.rs`), each at
 * its limit in one thing. What they come to is beside the point, but every engine must agree on it. Whoever
 * finds one that takes more for what it counts puts it here, and `work.test.ts` says what that asks for.
 */
const MAX_FUEL = 4_000_000n
const UNIT = encode({ _unit: true }), times = <T>(n: number, f: (i: number) => T) => Array.from({ length: n }, (_, i) => f(i))
const ids = (name: string, n: number) => times(n, i => sha256(utf8(name + ' ' + i))).sort(bySort)
/** Ids that differ only at their ends. */
const close = (n: number, b = 9) => times(n, i => { const x = fixed(b); new DataView(x.buffer).setUint32(28, i); return x })
const nothing: IntentPlan = { signers: [alice.principalId], outputs: [] }

// ---- Programs ----
const t = (b: boolean): Expr => ({ tag: 'litBool', b }), v = (idx: number): Expr => ({ tag: 'var', idx }), accept: Expr = { tag: 'accept' }
const program = (body: Expr, datumTy: Ty = UnitTy, redeemerTy: Ty = UnitTy): Program => ({ version: 1, datumTy, redeemerTy, body })
const flags = vec(Bool, 256), many: Expr = { tag: 'decodeDatum', targetTy: flags, bytesE: { tag: 'litBytes', b: encode(Array(256).fill(true)), maxLen: 259 } }
/** Does `op` 256 times in each of `loops` nested loops: with three until any fuel is gone. `op` may use what `first` made: 0 the last of them, 1 the one before. */
function forever(loops: number, first: readonly Expr[], op: (made: (i: number) => Expr) => Expr): Program {
  const step: Expr = { tag: 'letBind', e1: op(i => v(2 * loops + 1 + i)), body: v(2) }
  const all = times(loops, i => loops - 1 - i).reduce<Expr>((stepBody, k) => ({ tag: 'fold', vecE: v(2 * k), initE: k === 0 ? t(true) : v(1), stepBody }), step)
  const body: Expr = { tag: 'matchOption', scrutinee: many, noneE: accept, someBody: { tag: 'ite', cond: all, thenE: accept, elseE: accept } }
  return program(first.reduceRight<Expr>((body, e1) => ({ tag: 'letBind', e1, body }), body))
}
/** Writes and hashes something of each object that is made, for each that is read, for each that is used up. */
const eachOfEach: Program = (() => {
  const over = (tag: 'ctxInputs' | 'ctxRefInputs' | 'ctxOutputs', initE: Expr, stepBody: Expr): Expr => ({ tag: 'fold', vecE: { tag }, initE, stepBody })
  const field = ObjectView.tag === 'record' ? ObjectView.fields.findIndex(([name]) => name === 'provenance') : -1
  const hash: Expr = { tag: 'sha256', bytesE: { tag: 'encodeCanonical', e: { tag: 'getField', recE: v(0), fieldIdx: field } } }
  return program({ tag: 'ite', cond: { tag: 'eq', a: over('ctxInputs', { tag: 'litBytes32', b: fixed(0) }, over('ctxRefInputs', v(1), over('ctxOutputs', v(1), hash))), b: { tag: 'litBytes32', b: fixed(0) } }, thenE: { tag: 'reject', code: 1 }, elseE: accept })
})()
/** As large as a program may be, of parts that `part` makes, and all of it only checked. */
function filled(part: (i: number) => Expr): Program {
  const join = (from: number, n: number): Expr => n === 1 ? part(from) : { tag: 'and', a: join(from, n >> 1), b: join(from + (n >> 1), n - (n >> 1)) }
  let least = 1, most = 4096
  const of = (n: number) => program({ tag: 'ite', cond: t(true), thenE: accept, elseE: { tag: 'ite', cond: join(0, n), thenE: accept, elseE: accept } })
  const fits = (n: number) => { try { return encodeProgram(of(n)).length <= 32768 } catch { return false } }
  while (most - least > 1) { const n = (least + most) >> 1; if (fits(n)) least = n; else most = n }
  return of(least)
}
const big = (n: bigint): Expr => ({ tag: 'litU256', n }), MOST = 2n ** 256n - 1n, same = (e: Expr): Expr => ({ tag: 'eq', a: e, b: e })
const none = (innerTy: Ty): Expr => ({ tag: 'noneOf', innerTy })
const wide = (inner: Ty, k: number) => recordTy(Object.fromEntries(times(32, i => ['f'.repeat(k) + String.fromCharCode(65 + i), inner])))
const steps = (loops: number): readonly (readonly [string, Program])[] => [
  ['steps: variables', forever(loops, [], () => v(1))],
  ['steps: products', forever(loops, [], () => ({ tag: 'mulChecked', a: big(2n ** 128n - 1n), b: big(2n ** 128n - 1n) }))],
  ['steps: quotients', forever(loops, [], () => ({ tag: 'divFloor', a: big(MOST), b: big(3n) }))],
  ['steps: products divided', forever(loops, [], () => ({ tag: 'mulDivFloor', a: big(MOST), b: big(MOST - 1n), denom: big(MOST) }))],
  ['steps: hashes', forever(loops, [{ tag: 'litBytes', b: new Uint8Array(4096), maxLen: 4096 }], made => ({ tag: 'sha256', bytesE: made(0) }))],
  ['steps: short hashes', forever(loops, [], () => ({ tag: 'sha256', bytesE: { tag: 'litBytes32', b: fixed(1) } }))],
  ['steps: large values made', forever(loops, [], () => ({ tag: 'mkRecord', ty: wide(Bool, 1), fields: times(32, () => t(true)) }))],
  ['steps: large values compared', forever(loops, [{ tag: 'litBytes', b: new Uint8Array(4096), maxLen: 4096 }, { tag: 'litBytes', b: new Uint8Array(4096), maxLen: 4096 }], made => ({ tag: 'eq', a: made(0), b: made(1) }))],
  ['steps: lists written', forever(loops, [], () => ({ tag: 'encodeCanonical', e: v(5) }))],
  ['steps: lists read', forever(loops, [], () => many)],
  ['steps: records read', forever(loops, [{ tag: 'encodeCanonical', e: { tag: 'mkRecord', ty: wide(Bool, 1), fields: times(32, () => t(true)) } }], made => ({ tag: 'decodeDatum', targetTy: wide(Bool, 1), bytesE: made(0) }))],
]
const checks: readonly (readonly [string, Program])[] = [
  ['a program of booleans', filled(() => t(true))],
  ['a program of literals', filled(i => same({ tag: 'litBytes', b: fixed(i).slice(0, 3), maxLen: 3 }))],
  ['a program of types', filled(i => ({ tag: 'eq', a: none(bytesTy(1 + 2 * i)), b: none(bytesTy(1 + 2 * i)) }))],
  ['a program of deep types', filled(i => { let ty: Ty = bytesTy(1 + i); for (let k = 0; k < 6; k++) ty = { tag: 'option', inner: ty }; return same(none(ty)) })],
  ['a program of records', filled(() => same(none(wide(U64Ty, 1))))],
  ['a program of long names', filled(i => same(none(wide(U64Ty, 100 + i))))],
]
function programs(loops: number): Scenario[] {
  const of = (ref: ReturnType<typeof programRef>, fuel: bigint): NewOutput => ({ ownership: { kind: 'ownedByPredicate', predicateRef: ref, paramsDigest: fixed(1), checkOnInit: true }, datum: UNIT, redeemer: UNIT, fuel })
  const run = steps(loops).map(([name, p]) => {
    const s = new Scenario(name, { programs: [p] }, { maxFuel: MAX_FUEL })
    s.run('until the fuel is gone', { ...nothing, outputs: [of(programRef(p), loops === 3 ? 3_900_000n : 10_000n)] }, null)
    return s
  })
  const check = checks.map(([name, p]) => {
    const s = new Scenario(name, { programs: [p] }, { maxFuel: MAX_FUEL, programs: 'open' })
    s.run('run once', { ...nothing, outputs: [of(programRef(p), 10n)] }, null)
    s.run('run for each of 32 outputs', { ...nothing, outputs: times(32, () => of(programRef(p), 10n)) }, null)
    s.run('added once more', { ...nothing, programs: [p] }, null)
    return s
  })
  return [...run, ...check]
}

// ---- Rows ----
function rows(): Scenario[] {
  const money = times(16, i => descriptor(alice, 'money ' + i)).sort((a, b) => bySort(a.resourceId, b.resourceId))
  const art = times(16, i => descriptor(alice, 'art ' + i, { kind: 'non-fungible' })).sort((a, b) => bySort(a.resourceId, b.resourceId))
  const all = (n: bigint): ResourceEntry[] => money.map(d => ({ resourceId: d.resourceId, amount: n }))
  const works = (k: number): ResourceEntry[] => art.map(d => ({ resourceId: d.resourceId, units: ids('unit ' + k, 16) }))
  const datum = encode(new Uint8Array(4093)), full = (name: string, k: number) => genesisObject(name, { ownership: owned(alice), datum, resources: works(k) })
  const objects = times(64, i => full('full ' + i, i)), coins = times(32, i => genesisObject('coins ' + i, { ownership: owned(alice), resources: all(1n) }))
  const small = times(64, i => genesisObject('small ' + i, { ownership: owned(alice) }))
  const bytesDatum = program(accept, bytesTy(4096)), guarded = times(32, i => genesisObject('guarded ' + i, { ownership: { kind: 'ownedByPredicate', predicateRef: programRef(bytesDatum), paramsDigest: fixed(1), checkOnInit: false }, datum: encode(new Uint8Array(1150)) }))
  const accounts = SIGNERS.slice(0, 2).flatMap(s => money.map(d => ({ principalId: s.principalId, resourceId: d.resourceId, amount: 100n })))
  const s = new Scenario('rows', { resources: [...money, ...art], objects: [...objects, ...coins, ...guarded, ...small], accounts, programs: [bytesDatum, eachOfEach] }, { maxFuel: MAX_FUEL })
  const plain = (r: ResourceEntry[], more: Partial<NewOutput> = {}): NewOutput => ({ ownership: owned(bob), resources: r, ...more })
  const branch = (name: string, plan: IntentPlan, edit?: Parameters<Scenario['run']>[3]) => { const b = s.branch(name); b.run(name, plan, null, edit); return b }
  const four = SIGNERS.map(s => s.principalId).sort(bySort)
  return [
    branch('nothing at all', { ...nothing, outputs: [{ ownership: owned(alice) }] }),
    branch('32 objects read that are full', { ...nothing, refs: objects.slice(0, 32) }),
    branch('32 objects moved that are full', { ...nothing, inputs: objects.slice(0, 32).map(object => ({ object })), outputs: times(32, i => plain(works(i), { datum })) }),
    branch('32 objects moved and 32 read', { ...nothing, inputs: objects.slice(0, 32).map(object => ({ object })), refs: objects.slice(32), outputs: times(32, i => plain(works(i), { datum })) }),
    branch('32 objects gone on with', { ...nothing, inputs: objects.slice(0, 32).map(object => ({ object })), outputs: times(32, i => plain(works(i), { datum, ownership: owned(alice), successorOf: objects[i]! })) }),
    branch('a unit too few at the end', { ...nothing, inputs: objects.slice(0, 32).map(object => ({ object })), outputs: times(32, i => plain(works(i).map((e, j) => i === 31 && j === 15 && 'units' in e ? { ...e, units: e.units.slice(1) } : e), { datum })) }),
    branch('32 predicates that see 32 guarded objects', { ...nothing, inputs: guarded.slice(0, 32).map(object => ({ object, redeemer: UNIT, fuel: 5n })), outputs: [] }),
    branch('each of 32 objects made, for each of 32 read, for each of 32 used up', { ...nothing, inputs: small.slice(32).map(object => ({ object })), refs: small.slice(0, 32), outputs: times(32, i => plain([], i ? {} : { ownership: { kind: 'ownedByPredicate', predicateRef: programRef(eachOfEach), paramsDigest: fixed(1), checkOnInit: true }, datum: UNIT, redeemer: UNIT, fuel: 2_900_000n })) }),
    branch('64 accounts, each paid into again and again', { signers: [alice.principalId, bob.principalId].sort(bySort),
      withdrawals: [alice, bob].flatMap(p => money.map(d => ({ principalId: p.principalId, resourceId: d.resourceId, amount: 16n }))).sort((a, b) => bySort(a.principalId, b.principalId) || bySort(a.resourceId, b.resourceId)),
      outputs: times(32, i => ({ ownership: owned([carol, dave][i % 2]!), resources: all(1n), toAccount: true })) }),
    branch('more accounts than it may touch', { ...nothing, outputs: times(32, i => ({ ownership: { kind: 'ownedByPrincipal', principalId: ids('someone', 32)[i]! }, resources: all(1n), toAccount: true })) }),
    branch('datums that name their outputs', { ...nothing, outputs: times(32, () => plain([], { datum: encode(times(100, i => ({ kind: 'outputOrdinal', index: BigInt(i % 32) }))) })) }),
    branch('datums that nearly name their outputs', { ...nothing, outputs: times(32, () => plain([], { datum: encode('outputOrdina'.repeat(341)) })) }),
    branch('everybody signs', { signers: four, outputs: [{ ownership: owned(alice) }] }),
  ]
}
/** Deals (Spec 17 §2) of as many takes, and with terms as long, as there may be. */
function deals(): Scenario[] {
  const money = times(16, i => descriptor(alice, 'money ' + i)), accounts = [alice, bob].flatMap(s => money.map(d => ({ principalId: s.principalId, resourceId: d.resourceId, amount: 10n ** 30n })))
  const s = new Scenario('deals', { resources: money, accounts }, { maxFuel: MAX_FUEL }), both = [alice.principalId, bob.principalId].sort(bySort)
  const long = (of: Uint8Array, least: bigint): RowTerms => ({ by: { kind: 'one', principalId: alice.principalId }, of, per: 2n ** 127n, from: 0n, only: { kind: 'one', principalId: alice.principalId }, bound: true, least, until: { kind: 'day', number: 2n ** 64n - 1n } })
  // Each form differs from the others only at its end, so that telling them apart takes all of it
  const form = (i: number) => long(money[0]!.resourceId, 2n ** 100n + BigInt(i)), of = (i: number) => money[i % 16]!.resourceId
  const lay = (name: string, on: Scenario): Uint8Array[] => {
    let body: IntentBody | undefined
    on.run(name, { ...nothing, takes: times(32, i => ({ from: { owner: alice.principalId, resourceId: of(i) }, amount: 10n ** 20n, to: alice.principalId, laid: { terms: { ...long(of(i + 1), 1n), only: null, by: null, bound: false }, form: form(i) } })) }, null, { edit: b => { body = b } })
    return times(32, i => rowId(txId(body!), i))
  }
  const branch = (name: string, f: (b: Scenario) => void) => { const b = s.branch(name); f(b); return b }
  const buy = (rows: Uint8Array[], wants: number): IntentPlan => ({ signers: [bob.principalId], takes: times(32, i => i < 16
    ? { from: { rowId: rows[i]! }, amount: 1n, by: bob.principalId, to: bob.principalId }
    : { from: { owner: bob.principalId, resourceId: of(i - 15) }, amount: 1n, to: alice.principalId, laid: { terms: form(i - 16), form: null } }),
    wants: times(wants, i => ({ to: bob.principalId, of: of(i), amount: 1n, form: null })) })
  return [
    branch('32 rows laid', b => { lay('32 rows laid', b) }),
    branch('16 rows bought in 16 forms', b => { b.run('bought', buy(lay('laid', b), 16), null) }),
    branch('16 rows bought and one want too much', b => { const p = buy(lay('laid', b), 16); b.run('bought', { ...p, wants: [...p.wants!.slice(1), { ...p.wants![15]!, amount: 2n }] }, null) }),
    branch('32 rows taken back', b => { const rows = lay('laid', b); b.run('back', { ...nothing, takes: rows.map(rowId => ({ from: { rowId }, amount: 10n ** 20n, by: alice.principalId, to: alice.principalId })) }, null) }),
    branch('32 takes from one row, each laid again', b => { const [row] = lay('laid', b); b.run('again', { ...nothing, takes: times(32, i => ({ from: { rowId: row! }, amount: 1n, by: alice.principalId, to: bob.principalId, laid: { terms: form(i), form: form(i + 1) } })) }, null) }),
    branch('32 payments to and fro', b => { b.run('to and fro', { signers: both, takes: times(32, i => { const [x, y] = i < 16 ? [alice, bob] : [bob, alice]; return { from: { owner: x.principalId, resourceId: of(i) }, amount: 5n, to: y.principalId } }) }, null) }),
    branch('32 rows that are not there', b => { b.run('not there', { ...nothing, takes: ids('row', 32).map(rowId => ({ from: { rowId }, amount: 1n, by: alice.principalId, to: alice.principalId })) }, null) }),
  ]
}
function supply(): Scenario[] {
  const art = times(16, i => descriptor(alice, 'art ' + i, { kind: 'non-fungible' })).sort((a, b) => bySort(a.resourceId, b.resourceId)), all = art.map(d => d.resourceId)
  const limits = { total: 10n ** 6n, perTx: null, period: { lengthMs: 1000n, amount: 10n ** 6n } }
  const mint = genesisObject('mint', { ownership: owned(alice), capability: capability(alice, { kind: 'MintCap', resourceIds: all }, { delegationDepth: 8, limits }) })
  const s = new Scenario('supply', { resources: art, objects: [mint] }, { maxFuel: MAX_FUEL }), out: Scenario[] = []
  const entries = all.map((resourceId, i) => ({ resourceId, units: ids('new ' + i, 16) }))
  const a = s.branch('256 units minted'); out.push(a)
  a.run('256 units minted', { ...nothing, refs: [mint], deltas: entries.map(entry => ({ entry, direction: 'mint', capability: mint })), outputs: [{ ownership: owned(alice), resources: entries }] }, null)
  // A line of capabilities, each from the one before, and the last used 32 times over
  const c = s.branch('capabilities'), act = (lineage: Uint8Array[]): Capability => capability(alice,{ kind: 'ActCap', grantor: alice.principalId, scope: 'x'.repeat(64), targetObjectId: null, boundDigest: null }, { delegationDepth: 8 - lineage.length, lineage, limits })
  const [spot] = c.run('something to act on', { ...nothing, outputs: [{ ownership: owned(alice) }] }, null) as [VersionedObject]
  let last: VersionedObject | undefined, lineage: Uint8Array[] = []
  for (let i = 0; i < 9; i++) {
    const [next] = c.run('handed on ' + i, { ...nothing, refs: last ? [last] : [], outputs: [{ ownership: owned(alice), capability: act(lineage) }] }, null)
    if (!next) break
    last = next; lineage = [...lineage, next.objectId]
  }
  c.run('used 16 times', { ...nothing, inputs: [{ object: spot }], refs: [last!], uses: times(16, () => ({ capability: last!, act: spot, amount: 1n })), outputs: [{ ownership: owned(alice) }] }, null)
  c.run('revoked', { ...nothing, revoke: lineage.map(objectId => ({ objectId, version: 0n, capability: act([]) })), outputs: [{ ownership: owned(alice) }] }, null)
  out.push(c)
  const d = s.branch('definitions')
  d.run('8 definitions', { ...nothing, definitions: times(8, i => descriptor(alice, 'more ' + i)) }, null)
  out.push(d)
  return out
}

// ---- Bytes ----
function bytes(): Scenario[] {
  const s = new Scenario('bytes', {}, { maxFuel: MAX_FUEL }), MIB = 1 << 20
  const finding = (f: Parameters<typeof encodeFinding>[0]): SignedStatement => ({ core: { ...LEDGER, typeId: FINDING, signers: [], payload: encodeFinding(f) }, signatures: [] })
  const claim = (count: bigint, root: Uint8Array): Claim => ({ rules: fixed(1), from: fixed(2), fromMs: 0n, to: fixed(3), toMs: 0n, throughMs: 0n, count, steps: root })
  const show = (name: string, f: Parameters<typeof encodeFinding>[0], evidence: Uint8Array) => {
    const b = s.branch(name), x = finding(f)
    b.run(name, { ...nothing, statements: [x], outputs: [{ ownership: owned(alice) }] }, null, { evidence: [evidence] })
    return b
  }
  const leaves = times(MIB / 110 | 0, i => ({ input: utf8(String(i)), after: fixed(i % 256), clockMs: 0n, keysHash: null })), data = encodeEvidence({ kind: 'data', steps: leaves })
  const root = stepsRoot(leaves.map(l => ({ ...l, input: stepInputHash(l.input) })))
  const spoiled = data.slice(); spoiled[spoiled.length - 1]! ^= 0x40
  const raw = (name: string, intent: Uint8Array, statements: Uint8Array[] = []) => { const b = s.branch(name); b.add(name, intent, statements, 'codec:invalid_cbor@0'); return b }
  const tooMany = (name: string, edit: NonNullable<NonNullable<Parameters<Scenario['run']>[3]>['edit']>) => { const b = s.branch(name); b.run(name, { ...nothing, outputs: [{ ownership: owned(alice) }] }, null, { edit }); return b }
  const deep = (n: number, inner: unknown): unknown => n === 0 ? inner : [deep(n - 1, inner)], nest = encode(times(130, () => deep(30, []))).slice(0, 4096)
  const long = signStatement(LEDGER, fixed(5), encode(new Uint8Array(4000)), [alice])
  return [
    show('a mebibyte of steps, shown', { kind: 'data', claim: claim(BigInt(leaves.length), root) }, data),
    show('a mebibyte of steps, wrong at the last byte', { kind: 'data', claim: claim(BigInt(leaves.length), root) }, spoiled),
    show('a mebibyte of steps, one too many', { kind: 'data', claim: claim(BigInt(leaves.length - 1), root) }, data),
    show('a mebibyte carried', { kind: 'carried', input: fixed(1) }, encodeEvidence({ kind: 'carried', transaction: new Uint8Array(MIB - 100) })),
    raw('a mebibyte that is no intent', encode(times(MIB / 9 | 0, () => 2n ** 60n)).slice(0, MIB)),
    raw('a mebibyte that is no statement', encodeLedgerCbor(encodeTransitionIntent(s.signed({ ...nothing, outputs: [{ ownership: owned(alice) }] }))), [encode(new Uint8Array(MIB - 5))]),
    (() => { const b = s.branch('a mebibyte of signers'); b.run('a mebibyte of signers', nothing, null, { tamper: i => ({ ...i, body: { ...i.body, requiredSigners: close(MIB / 34 - 200 | 0) } }) }); return b })(),
    tooMany('a mebibyte of inputs', b => { b.consumedInputs = close(MIB / 110 | 0).map(objectId => ({ holder: fixed(1), objectId, version: 0n })) }),
    tooMany('a mebibyte of revocations', b => { b.revocations = close(MIB / 80 | 0).map(id => ({ id, giver: fixed(1) })) }),
    tooMany('a mebibyte of redeemers', b => { b.redeemersByTarget = times(MIB / 120 | 0, index => ({ target: { kind: 'input' as const, index }, redeemer: UNIT, fuelLimit: 0n })) }),
    tooMany('a mebibyte of one output', b => { b.declaredBounds.maxDatumBytes = 1 << 20; b.proposedOutputs[0]!.datum = encode(new Uint8Array(MIB - 9000)) }),
    tooMany('the deepest datums', b => { b.proposedOutputs = times(32, () => ({ ...b.proposedOutputs[0]!, datum: encode(times(120, () => deep(29, []))) })) }),
    (() => { const b = s.branch('16 statements'); b.run('16 statements', { ...nothing, statements: times(16, i => signStatement(LEDGER, fixed(i), encode(new Uint8Array(4000)), SIGNERS)), outputs: [{ ownership: owned(alice) }] }, null); return b })(),
    (() => { const b = s.branch('statements of a mebibyte'); b.run('statements of a mebibyte', { ...nothing, statements: [{ ...long, core: { ...long.core, payload: encode(new Uint8Array(MIB - 9000)) } }], outputs: [{ ownership: owned(alice) }] }, null); return b })(),
  ]
}
// ---- Other ledgers ----
/** Eight mints, each against what a committee as large as one may be has signed, and only their proofs to tell. */
const members = times(58, i => [fixtureSigner(100 + i), 1n] as [ReturnType<typeof fixtureSigner>, bigint]), abroad = new SourceLedger(fixed(31), 'abroad', members)
const boxes = times(8, i => abroad.object('box ' + i, { ownership: owned(alice), datum: encode(new Uint8Array(4093)) })), attested = abroad.state({ objects: [...boxes, ...times(300, i => abroad.object('other ' + i, { ownership: owned(bob) }))] }, 5n)
function imports(): Scenario[] {
  const any = program(accept), wrapped = times(8, i => descriptor(alice, 'wrapped ' + i, { supplyPolicy: 'predicate-controlled', policyPredicateRef: programRef(any) }))
  const s = new Scenario('imports', { programs: [any], resources: wrapped }, { maxFuel: MAX_FUEL, sources: [abroad.source] })
  const plan = (n: number): IntentPlan => ({ ...nothing, guards: [programRef(any)[1]], imports: boxes.slice(0, n).map((o, i) => ({ from: attested.carry(o).value, to: { delta: i } })),
    deltas: wrapped.slice(0, n).map(d => ({ entry: { resourceId: d.resourceId, amount: 1n }, direction: 'mint' as const, capability: null, redeemer: UNIT, fuel: 5_000n })),
    outputs: wrapped.slice(0, n).map(d => ({ ownership: owned(alice), resources: [{ resourceId: d.resourceId, amount: 1n }] })) })
  return [1, 8].map(n => { const b = s.branch(n + ' imports'); b.run(n + ' imports of the largest committee', plan(n), null, { imports: boxes.slice(0, n).map(o => attested.carry(o)) }); return b })
}
/** Every allowance names as many as it may who can be paid, and the last one is paid last. */
function allowances(): Scenario[] {
  const money = times(16, i => descriptor(bob, 'money ' + i)).sort((a, b) => bySort(a.resourceId, b.resourceId)), to = [...ids('payee', 15), alice.principalId].sort(bySort)
  const cap = genesisObject('allowance', { ownership: owned(alice), capability: capability(bob,{ kind: 'SpendCap', grantor: bob.principalId, resourceIds: money.map(d => d.resourceId), allowedRecipients: to }, { delegationDepth: 1, limits: { total: null, perTx: null, period: null } }) })
  const s = new Scenario('allowances', { resources: money, objects: [cap], accounts: money.map(d => ({ principalId: bob.principalId, resourceId: d.resourceId, amount: 100n })) }, { maxFuel: MAX_FUEL })
  s.run('16 accounts drawn on by one allowance', { ...nothing, refs: [cap], withdrawals: money.map(d => ({ principalId: bob.principalId, resourceId: d.resourceId, amount: 32n })),
    uses: money.map(d => ({ capability: cap, withdraw: bob.principalId, resourceId: d.resourceId })), outputs: times(32, () => ({ ownership: owned(alice), resources: money.map(d => ({ resourceId: d.resourceId, amount: 1n })) })) }, null)
  return [s]
}
/**
 * The most a transition of a checkable ledger may count, to the unit: a program that ends by itself after some 3.9 million
 * steps, and a datum as long as it takes to make the rest up. One that just fits, and the two next to it that do not.
 */
export function brim(): Scenario[] {
  const list = (n: number): Expr => ({ tag: 'litBytes', b: encode(Array(n).fill(true)), maxLen: 259 })
  const over = (n: number, some: Expr): Expr => ({ tag: 'matchOption', scrutinee: { tag: 'decodeDatum', targetTy: flags, bytesE: list(n) }, noneE: t(false), someBody: some })
  const fold = (vecE: Expr, stepBody: Expr): Expr => ({ tag: 'fold', vecE, initE: t(true), stepBody })
  const rounds = (n: number, m: number) => over(n, over(m, over(256, fold(v(2), fold(v(3), fold(v(4), v(0)))))))
  // How many rounds: as many as leave a datum of 1 to 4 KB to make up
  const p = program({ tag: 'ite', cond: { tag: 'and', a: rounds(169, 30), b: rounds(17, 1) }, thenE: accept, elseE: { tag: 'reject', code: 1 } }, bytesTy(4096))
  const s = new Scenario('to the brim', { programs: [p] }, { maxFuel: MAX_FUEL })
  const plan = (fuel: bigint, fill: number): IntentPlan => ({ ...nothing, outputs: [{ ownership: { kind: 'ownedByPredicate', predicateRef: programRef(p), paramsDigest: fixed(1), checkOnInit: true }, datum: encode(new Uint8Array(fill)), redeemer: UNIT, fuel }] })
  const probe = s.branch('probe'); probe.run('probe', plan(3_935_000n, 256), null)
  const used = probe.last!.fuel, before = 2_000n + BigInt(bytesOf(probe.steps[0]!)) + 10_000n + 40_000n, steps = used - before, fill = 256 + Number(MAX_FUEL - used)
  const at = (name: string, fuel: bigint, expected: string) => { const b = s.branch(name); b.run(name, plan(fuel, fill), expected); return b }
  return [at('exactly what it may count', steps, 'accepted'), at('a step short of its end', steps - 1n, 'predicate:fuel_exhausted@5'), at('one more than it may count', steps + 1n, 'bounds:exceeded@1')]
}
/** `loops`: Lean runs a program to its end before it compares the steps with the limit, so it gets one with fewer. */
export const badTransactions = (loops = 3): Scenario[] => [...programs(loops), ...rows(), ...deals(), ...supply(), ...imports(), ...allowances(), ...bytes()]
