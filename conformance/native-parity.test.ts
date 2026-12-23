import { execFileSync } from 'node:child_process'
import { describe, expect, it } from 'vitest'
import { asRecord, decodeLedgerCbor, encodeLedgerCbor, fromHex, record, sha256, toCbor, toHex, U64_MAX, u256ToBytes, utf8, type CborVal } from '@chronolog-ledger/core'
import { Bool, encodeProgram, recordTy, U64Ty, variantTy, type Expr, type Program } from '@chronolog-ledger/crl-ref'
import { accountOf, escrow, ESCROW_REF } from '@chronolog-ledger/kit'
import { alice, bob, fixed, oracle } from './ledger-fixtures.js'
import { lockAndRelease } from './ledger-scenarios.js'
import { inModule, native } from './rust-oracle.js'

/**
 * A program by itself: the evaluator (`crates/crl`) built for this machine and for the program a replica runs, and Lean's, give the same
 * answer in the same number of steps, to sound requests and to any others.
 *
 * `CRL_NATIVE_BIN` puts another build beside them: any program that reads one request a line in hex and writes one response a line, such as crl-core
 * compiled by Rattle (docs/RATTLE.md).
 */
interface Answer { code: string; fuel: number }
const other = process.env.CRL_NATIVE_BIN
function answers(requests: readonly Uint8Array[]): Answer[] {
  // Lean and the build for this machine, which `oracle` compares
  const said = oracle(['crl'], requests) as Answer[]
  requests.forEach((q, i) => { expect(inModule('crl', q), 'module, ' + i).toEqual(said[i]) })
  if (other) execFileSync(other, { input: requests.map(q => toHex(q) + '\n').join(''), encoding: 'utf8', maxBuffer: 64 << 20 }).trimEnd().split('\n').forEach((line, i) => {
    const { code, fuelUsed } = asRecord(decodeLedgerCbor(fromHex(line))), text = code!.tag === 'text' ? code!.value : 'accept'
    expect({ code: /^(cbor:invalid|type:mismatch)$/.test(text) ? 'refused' : text, fuel: fuelUsed!.tag === 'uint' ? Number(fuelUsed!.value) : null }, 'other, ' + i).toEqual(said[i])
  })
  return said
}
/** What the escrow's program sees as the buyer releases it: each value by its place (`crates/crl/src/context.rs`). */
const { box, w } = lockAndRelease(), word = (n: bigint) => u256ToBytes(n), unit = { _unit: true }, account = accountOf(box), of = w.usd.resourceId
const context: CborVal = { tag: 'array', items: [toCbor(['Take', 0n]), toCbor(unit), decodeLedgerCbor(box.datum), ...[fixed(1), sha256(utf8('ledger')), fixed(2), fixed(3), ESCROW_REF[1], 0n, 300n, [], [], [],
  [{ amount: word(100n), by: account, from: ['Balance', of], laidHash: null, resourceId: of, to: ['One', bob.principalId] }], [], [], [],
  [{ balance: [1n, word(100n)], object: [1n, box.objectId], owner: account, paidIn: word(0n), resourceId: of, takenOut: word(100n) }], [alice.principalId], []].map(toCbor)] }
const request = (program: Program, limit = U64_MAX) => encodeLedgerCbor(record({ program: decodeLedgerCbor(encodeProgram(program)), context, redeemer: toCbor(encodeLedgerCbor(toCbor(unit))), fuelLimit: toCbor(limit) }))
const withBody = (body: Expr): Program => ({ version: 1, datumTy: escrow.datumTy, redeemerTy: escrow.redeemerTy, body })
const accept: Expr = { tag: 'accept' }, no: Expr = { tag: 'reject', code: 42 }

describe('a program by itself', () => {
  it('ends at the same step under any limit', () => {
    const [{ code, fuel }] = answers([request(escrow)]) as [Answer]
    expect(code).toBe('accept')
    const full = BigInt(fuel), limits = [0n, 1n, full / 2n, full - 1n, full, full + 1n]
    expect(answers(limits.map(n => request(escrow, n)))).toEqual(limits.map(n => n < full ? { code: 'fuel:exhausted', fuel: Number(n) } : { code, fuel }))
    expect(answers([accept, { tag: 'reject', code: 0xffff_ffff } as Expr].map(body => request(withBody(body)))).map(a => a.code)).toEqual(['accept', 'predicate:rejected(4294967295)'])
  })

  it('reckons as it should at the edges', () => {
    const wide = (n: bigint): Expr => ({ tag: 'litU256', n }), small = (n: bigint): Expr => ({ tag: 'litU64', n }), v0: Expr = { tag: 'var', idx: 0 }, MOST = 2n ** 256n - 1n
    const test = (cond: Expr): Expr => ({ tag: 'ite', cond, thenE: accept, elseE: no }), is = (a: Expr, b: Expr) => test({ tag: 'eq', a, b })
    const some = (scrutinee: Expr, someBody: Expr = accept): Expr => ({ tag: 'matchOption', scrutinee, noneE: no, someBody })
    const bytes = (b: Uint8Array): Expr => ({ tag: 'litBytes', b, maxLen: b.length }), long = new Uint8Array(65).fill(7), pair = recordTy({ aa: U64Ty, b: Bool }), either = variantTy({ Right: U64Ty, Wrong: Bool })
    const none: Expr[] = [{ tag: 'addChecked', a: wide(MOST), b: wide(1n) }, { tag: 'mulChecked', a: small(U64_MAX), b: small(2n) }, { tag: 'subChecked', a: wide(0n), b: wide(1n) }, { tag: 'divFloor', a: wide(1n), b: wide(0n) },
      // 1 in two bytes
      { tag: 'decodeDatum', targetTy: U64Ty, bytesE: bytes(Uint8Array.of(24, 1)) }]
    const yes: Expr[] = [
      some({ tag: 'mulDivFloor', a: wide(MOST), b: wide(MOST), denom: wide(MOST) }, is(v0, wide(MOST))),
      is({ tag: 'sha256', bytesE: bytes(long) }, { tag: 'litBytes32', b: sha256(long) }),
      some({ tag: 'decodeDatum', targetTy: U64Ty, bytesE: { tag: 'encodeCanonical', e: small(U64_MAX) } }, is({ tag: 'widenU64ToU256', e: v0 }, wide(U64_MAX))),
      { tag: 'matchVariant', scrutinee: { tag: 'mkVariant', variantTy: either, tagIdx: 0, payloadE: { tag: 'getField', fieldIdx: 0, recE: { tag: 'mkRecord', ty: pair, fields: [small(17n), { tag: 'litBool', b: false }] } } }, branches: [is(v0, small(17n)), no] },
      { tag: 'letBind', e1: { tag: 'emptyVec', elemTy: U64Ty, maxLen: 1 }, body: is({ tag: 'noneOf', innerTy: U64Ty }, { tag: 'vecGet', vecE: v0, idxE: small(U64_MAX) }) },
      is({ tag: 'vecLen', vecE: { tag: 'ctxImports' } }, small(0n)),
      { tag: 'ite', cond: { tag: 'ctxHasCap', principalE: { tag: 'litBytes32', b: fixed(1) }, capTagE: { tag: 'litBytes', b: fixed(3), maxLen: 64 } }, thenE: no, elseE: accept },
    ]
    expect(answers([...none.map(e => some(e)), ...yes].map(body => request(withBody(body)))).map(a => a.code)).toEqual([...none.map(() => 'predicate:rejected(42)'), ...yes.map(() => 'accept')])
  })

  it('is refused if it holds a number past 2^32 - 1, though a machine could hold that', () => {
    // The encoder refuses such a program, so the largest one is made larger by hand
    const good = toHex(request(withBody({ tag: 'reject', code: 0xffff_ffff }), 100n)), largest = '1affffffff'
    expect(good.split(largest)).toHaveLength(2)
    expect(answers(['1b0000000100000000', '1bffffffffffffffff'].map(more => fromHex(good.replace(largest, more))))).toEqual([{ code: 'refused', fuel: 0 }, { code: 'refused', fuel: 0 }])
  })

  it('is refused alike when cut short, made longer or of another shape, and decided alike after any one bit', () => {
    const good = request(escrow), odd = [new Uint8Array([0xa0]), new Uint8Array([0xff]), good.slice(0, -1), Uint8Array.from([...good, 0]), Uint8Array.of(0x18, 1), Uint8Array.of(0xa2, 0, 0, 0, 0)]
    expect(new Set(answers(odd).map(a => a.code))).toEqual(new Set(['refused']))
    const flipped = Array.from({ length: 400 }, (_, i) => { const at = Math.floor(i * good.length / 400), q = good.slice(); q[at]! ^= 1 << i % 8; return q })
    expect(new Set(answers(flipped).map(a => a.code)).size).toBeGreaterThan(2)
  })

  // Random types and bodies, numbers at their edges, and sound requests with one thing changed (`crates/ledger/oracle/src/programs.rs`).
  // `CRL_SEEDS=1000000:50000` starts at another number and makes more.
  it('is decided alike to the last step though nobody would write it', async () => {
    const [first, count] = (process.env.CRL_SEEDS ?? '1:4000').split(':').map(Number) as [number, number], base = request(escrow), seen: Record<string, number> = {}
    for (let at = 0; at < count; at += 500) {
      const seeds = Array.from({ length: Math.min(500, count - at) }, (_, i) => first + at + i)
      for (const { code } of answers(native('crl-request', seeds.map(seed => encodeLedgerCbor(toCbor([BigInt(seed), base])))).map(fromHex))) { const k = code.split('(')[0]!; seen[k] = (seen[k] ?? 0) + 1 }
      await new Promise<void>(done => { setImmediate(done) })
    }
    console.info('programs made up', JSON.stringify(seen), 'of', count)
    for (const k of ['accept', 'predicate:rejected', 'fuel:exhausted', 'refused']) expect(seen[k], k).toBeGreaterThan(count / 100)
  }, 240_000)
})
