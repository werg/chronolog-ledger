import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { txId } from '@chronolog-ledger/core'
import {
  checkProgram, escrow_v1, evalProgram, materializeOutputs, MAX_ENCODED_PROGRAM_BYTES, ObjectView, predicateContext,
  staticMaxSteps, U64Ty, UnitTy, variantTy, bytesTy, recordTy, vec, Bool,
  type BatchContext, type Expr, type Program, type TransitionContext, type Val,
} from '@chronolog-ledger/crl-ref'
import {
  CRL_ARENA_EXHAUSTED, CRL_INTERPRETER_SHA256, CrlWasmInterpreter, encodeCrlRequest, encodeTransitionContext,
} from '@chronolog-ledger/runtime'
import { fixed, makeAgreement, makeAuthority, makeFoldConfig, makeFund, makeGenesis } from './ledger-fixtures.js'

/** The interpreter's fixed arena (crates/crl-interpreter/src/lib.rs CAPACITY). */
const ARENA_BYTES = 2816 * 1024
const binary = new Uint8Array(readFileSync(new URL(
  '../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)))
const wasm = new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)

const agreement = makeAgreement(), authority = makeAuthority()
const batch: BatchContext = {
  ...makeFoldConfig([authority]), authority, authorityCut: authority, height: 1n, batchIndex: 0,
  factId: fixed(16), effectiveTimeMs: 200n, remainingStatementFuel: 120000n,
  orderingMode: 'settled-sequence', agreements: [agreement],
}
const init = makeFund(agreement), state = makeGenesis(agreement)
const body = init.body, r = body.redeemersByTarget[0]!
const small = predicateContext(body, batch, txId(body), body.consumedInputs.map(ref => state.read(ref, true)),
  materializeOutputs(body), [], [], r.target, escrow_v1, r.redeemer, true)

/** The GV-09 context with every collection at its maximum length and datums grown toward the 64 KiB limit. */
function largestContext(): TransitionContext {
  const withDatum = (v: Val, n: number): Val => {
    if (v.tag !== 'record') throw new Error('expected a record view')
    return { ...v, fields: v.fields.map((f, i) => v.names[i] === 'datumBytes' ? { tag: 'bytes', b: new Uint8Array(n).fill(7) } : f) }
  }
  const input = small.inputs[0]!, output = small.outputs[0]!
  for (let n = 4096; n > 0; n -= 16) {
    const ctx = { ...small, inputs: Array(32).fill(withDatum(input, n)), refInputs: Array(32).fill(withDatum(input, n)),
      outputs: Array(32).fill(withDatum(output, n)), signers: Array(16).fill(fixed(5)) }
    try { encodeTransitionContext(ctx); return ctx } catch { /* too large; shrink the datums */ }
  }
  throw new Error('no context fits')
}
const large = largestContext()

const accept: Expr = { tag: 'accept' }, reject: Expr = { tag: 'reject', code: 1 }
const program = (body: Expr): Program => ({ version: 1, datumTy: escrow_v1.datumTy, redeemerTy: escrow_v1.redeemerTy, body })
const and = (a: Expr, b: Expr): Expr => ({ tag: 'and', a, b })
const tree = (depth: number): Expr => depth === 0 ? { tag: 'litBool', b: true } : and(tree(depth - 1), tree(depth - 1))
/** A boolean tree of exactly `nodes` nodes (odd), with depth logarithmic in its size. */
const sized = (nodes: number): Expr => {
  if (nodes === 1) return { tag: 'litBool', b: true }
  const left = Math.floor((nodes - 1) / 2) | 1
  return and(sized(left), sized(nodes - 1 - left))
}
/** The largest n ≤ 32 for which make(n) passes the checker. */
function largest(make: (n: number) => Program): Program {
  let n = 0
  while (n < 32) { try { checkProgram(make(n + 1)); n++ } catch { break } }
  return make(n)
}
const v32 = variantTy(Object.fromEntries(Array.from({ length: 32 }, (_, i) => ['c' + String(i).padStart(2, '0'), UnitTy])))
const unit: Expr = { tag: 'mkRecord', ty: UnitTy, fields: [{ tag: 'litBool', b: true }] }
const lit = (k: number): Expr => ({ tag: 'litBytes', b: new Uint8Array(4096).fill(k), maxLen: 4096 })
const literalBranches = (n: number): Expr => ({ tag: 'matchVariant',
  scrutinee: { tag: 'mkVariant', variantTy: v32, tagIdx: 0, payloadE: unit },
  branches: Array.from({ length: 32 }, (_, i) => i < n ? { tag: 'ite', cond: { tag: 'eq', a: lit(i), b: lit(i) },
    thenE: accept, elseE: reject } as Expr : accept) })
const wideTy = recordTy(Object.fromEntries(Array.from({ length: 32 }, (_, i) =>
  ['f' + String(i).padStart(2, '0'), recordTy(Object.fromEntries(Array.from({ length: 12 }, (_, j) => ['g' + j, Bool])))])))
const typeHeavy = (n: number): Expr => n === 0 ? accept : { tag: 'ite',
  cond: { tag: 'eq', a: { tag: 'vecLen', vecE: { tag: 'emptyVec', elemTy: wideTy, maxLen: 1 } }, b: { tag: 'litU64', n: 0n } },
  thenE: typeHeavy(n - 1), elseE: reject }
const provenance = ObjectView.tag === 'record' ? ObjectView.fields.findIndex(([k]) => k === 'provenance') : -1
const hashOf = (e: Expr): Expr => ({ tag: 'sha256', bytesE: { tag: 'encodeCanonical', e } })
const innermost: Expr = hashOf({ tag: 'getField', recE: { tag: 'var', idx: 0 }, fieldIdx: provenance })
const nestedFolds: Expr = { tag: 'ite', cond: { tag: 'eq', b: { tag: 'litBytes32', b: fixed(0) }, a: { tag: 'fold',
  vecE: { tag: 'ctxInputs' }, initE: { tag: 'litBytes32', b: fixed(0) }, stepBody: { tag: 'fold',
    vecE: { tag: 'ctxRefInputs' }, initE: { tag: 'var', idx: 1 }, stepBody: { tag: 'fold',
      vecE: { tag: 'ctxOutputs' }, initE: { tag: 'var', idx: 1 }, stepBody: innermost } } } }, thenE: reject, elseE: accept }

/** Programs at the static limits: items, types, literal bytes and nested-fold scratch. */
const extremes: [string, Program][] = [
  ['escrow_v1', escrow_v1],
  ['4096-node boolean tree', program({ tag: 'ite', cond: sized(4093), thenE: accept, elseE: reject })],
  ['type-heavy untaken branches', largest(n => program(typeHeavy(n)))],
  ['literal-heavy untaken branches', largest(n => program(literalBranches(n)))],
  ['three nested folds over 32 x 32 x 32 views', program(nestedFolds)],
]

describe('CRL interpreter arena', () => {
  it('keeps every checked program within the arena on the largest context, with the measured margin', () => {
    expect(encodeTransitionContext(large).length).toBeGreaterThan(60000)
    for (const [label, p] of extremes) {
      const bounds = checkProgram(p)
      for (const ctx of [small, large]) {
        const limit = staticMaxSteps(p)
        const request = encodeCrlRequest(p, ctx, r.redeemer, limit)
        const got = wasm.evalProgram(p, ctx, r.redeemer, limit)
        const { exhausted, highWaterBytes } = wasm.arenaStatus()
        console.log([label, ctx === large ? 'large' : 'small', 'request', request.length, 'scratch',
          bounds.maxScratchBytes, 'nodes', bounds.nodes, 'high-water', highWaterBytes, (highWaterBytes / ARENA_BYTES).toFixed(3)].join(' '))
        expect(exhausted).toBe(false)
        expect(got).toEqual(evalProgram(p, ctx, r.redeemer, limit))
        expect(highWaterBytes).toBeLessThan(ARENA_BYTES / 2)
      }
    }
  })

  it('refuses a program over the encoded-size bound in every evaluator, before the arena', () => {
    const oversized = program(literalBranches(32))
    expect(() => checkProgram(oversized)).toThrow(/program size/)
    expect(() => checkProgram(program(literalBranches(4)))).toThrow(/program size/)
    expect(checkProgram(program(literalBranches(3))).maxScratchBytes).toBeLessThan(MAX_ENCODED_PROGRAM_BYTES)
    const reference = evalProgram(oversized, small, r.redeemer, 100000n)
    expect(reference.ok).toBe(false)
    expect(wasm.evalProgram(oversized, small, r.redeemer, 100000n)).toEqual(reference)
  })

  it('turns arena exhaustion into a deterministic refusal charged the whole fuel limit', () => {
    const request = encodeCrlRequest(escrow_v1, small, r.redeemer, 5000n)
    // A canonical CBOR array of 200,000 zeros: 200 KB on the wire, millions of bytes once decoded.
    const zeros = new Uint8Array(5 + 200000)
    zeros.set([0x9a, 0x00, 0x03, 0x0d, 0x40])
    const tooLarge = new Uint8Array(ARENA_BYTES + 1)
    const expected = { ok: false, code: CRL_ARENA_EXHAUSTED, fuelUsed: 5000n }
    for (const garbage of [zeros, tooLarge, zeros]) {
      expect(wasm.evalRequest(garbage, 5000n)).toEqual(expected)
      expect(wasm.arenaStatus().exhausted).toBe(true)
      // The same instance then evaluates an ordinary request exactly as before.
      expect(wasm.evalRequest(request, 5000n)).toEqual(evalProgram(escrow_v1, small, r.redeemer, 5000n))
      expect(wasm.arenaStatus().exhausted).toBe(false)
    }
    const fresh = new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)
    expect(fresh.evalRequest(zeros, 5000n)).toEqual(expected)
    expect(fresh.arenaStatus().highWaterBytes).toBe(wasm.evalRequest(zeros, 5000n) && wasm.arenaStatus().highWaterBytes)
  })
})
