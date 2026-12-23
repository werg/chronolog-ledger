import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { checkProgram, evalProgram, MAX_ENCODED_PROGRAM_BYTES, MAX_TX_STATEMENTS, MAX_TX_ACCOUNTS, ObjectView, staticMaxSteps, UnitTy, variantTy, recordTy, Bool, type Expr, type Program, type TransitionContext, type Val } from '@chronolog-ledger/crl-ref'
import { escrow } from '@chronolog-ledger/kit'
import {
  CRL_ARENA_EXHAUSTED, CRL_INTERPRETER_SHA256, CrlWasmInterpreter, encodeCrlRequest, encodeTransitionContext,
} from '@chronolog-ledger/runtime'
import { escrowLedger, invocations } from './interpreter-fixture.js'

/** The interpreter's fixed arena (crates/crl-interpreter/src/lib.rs CAPACITY). */
const ARENA_BYTES = 2816 * 1024
const binary = new Uint8Array(readFileSync(new URL(
  '../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)))
const wasm = new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)

const world = escrowLedger(), { view: small, redeemer } = invocations(world.ledger, world.lock)[0]!
const fixed = (n: number) => new Uint8Array(32).fill(n)

/**
 * Contexts of an escrow lock filled to the 64 KiB limit. Not every collection fits at its maximum
 * length at once: one has 32 of every object and as many accounts as fit, the other 64 accounts and as
 * many objects as fit. Then the datums grow into what is left.
 */
function largestContexts(): TransitionContext[] {
  const withDatum = (v: Val, n: number): Val => {
    if (v.tag !== 'record') throw new Error('expected a record view')
    return { ...v, fields: v.fields.map((f, i) => v.names[i] === 'datumBytes' ? { tag: 'bytes', b: new Uint8Array(n).fill(7) } : f) }
  }
  const input = small.inputs[0]!, output = small.outputs[0]!
  const id = (n: number): Val => ({ tag: 'bytes32', b: fixed(n) }), max: Val = { tag: 'u256', n: 2n ** 256n - 1n }
  const account: Val = { tag: 'record', names: ['balance', 'object', 'owner', 'paidIn', 'resourceId', 'takenOut'], fields: [{ tag: 'some', value: max }, { tag: 'some', value: id(7) }, id(8), max, id(9), max] }
  const filled = (objects: number, accounts: number, datum: number): TransitionContext => ({ ...small, inputs: Array(objects).fill(withDatum(input, datum)), refInputs: Array(objects).fill(withDatum(input, datum)),
    outputs: Array(objects).fill(withDatum(output, datum)), signers: Array(16).fill(fixed(5)), statements: Array(MAX_TX_STATEMENTS).fill(small.statements[0]!), accounts: Array(accounts).fill(account) })
  const fits = (ctx: TransitionContext) => { try { encodeTransitionContext(ctx); return true } catch { return false } }
  const most = (make: (n: number) => TransitionContext, from: number, by = 1) => {
    for (let n = from; n > 0; n -= by) if (fits(make(n))) return n
    throw new Error('no context fits')
  }
  const accounts = most(n => filled(32, n, 0), MAX_TX_ACCOUNTS), objects = most(n => filled(n, MAX_TX_ACCOUNTS, 0), 32)
  return ([[32, accounts], [objects, MAX_TX_ACCOUNTS]] as const).map(([o, a]) => filled(o, a, most(n => filled(o, a, n), 4096)))
}
const large = largestContexts()

const accept: Expr = { tag: 'accept' }, reject: Expr = { tag: 'reject', code: 1 }
const program = (body: Expr): Program => ({ version: 1, datumTy: escrow.datumTy, redeemerTy: escrow.redeemerTy, body })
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
  ['escrow', escrow],
  ['4096-node boolean tree', program({ tag: 'ite', cond: sized(4093), thenE: accept, elseE: reject })],
  ['type-heavy untaken branches', largest(n => program(typeHeavy(n)))],
  ['literal-heavy untaken branches', largest(n => program(literalBranches(n)))],
  ['three nested folds over 32 x 32 x 32 views', program(nestedFolds)],
]

describe('CRL interpreter arena', () => {
  it('keeps every checked program within the arena on the largest context, with the measured margin', () => {
    for (const ctx of large) expect(encodeTransitionContext(ctx).length).toBeGreaterThan(65_000)
    for (const [label, p] of extremes) {
      const bounds = checkProgram(p)
      for (const ctx of [small, ...large]) {
        const limit = staticMaxSteps(p)
        const request = encodeCrlRequest(p, ctx, redeemer, limit)
        const got = wasm.evalProgram(p, ctx, redeemer, limit)
        const { exhausted, highWaterBytes } = wasm.arenaStatus()
        console.log([label, ctx === small ? 'small' : `large, ${ctx.accounts.length} accounts`, 'request', request.length, 'scratch',
          bounds.maxScratchBytes, 'nodes', bounds.nodes, 'high-water', highWaterBytes, (highWaterBytes / ARENA_BYTES).toFixed(3)].join(' '))
        expect(exhausted).toBe(false)
        expect(got).toEqual(evalProgram(p, ctx, redeemer, limit))
        expect(highWaterBytes).toBeLessThan(ARENA_BYTES / 2)
      }
    }
  })

  it('refuses a program over the encoded-size bound in every evaluator, before the arena', () => {
    const oversized = program(literalBranches(32))
    expect(() => checkProgram(oversized)).toThrow(/program size/)
    expect(() => checkProgram(program(literalBranches(4)))).toThrow(/program size/)
    expect(checkProgram(program(literalBranches(3))).maxScratchBytes).toBeLessThan(MAX_ENCODED_PROGRAM_BYTES)
    const reference = evalProgram(oversized, small, redeemer, 100000n)
    expect(reference.ok).toBe(false)
    expect(wasm.evalProgram(oversized, small, redeemer, 100000n)).toEqual(reference)
  })

  it('turns arena exhaustion into a deterministic refusal charged the whole fuel limit', () => {
    const request = encodeCrlRequest(escrow, small, redeemer, 5000n)
    // Reading a request takes no memory for its parts, so only a request that is too large itself exhausts it
    const zeros = new Uint8Array(5 + 200000)
    zeros.set([0x9a, 0x00, 0x03, 0x0d, 0x40])
    expect(wasm.evalRequest(zeros, 5000n)).toEqual({ ok: false, code: 'type:mismatch', fuelUsed: 0n })
    expect(wasm.arenaStatus().highWaterBytes).toBeLessThan(300_000)
    const tooLarge = new Uint8Array(ARENA_BYTES + 1)
    const expected = { ok: false, code: CRL_ARENA_EXHAUSTED, fuelUsed: 5000n }
    for (let i = 0; i < 2; i++) {
      expect(wasm.evalRequest(tooLarge, 5000n)).toEqual(expected)
      expect(wasm.arenaStatus().exhausted).toBe(true)
      // The same instance then evaluates an ordinary request exactly as before.
      expect(wasm.evalRequest(request, 5000n)).toEqual(evalProgram(escrow, small, redeemer, 5000n))
      expect(wasm.arenaStatus().exhausted).toBe(false)
    }
    const fresh = new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)
    expect(fresh.evalRequest(tooLarge, 5000n)).toEqual(expected)
    expect(fresh.arenaStatus().highWaterBytes).toBe(wasm.evalRequest(tooLarge, 5000n) && wasm.arenaStatus().highWaterBytes)
  })
})
