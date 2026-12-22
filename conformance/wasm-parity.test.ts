import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { describe, expect, it } from 'vitest'
import {
  asRecord, decodeLedgerCbor, encodeLedgerCbor, expectTag, record, sha256, toCbor, toHex, U256_MAX, U64_MAX,
} from '@chronolog-ledger/core'
import { evalProgram, staticMaxSteps, Bool, recordTy, variantTy, U64Ty, type Expr } from '@chronolog-ledger/crl-ref'
import { capture, credit, escrow, hold, placeHold, releaseExpired, type IntentPlan } from '@chronolog-ledger/kit'
import { capability, owned, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import {
  assertFloatFreeWasm, CRL_INTERPRETER_SHA256, CrlWasmInterpreter, encodeCrlProgram, encodeCrlRequest, encodeTransitionContext,
  loadDefaultCrlInterpreter, type WasmEvaluation,
} from '@chronolog-ledger/runtime'
import { binary, escrowLedger, invocations, type Invocation } from './interpreter-fixture.js'

// The build must reproduce the committed digest; a self-computed pin would accept any binary.
const wasm = new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)
const fixed = (n: number) => new Uint8Array(32).fill(n)
const lockInvocation = (): Invocation => { const w = escrowLedger(); return invocations(w.ledger, w.lock)[0]! }

function reference({ view, limit, program, redeemer }: Invocation): WasmEvaluation {
  const result = evalProgram(program, view, redeemer, limit)
  expect(result.fuelUsed).toBeLessThanOrEqual(staticMaxSteps(program))
  return result
}

// Interpret the same wire programs in Lean.
function leanEvaluations(cases: Invocation[]): WasmEvaluation[] {
  const cwd = fileURLToPath(new URL('../formal/lean/', import.meta.url))
  const input = encodeLedgerCbor(toCbor(cases.map(c =>
    [encodeCrlProgram(c.program), encodeTransitionContext(c.view), c.limit])))
  const output = execFileSync('lean', ['--run', 'Oracle/Parity.lean'], {
    cwd, env: { ...process.env, LEAN_PATH: cwd + '.lake/build/lib/lean' }, input, encoding: 'utf8',
  })
  return output.trim().split('\n').map((line): WasmEvaluation => {
    const [code, n] = line.split(' ')
    const fuelUsed = BigInt(n!)
    return code === 'accept' ? { ok: true, value: { tag: 'accept' }, fuelUsed } : { ok: false, code: code!, fuelUsed }
  })
}

type RawAbi = { memory: WebAssembly.Memory; alloc(n: number): number; eval_crl(p: number, n: number): bigint; eval_crl_json(p: number, n: number): bigint }
// Each call on a fresh instance, as Chronolog's `chronolog:wasm` invokes it.
function rawCall(exportName: 'eval_crl' | 'eval_crl_json', data: Uint8Array): Uint8Array {
  const abi = new WebAssembly.Instance(new WebAssembly.Module(binary)).exports as unknown as RawAbi
  const ptr = abi.alloc(data.length)
  new Uint8Array(abi.memory.buffer, ptr, data.length).set(data)
  const out = abi[exportName](ptr, data.length)
  return new Uint8Array(abi.memory.buffer, Number(out >> 32n), Number(out & 0xffffffffn)).slice()
}
const jsonText = (s: string) => new TextEncoder().encode(JSON.stringify(s))
function jsonAbi(data: Uint8Array): Uint8Array {
  const text = new TextDecoder().decode(rawCall('eval_crl_json', jsonText(toHex(data))))
  const hex = JSON.parse(text) as string
  expect(hex).toMatch(/^([0-9a-f]{2})*$/)
  return Uint8Array.from(hex.match(/../g) ?? [], h => parseInt(h, 16))
}

function checkParity(cases: Invocation[]) {
  const lean = leanEvaluations(cases)
  expect(lean).toHaveLength(cases.length)
  return cases.map((c,i) => {
    const expected = reference(c)
    expect(lean[i], 'Lean case ' + i).toEqual(expected)
    const actual = wasm.evalProgram(c.program, c.view, c.redeemer, c.limit)
    expect(actual, 'WASM case ' + i).toEqual(expected)
    // The JSON ABI answers byte for byte what the CBOR ABI answers.
    const request = encodeCrlRequest(c.program, c.view, c.redeemer, c.limit)
    expect(toHex(jsonAbi(request)), 'JSON ABI case ' + i).toBe(toHex(rawCall('eval_crl', request)))
    return actual
  })
}

describe('Phase 3 interpreter', () => {
  it('accepts the pinned standalone artifact and a static module with no imports', async () => {
    assertFloatFreeWasm(binary)
    const module = new WebAssembly.Module(binary)
    expect(WebAssembly.Module.imports(module)).toEqual([])
    expect(() => new CrlWasmInterpreter(binary, fixed(0))).toThrow(/SHA-256/)
    const c = lockInvocation()
    for (const runner of [new CrlWasmInterpreter(module), await loadDefaultCrlInterpreter()]) {
      expect(runner.evalProgram(c.program, c.view, c.redeemer, c.limit)).toEqual(reference(c))
    }
  })

  it('rejects float types, locals, unreachable operations and conversions while skipping immediates', () => {
    const header = [0, 97, 115, 109, 1, 0, 0, 0]
    const fn = (body: number[]) => Uint8Array.from([...header, 1, 4, 1, 96, 0, 0, 3, 2, 1, 0,
      10, body.length + 3, 1, body.length + 1, ...body, 11])
    assertFloatFreeWasm(fn([0, 0x41, 0x7d, 0x1a]))
    for (const mutant of [
      Uint8Array.from([...header, 1, 5, 1, 96, 1, 0x7c, 0]),
      fn([1, 1, 0x7d]), fn([0, 0, 0x92, 0x1a]), fn([0, 0, 0xaa, 0x1a]), fn([0, 0, 0xfc, 0, 0x1a]),
    ]) {
      expect(WebAssembly.validate(mutant)).toBe(true)
      expect(() => assertFloatFreeWasm(mutant)).toThrow(/float_forbidden/)
    }
  })

  it('refuses malformed JSON-ABI requests canonically and traps on a refused request buffer', () => {
    const code = (bytes: Uint8Array) => {
      const r = asRecord(decodeLedgerCbor(Uint8Array.from(
        (JSON.parse(new TextDecoder().decode(rawCall('eval_crl_json', bytes))) as string).match(/../g)!, h => parseInt(h, 16))))
      expect(expectTag(r.fuelUsed, 'uint').value).toBe(0n)
      return expectTag(r.code, 'text').value
    }
    const c = lockInvocation()
    const hex = toHex(encodeCrlRequest(c.program, c.view, c.redeemer, c.limit))
    // Uppercase digits, an odd digit count, a bare (unquoted) string and a JSON object are not requests.
    for (const bad of [hex.toUpperCase(), hex.slice(1)]) expect(code(jsonText(bad))).toBe('cbor:invalid')
    expect(code(new TextEncoder().encode(hex))).toBe('cbor:invalid')
    expect(code(new TextEncoder().encode(JSON.stringify({ request: hex })))).toBe('cbor:invalid')
    expect(code(jsonText(''))).toBe('cbor:invalid')
    // The arena cannot hold the request: alloc traps rather than handing out address 0.
    const abi = new WebAssembly.Instance(new WebAssembly.Module(binary)).exports as unknown as RawAbi & { arena_status(): bigint }
    expect(() => abi.alloc(4 << 20)).toThrow(WebAssembly.RuntimeError)
    expect(abi.arena_status() >> 32n).toBe(1n)
  })

  it('returns canonical ABI errors for malformed CBOR and invalid dead branches', () => {
    const instance = new WebAssembly.Instance(new WebAssembly.Module(binary))
    const { memory, alloc, reset, eval_crl } = instance.exports as unknown as {
      memory: WebAssembly.Memory; alloc(n: number): number; reset(): void; eval_crl(p: number, n: number): bigint
    }
    function send(data: Uint8Array) {
      reset()
      const ptr = alloc(data.length)
      new Uint8Array(memory.buffer, ptr, data.length).set(data)
      const out = eval_crl(ptr, data.length)
      const r = asRecord(decodeLedgerCbor(new Uint8Array(memory.buffer, Number(out >> 32n), Number(out & 0xffffffffn))))
      expect(expectTag(r.fuelUsed, 'uint').value).toBe(0n)
      return expectTag(r.code, 'text').value
    }
    expect(send(Uint8Array.of(0x18, 1))).toBe('cbor:invalid')
    expect(send(Uint8Array.of(0xa2, 0, 0, 0, 0))).toBe('cbor:invalid')
    const c = lockInvocation()
    const program = ['chronolog-crl-ast/v2', 1, escrow.datumTy, escrow.redeemerTy,
      ['ite', 'litBool', true, 'accept', 'var', 999]]
    // Type-checking precedes evaluation even on a raw call bypassing encodeProgram.
    const wire = asRecord(toCbor({ program, redeemer: c.redeemer, fuelLimit: 100 }))
    wire.context = decodeLedgerCbor(encodeTransitionContext(c.view))
    expect(send(encodeLedgerCbor(record(wire)))).toBe('type:mismatch')
    for (const redeemer of [Uint8Array.of(0xff), Uint8Array.of(0xf6)]) {
      const expected = reference({ ...c, redeemer })
      expect(expected.ok).toBe(false)
      expect(wasm.evalProgram(c.program, c.view, redeemer, c.limit)).toEqual(expected)
    }
  })

  it('matches Lean and TypeScript for every way an escrow is locked and settled, and at exact fuel cutoffs', () => {
    const { ledger: l, p, deal, lock, buyer, seller, arbiter, other } = escrowLedger()
    const cases: Invocation[] = [], expected: string[] = []
    const run = (plan: IntentPlan, ...outcomes: string[]) => {
      const seen = invocations(l, plan)
      expect(seen).toHaveLength(outcomes.length)
      cases.push(...seen)
      expected.push(...outcomes)
    }
    const no = (code: number) => `predicate:rejected(${code})`
    run(lock, 'accept')
    run({ ...lock, statements: [] }, no(1003))
    const [box] = l.apply(lock), [second] = l.apply(p.lock(p.coins[1]!, deal))
    const [cap] = l.apply({ signers: [arbiter.principalId], outputs: [{ ownership: owned(other), capability: capability(
      { kind: 'ActCap', grantor: arbiter.principalId, scope: 'escrow.release', targetObjectId: null, boundDigest: null }) }] })
    l.now = 300n
    run(p.settle(box!, deal, 'Release', arbiter), 'accept')
    run(p.settle(box!, deal, 'Release', seller), no(1006))
    run({ ...p.settle(box!, deal, 'Release', other), refs: [cap!], uses: [{ capability: cap!, act: box!, amount: 100n }] }, 'accept')
    run(p.settle(box!, deal, 'Refund', seller), 'accept')
    for (const [now, release, refund] of [[499n, 'accept', no(1007)], [500n, no(1005), 'accept'], [501n, no(1005), 'accept']] as const) {
      l.now = now
      run(p.settle(box!, deal, 'Release'), release)
      run(p.settle(box!, deal, 'Refund'), refund)
    }
    l.now = 300n
    const a = p.settle(box!, deal, 'Release'), b = p.settle(second!, deal, 'Release')
    const both: IntentPlan = { signers: [buyer.principalId], inputs: [...a.inputs!, ...b.inputs!], outputs: [...a.outputs!, ...b.outputs!] }
    run(both, 'accept', 'accept')
    run({ ...a, outputs: [{ ...a.outputs![0]!, ownership: owned(other) }] }, no(1008))
    const settled = cases[2]!, exact = reference(settled).fuelUsed
    for (const limit of [0n, exact - 1n, exact]) cases.push({ ...settled, limit })
    expect(checkParity(cases).map(r => r.ok ? 'accept' : r.code)).toEqual([...expected, 'fuel:exhausted', 'fuel:exhausted', 'accept'])
  })

  it('matches Lean and TypeScript for holds paid into accounts', () => {
    const payer = testSigner('payer'), payee = testSigner('payee'), probe = new TestLedger([payer, payee]), ku = probe.descriptor(payer, 'ku')
    const l = new TestLedger([payer, payee], { programs: [hold], resources: [ku], accounts: [{ principalId: payer.principalId, resourceId: ku.resourceId, amount: 50n }] })
    const terms = { payer: payer.principalId, payee: payee.principalId, expiresMs: 2000n }
    const [box] = l.apply(placeHold({ from: payer.principalId, to: payee.principalId, resourceId: ku.resourceId, amount: 30n, expiresMs: 2000n }))
    const taken = capture(box!, terms, 20n), back = releaseExpired(box!, terms, payee.principalId)
    const kept: IntentPlan = { ...back, outputs: [{ ...credit(payee.principalId, ...box!.resources), allocatedTo: box! }] }
    const cases = [...invocations(l, taken), ...invocations(l, { ...taken, signers: [payer.principalId] })]
    l.now = 2000n
    cases.push(...invocations(l, taken), ...invocations(l, back), ...invocations(l, kept))
    expect(checkParity(cases).map(r => r.ok ? 'accept' : r.code)).toEqual(
      ['accept', 'predicate:rejected(1102)', 'predicate:rejected(1103)', 'accept', 'predicate:rejected(1103)'])
  })

  it('matches checked arithmetic options, wide products, SHA blocks and canonical datum decoding', () => {
    const c = lockInvocation()
    const wide = (n: bigint): Expr => ({ tag: 'litU256', n })
    const small = (n: bigint): Expr => ({ tag: 'litU64', n })
    const accept: Expr = { tag: 'accept' }, reject: Expr = { tag: 'reject', code: 42 }
    const test = (cond: Expr): Expr => ({ tag: 'ite', cond, thenE: accept, elseE: reject })
    const match = (scrutinee: Expr, someBody: Expr = accept): Expr =>
      ({ tag: 'matchOption', scrutinee, noneE: reject, someBody })
    const data = new Uint8Array(65).fill(7)
    const ty = recordTy({ aa: U64Ty, b: Bool })
    const variant = variantTy({ Right: U64Ty, Wrong: Bool })
    const payload: Expr = { tag: 'getField', fieldIdx: 0, recE: {
      tag: 'mkRecord', ty, fields: [small(17n), { tag: 'litBool', b: false }],
    } }
    const bodies: Expr[] = [
      match({ tag: 'addChecked', a: wide(U256_MAX), b: wide(1n) }),
      match({ tag: 'mulChecked', a: small(U64_MAX), b: small(2n) }),
      match({ tag: 'subChecked', a: wide(0n), b: wide(1n) }),
      match({ tag: 'divFloor', a: wide(1n), b: wide(0n) }),
      match({ tag: 'decodeDatum', targetTy: U64Ty, bytesE: { tag: 'litBytes', b: Uint8Array.of(24,1), maxLen: 2 } }),
      match({ tag: 'mulDivFloor', a: wide(U256_MAX), b: wide(U256_MAX), denom: wide(U256_MAX) },
        test({ tag: 'eq', a: { tag: 'var', idx: 0 }, b: wide(U256_MAX) })),
      test({ tag: 'eq', a: { tag: 'sha256', bytesE: { tag: 'litBytes', b: data, maxLen: 65 } },
        b: { tag: 'litBytes32', b: sha256(data) } }),
      match({ tag: 'decodeDatum', targetTy: U64Ty, bytesE: { tag: 'encodeCanonical', e: small(U64_MAX) } },
        test({ tag: 'eq', a: { tag: 'widenU64ToU256', e: { tag: 'var', idx: 0 } }, b: wide(U64_MAX) })),
      { tag: 'matchVariant', scrutinee: { tag: 'mkVariant', variantTy: variant, tagIdx: 0, payloadE: payload },
        branches: [test({ tag: 'eq', a: { tag: 'var', idx: 0 }, b: small(17n) }), reject] },
      { tag: 'letBind', e1: { tag: 'emptyVec', elemTy: U64Ty, maxLen: 1 },
        body: test({ tag: 'eq', a: { tag: 'noneOf', innerTy: U64Ty },
          b: { tag: 'vecGet', vecE: { tag: 'var', idx: 0 }, idxE: small(U64_MAX) } }) },
      match({ tag: 'someOf', e: { tag: 'ctxAuthorityCutMs' } },
        test({ tag: 'eq', a: { tag: 'var', idx: 0 }, b: small(c.view.authorityCutMs) })),
      test({ tag: 'eq', a: { tag: 'sha256', bytesE: { tag: 'ctxTxId' } },
        b: { tag: 'litBytes32', b: sha256(c.view.txId) } }),
      test({ tag: 'eq', a: { tag: 'vecLen', vecE: { tag: 'ctxCertifiedExports' } }, b: small(0n) }),
      test({ tag: 'ctxHasCap', principalE: { tag: 'litBytes32', b: fixed(1) },
        capTagE: { tag: 'litBytes', b: fixed(3), maxLen: 64 } }),
    ]
    c.view.caps = [[fixed(1), fixed(3)], [fixed(2), fixed(4)]]
    const results = checkParity(bodies.map(body => ({ ...c, program: { ...escrow, body } })))
    expect(results.map(r => r.ok)).toEqual(bodies.map((_, i) => i >= 5))
  })
})
