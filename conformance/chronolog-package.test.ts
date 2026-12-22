import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { concatBytes, principalId, sha256, toHex, txId, uint32be, utf8, verifyMLDSA65Sync } from '@chronolog-ledger/core'
import { escrow_v1, materializeOutputs, predicateContext, readObject } from '@chronolog-ledger/ledger-program'
import { assertFloatFreeWasm, CRL_INTERPRETER_REF, encodeCrlRequest } from '@chronolog-ledger/runtime'
import { DEFAULT_RUNTIME_MANIFEST, mldsa65PublicKeyFromSeedSync, signMLDSA65Sync } from '@chronolog/peer-session'
import { computeCasHash, instrumentWasmModule, WASM_FUEL_GLOBAL_EXPORT } from '@chronolog/peer-session/kernel'
import { batchContext, makeAgreement, makeFund, makeGenesis } from './ledger-fixtures.js'

/** What the ledger relies on in the published Chronolog package it pins (`@chronolog/peer-session`). */
const PACKAGE = new URL('../packages/core/node_modules/@chronolog/peer-session/', import.meta.url)
const VERSION = '0.3.1'
const SOURCE = 'ad53cdfe1011a786367b5779a118616c53731f7e'
const REPOSITORY = new URL('../', import.meta.url)

const wasmBytes = new Uint8Array(readFileSync(new URL(
  '../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)))

/** Deterministic test bytes: SHA-256 of a label and counter. */
const bytesAt = (label: string, i: number) => sha256(concatBytes(utf8(label), uint32be(i)))

describe('the pinned Chronolog package', () => {
  it('is the release every workspace package pins, built from a clean tree', () => {
    expect(JSON.parse(readFileSync(new URL('package.json', PACKAGE), 'utf8')).version).toBe(VERSION)
    expect(JSON.parse(readFileSync(new URL('provenance.json', PACKAGE), 'utf8'))).toMatchObject({ source: SOURCE, dirty: false })
    for (const pkg of ['packages/core', 'packages/ledger-program', 'packages/runtime', 'conformance', 'examples/escrow-demo', 'examples/committee-demo'])
      expect(JSON.parse(readFileSync(new URL(pkg + '/package.json', REPOSITORY), 'utf8')).dependencies['@chronolog/peer-session'], pkg).toBe(VERSION)
  })

  it('names the interpreter by the content ref the log registry holds', () => {
    expect('cas:sha256-' + computeCasHash(wasmBytes)).toBe(CRL_INTERPRETER_REF)
    expect(DEFAULT_RUNTIME_MANIFEST.builtins).toMatchObject({ 'chronolog:wasm': 'wasm@1', 'chronolog:crypto': 'crypto@5' })
  })

  it('verifies ML-DSA-65 signatures, and refuses altered and misdirected ones', () => {
    for (let k = 0; k < 3; k++) {
      const seed = bytesAt('signer', 10 + k), key = mldsa65PublicKeyFromSeedSync(seed), wrong = mldsa65PublicKeyFromSeedSync(bytesAt('signer', 20 + k))
      expect(toHex(principalId(key))).toMatch(/^[0-9a-f]{64}$/)
      for (const length of [0, 1, 32, 1000]) {
        const msg = Uint8Array.from({ length }, (_, i) => bytesAt('msg', k * 1000 + i)[0]!)
        const sig = signMLDSA65Sync(seed, msg)
        expect(verifyMLDSA65Sync(key, msg, sig)).toBe(true)
        expect(verifyMLDSA65Sync(wrong, msg, sig)).toBe(false)
        expect(verifyMLDSA65Sync(key, concatBytes(msg, Uint8Array.of(0)), sig)).toBe(false)
        for (const at of [0, 47, 48, 700, 2000, 3247, 3248, 3300, 3308]) {
          const altered = new Uint8Array(sig)
          altered[at] = altered[at]! ^ 0x10
          expect(verifyMLDSA65Sync(key, msg, altered), `byte ${at}`).toBe(false)
        }
      }
    }
  })

  it('keeps the interpreter\'s results under Chronolog\'s instrumentation, with floats forbidden', () => {
    const instrumented = instrumentWasmModule(wasmBytes, { memoryMaxBytes: 64 * 1024 * 1024, forbidFloats: true })
    assertFloatFreeWasm(wasmBytes)
    expect(WebAssembly.Module.imports(new WebAssembly.Module(instrumented.bytes as Uint8Array<ArrayBuffer>))).toEqual([])

    const agreement = makeAgreement()
    const ctx = batchContext({ agreements: [agreement] })
    const init = makeFund(agreement), b = init.body, r = b.redeemersByTarget[0]!
    const state = makeGenesis(agreement)
    const view = predicateContext(b, ctx, txId(b), b.consumedInputs.map(x => readObject(state, x, true)),
      materializeOutputs(b), [], [], r.target, escrow_v1, r.redeemer, true)
    const request = encodeCrlRequest(escrow_v1, view, r.redeemer, r.fuelLimit)

    const run = (bytes: Uint8Array<ArrayBuffer>, fuel?: bigint) => {
      const exports = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports as Record<string, unknown> & {
        memory: WebAssembly.Memory; alloc(n: number): number; reset(): void; eval_crl(p: number, n: number): bigint
      }
      if (fuel !== undefined) (exports[WASM_FUEL_GLOBAL_EXPORT] as WebAssembly.Global).value = fuel
      exports.reset()
      const ptr = exports.alloc(request.length)
      new Uint8Array(exports.memory.buffer, ptr, request.length).set(request)
      const out = BigInt.asUintN(64, exports.eval_crl(ptr, request.length))
      return new Uint8Array(exports.memory.buffer, Number(out >> 32n), Number(out & 0xffffffffn)).slice()
    }
    const plain = run(wasmBytes)
    expect(run(instrumented.bytes as Uint8Array<ArrayBuffer>, 1n << 40n)).toEqual(plain)
    expect(() => run(instrumented.bytes as Uint8Array<ArrayBuffer>, 10n)).toThrow()
  })

  it('refuses float modules when floats are forbidden, as the ledger\'s own gate does', () => {
    // One function: (f64.const 0) drop.
    const floatOp = Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0, 1, 4, 1, 96, 0, 0, 3, 2, 1, 0, 5, 4, 1, 1, 1, 1,
      10, 14, 1, 12, 0, 0x44, 0, 0, 0, 0, 0, 0, 0, 0, 0x1a, 0x0b)
    expect(WebAssembly.validate(floatOp)).toBe(true)
    expect(() => instrumentWasmModule(floatOp, { memoryMaxBytes: 65536 })).not.toThrow()
    expect(() => instrumentWasmModule(floatOp, { memoryMaxBytes: 65536, forbidFloats: true })).toThrow()
    expect(() => assertFloatFreeWasm(floatOp)).toThrow(/float_forbidden/)
  })
})
