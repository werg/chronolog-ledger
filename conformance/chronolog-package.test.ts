import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { assertFloatFreeWasm, CRL_INTERPRETER_REF, encodeCrlRequest } from '@chronolog-ledger/runtime'
import { computeCasHash, instrumentWasmModule, WASM_FUEL_GLOBAL_EXPORT } from '@chronolog/peer-session/kernel'
import { escrowLedger, invocations } from './interpreter-fixture.js'

const wasmBytes = new Uint8Array(readFileSync(new URL(
  '../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)))

/** The pinned interpreter in the Chronolog release the ledger runs on. */
describe('the interpreter in Chronolog', () => {
  it('names the interpreter by the content ref the log registry holds', () => {
    expect('cas:sha256-' + computeCasHash(wasmBytes)).toBe(CRL_INTERPRETER_REF)
  })

  it('keeps the interpreter\'s results under Chronolog\'s instrumentation, with floats forbidden', () => {
    const instrumented = instrumentWasmModule(wasmBytes, { memoryMaxBytes: 64 * 1024 * 1024, forbidFloats: true })
    assertFloatFreeWasm(wasmBytes)
    expect(WebAssembly.Module.imports(new WebAssembly.Module(instrumented.bytes as Uint8Array<ArrayBuffer>))).toEqual([])

    const world = escrowLedger(), { program, view, redeemer, limit } = invocations(world.ledger, world.lock)[0]!
    const request = encodeCrlRequest(program, view, redeemer, limit)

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
})
