/// <reference lib="dom" />
import {
  asRecord, bytes, decodeLedgerCbor, encodeLedgerCbor, equalBytes, expectTag, fromHex,
  HostFaultError, record, sha256, U64_MAX, uint, type Bytes32, type CborVal,
} from '@chronolog-ledger/core'
import {
  encodeProgram as encodeCrlProgram, encodeTransitionContext,
  type MeteredEvaluation, type Program, type TransitionContext, type runProgram,
} from '@chronolog-ledger/crl-ref'

export { encodeCrlProgram, encodeTransitionContext }

function forbidden(): never { throw new TypeError('float_forbidden') }
function unsupported(): never { throw new TypeError('invalid or unsupported strict WASM') }

/** Decode instruction boundaries even in unreachable code. Byte literals in
 * data, names, integer immediates and section lengths are never opcodes. */
class Reader {
  pos = 0
  constructor(readonly data: Uint8Array) {}
  byte(): number { return this.data[this.pos++] ?? unsupported() }
  leb(): number {
    let n = 0
    for (let shift = 0; shift < 70; shift += 7) {
      const b = this.byte()
      n += (b & 127) * 2 ** shift
      if (b < 128) return n
    }
    return unsupported()
  }
  section() {
    const n = this.leb(), start = this.pos
    this.pos += n
    if (this.pos > this.data.length) unsupported()
    return new Reader(this.data.subarray(start, this.pos))
  }
  many(fn: () => void) {
    for (let n = this.leb(); n > 0; n--) fn()
  }
  valueType() {
    const v = this.byte()
    if (v === 0x7d || v === 0x7c || v === 0x7b) forbidden()
    if (![0x7f, 0x7e, 0x70, 0x6f].includes(v)) unsupported()
  }
  expression() {
    let depth = 1
    while (depth) {
      const op = this.byte()
      if (op === 0x0b) { depth--; continue }
      if (op >= 2 && op <= 4) {
        const type = this.data[this.pos]
        if (type === 0x40) this.pos++
        else if (type !== undefined && type >= 0x40 && type < 0x80) this.valueType()
        else this.leb()
        depth++
        continue
      }
      if ([0x2a, 0x2b, 0x38, 0x39, 0x43, 0x44, 0xfd].includes(op) ||
          (op >= 0x5b && op <= 0x66) || (op >= 0x8b && op <= 0xa6) ||
          (op >= 0xa8 && op <= 0xab) || (op >= 0xae && op <= 0xbf)) forbidden()
      if (op === 0xfc) {
        const sub = this.leb()
        if (sub < 8) forbidden()
        if (sub > 17) unsupported()
        if ([8, 10, 12, 14].includes(sub)) this.leb()
        this.leb()
      } else if (op === 0x0e) {
        this.many(() => this.leb())
        this.leb()
      } else if (op === 0x1c) this.many(() => this.valueType())
      else if ((op >= 0x28 && op <= 0x3e) || op === 0x11 || op === 0x13) {
        this.leb()
        this.leb()
      } else if ([0x0c, 0x0d, 0x10, 0x12, 0x3f, 0x40, 0x41, 0x42, 0xd0, 0xd2].includes(op) ||
          (op >= 0x20 && op <= 0x26)) this.leb()
      else if (![0, 1, 5, 0x0f, 0x1a, 0x1b, 0xd1].includes(op) &&
          !(op >= 0x45 && op <= 0xc4)) unsupported()
    }
  }
  end() { if (this.pos !== this.data.length) unsupported() }
}

export function assertFloatFreeWasm(bytes: Uint8Array): void {
  if (!WebAssembly.validate(new Uint8Array(bytes))) unsupported()
  const file = new Reader(bytes)
  file.pos = 8
  while (file.pos < bytes.length) {
    const id = file.byte(), s = file.section()
    switch (id) {
      case 0: case 3: case 5: case 7: case 8: case 12: case 13: continue
      case 1:
        s.many(() => {
          if (s.byte() !== 0x60) unsupported()
          s.many(() => s.valueType())
          s.many(() => s.valueType())
        })
        break
      case 2:
        if (s.leb()) throw new TypeError('WASM imports forbidden')
        break
      case 4:
        s.many(() => {
          s.valueType()
          const flags = s.byte()
          if (flags > 1) unsupported()
          s.leb()
          if (flags) s.leb()
        })
        break
      case 6:
        s.many(() => { s.valueType(); s.byte(); s.expression() })
        break
      case 9:
        s.many(() => {
          const flags = s.leb()
          if (flags > 7) unsupported()
          if ((flags & 3) === 2) s.leb()
          if (!(flags & 1)) s.expression()
          if (flags & 3) flags & 4 ? s.valueType() : s.byte()
          s.many(() => flags & 4 ? s.expression() : s.leb())
        })
        break
      case 10:
        s.many(() => {
          const body = s.section()
          body.many(() => { body.leb(); body.valueType() })
          body.expression()
          body.end()
        })
        break
      case 11:
        s.many(() => {
          const mode = s.leb()
          if (mode > 2) unsupported()
          if (mode === 2) s.leb()
          if (mode !== 1) s.expression()
          s.section()
        })
        break
      default: unsupported()
    }
    s.end()
  }
}

/** The canonical `eval_crl` request: program, transition context, redeemer bytes and fuel limit. */
export function encodeCrlRequest(program: Program, ctx: TransitionContext, redeemerBytes: Uint8Array,
  fuelLimit = U64_MAX): Uint8Array {
  const fuel = uint(fuelLimit)
  const ast = decodeLedgerCbor(encodeCrlProgram(program))
  const context = decodeLedgerCbor(encodeTransitionContext(ctx))
  return encodeLedgerCbor(record({ program: ast, context, redeemer: bytes(redeemerBytes), fuelLimit: fuel }))
}

interface Abi {
  memory: WebAssembly.Memory
  alloc(len: number): number
  reset(): void
  eval_crl(ptr: number, len: number): bigint
  arena_status(): bigint
}

/** Code for an invocation that exhausts the interpreter's fixed arena. Exhaustion is a pure function
 * of the request bytes under the pinned module, so it is a deterministic refusal charged the whole
 * fuel limit, never a host fault. Checked programs within the static bounds do not reach it
 * (`conformance/wasm-parity.test.ts`, arena bound). */
export const CRL_ARENA_EXHAUSTED = 'resource:arena_exhausted'
type Source = WebAssembly.Module | Uint8Array
type Pin = Bytes32 | string
export type WasmEvaluation = MeteredEvaluation

export class CrlWasmInterpreter {
  private readonly abi: Abi

  /** Static imports are pinned and scanned at bundle time. A module handle
   * does not expose the original bytes for runtime digest verification. */
  constructor(source: Source, expectedSha256?: Pin | { expectedSha256?: Pin }) {
    const pin = typeof expectedSha256 === 'object' && !(expectedSha256 instanceof Uint8Array)
      ? expectedSha256.expectedSha256 : expectedSha256
    let module: WebAssembly.Module
    if (source instanceof Uint8Array) {
      const data = new Uint8Array(source)
      if (pin !== undefined && !equalBytes(sha256(data), typeof pin === 'string' ? fromHex(pin) : pin))
        throw new TypeError('WASM SHA-256 mismatch')
      assertFloatFreeWasm(data)
      module = new WebAssembly.Module(data)
    } else {
      if (pin !== undefined) throw new TypeError('WASM digest requires raw bytes')
      module = source
    }
    if (WebAssembly.Module.imports(module).length) throw new TypeError('WASM imports forbidden')
    const abi = new WebAssembly.Instance(module).exports as unknown as Abi
    if (!(abi.memory instanceof WebAssembly.Memory) || typeof abi.alloc !== 'function' ||
        typeof abi.reset !== 'function' || typeof abi.eval_crl !== 'function' ||
        typeof abi.arena_status !== 'function') unsupported()
    this.abi = abi
  }

  evalProgram(program: Program, ctx: TransitionContext, redeemerBytes: Uint8Array, fuelLimit = U64_MAX): WasmEvaluation {
    let input: Uint8Array
    try {
      input = encodeCrlRequest(program, ctx, redeemerBytes, fuelLimit)
    } catch (error) {
      if (!(error instanceof TypeError || error instanceof RangeError ||
          (error instanceof Error && error.message === 'CRL_TYPE_ERROR'))) throw error
      return { ok: false, code: 'type:mismatch', fuelUsed: 0n }
    }
    return this.evalRequest(input, fuelLimit)
  }

  /** Evaluate an encoded `eval_crl` request (`encodeCrlRequest`) whose fuel limit is `fuelLimit`. */
  evalRequest(input: Uint8Array, fuelLimit: bigint): WasmEvaluation {
    const { memory, alloc, reset, eval_crl } = this.abi
    const exhausted = { ok: false, code: CRL_ARENA_EXHAUSTED, fuelUsed: fuelLimit } as const
    try {
      reset()
      const ptr = alloc(input.length) >>> 0
      if (!ptr) {
        if (this.arenaStatus().exhausted) return exhausted
        throw new Error('request allocation refused')
      }
      new Uint8Array(memory.buffer, ptr, input.length).set(input)
      const packed = BigInt.asUintN(64, eval_crl(ptr, input.length))
      const out = new Uint8Array(memory.buffer, Number(packed >> 32n), Number(packed & 0xffffffffn))
      const r = asRecord(decodeLedgerCbor(out, 256))
      const fuelUsed = expectTag(r.fuelUsed, 'uint').value
      if (Object.keys(r).length !== 4 || fuelUsed > fuelLimit) unsupported()
      if (expectTag(r.ok, 'bool').value) {
        expectTag(r.code, 'null')
        const value = asRecord(r.result!)
        if (Object.keys(value).length !== 1 || expectTag(value.tag, 'text').value !== 'accept') unsupported()
        return { ok: true, value: { tag: 'accept' }, fuelUsed }
      }
      expectTag(r.result, 'null')
      return { ok: false, code: expectTag(r.code, 'text').value, fuelUsed }
    } catch (cause) {
      // Only the allocator's own refusal is deterministic; any other trap is a host fault.
      if (cause instanceof WebAssembly.RuntimeError && this.arenaStatus().exhausted) return exhausted
      throw new HostFaultError('CRL WASM invocation failed', { cause })
    }
  }

  /** The arena state left by the last invocation: whether an allocation was refused, and the high-water mark. */
  arenaStatus(): { exhausted: boolean; highWaterBytes: number } {
    const status = BigInt.asUintN(64, this.abi.arena_status())
    return { exhausted: (status >> 32n) !== 0n, highWaterBytes: Number(status & 0xffffffffn) }
  }

  /** Preserve the kernel's existing numeric rejection and cumulative step interface. */
  runProgram(p: Program, ctx: TransitionContext, redeemer: Uint8Array, limit: bigint): ReturnType<typeof runProgram> {
    const r = this.evalProgram(p, ctx, redeemer, limit)
    const steps = r.fuelUsed
    if (r.ok) return { result: { tag: 'done', outcome: r.value }, steps }
    if ((r.code === 'fuel:exhausted' || r.code === CRL_ARENA_EXHAUSTED) && steps === limit)
      return { result: { tag: 'fuelExhausted' }, steps }
    const match = /^predicate:rejected\((\d+)\)$/.exec(r.code)
    if (match && Number(match[1]) <= 0xffffffff)
      return { result: { tag: 'done', outcome: { tag: 'reject', code: Number(match[1]) } }, steps }
    throw new HostFaultError('unexpected interpreter result for checked invocation ' + r.code)
  }
}

/** SHA-256 of the release build of crates/crl-interpreter (Rust 1.94.1, wasm32-unknown-unknown,
 * `cargo build --release --locked`). Two clean builds reproduce it. Update it only with an
 * intentional interpreter change. */
export const CRL_INTERPRETER_SHA256 = 'a4dbcf1f2974ac47cce0bfceef89a082e3d267cf07a3d4afeeecf77c8cf87f78'

export async function loadDefaultCrlInterpreter(wasmPathOrBytes?: string | URL | Source, expectedSha256?: Pin) {
  if (wasmPathOrBytes === undefined) expectedSha256 ??= CRL_INTERPRETER_SHA256
  const source = wasmPathOrBytes ?? new URL(
    '../../../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)
  if (typeof source !== 'string' && !(source instanceof URL)) return new CrlWasmInterpreter(source, expectedSha256)
  const isNode = typeof process !== 'undefined' && !!process.versions?.node
  if (isNode && !/^https?:/.test(String(source))) {
    const { readFile } = process.getBuiltinModule('node:fs/promises')
    const path = typeof source === 'string' && source.startsWith('file:') ? new URL(source) : source
    return new CrlWasmInterpreter(await readFile(path), expectedSha256)
  }
  const response = await fetch(source)
  if (!response.ok) throw new Error('could not load CRL interpreter')
  return new CrlWasmInterpreter(new Uint8Array(await response.arrayBuffer()), expectedSha256)
}
