/**
 * Rattle-proved Approval-Window Review Guard Wasm bridge (Spec 18 & Spec 19).
 *
 * Runs the zero-import, zero-axiom WebAssembly module compiled & proved directly over its `.wasm`
 * bytes by Chronolog's Rattle fork (`chronolog-rattle/chronolog/review_guard/`,
 * `Wasm.Promise.FileKeeps Passes`). Verifies the module's pinned SHA-256 before instantiating,
 * removing Dafny/Z3, JS, and rustc/LLVM from the approval-window refusal decision TCB.
 */
import { sha256, toHex } from '@chronolog-ledger/core'
import { embeddedReviewGuardWasmBytes } from './review-guard-wasm-bytes.js'

/** Pinned raw SHA-256 of the zero-import linked `packages/kit/wasm/review-guard.wasm` module. */
export const REVIEW_GUARD_WASM_SHA256 = '55fd12e9f013c3182f8caeb352c4e532e3265de955abcb40e569ef23aa1c4e6a'

export type ReviewGuardVerdict = 'allow' | 'refuse'

export interface ReviewGuardInput {
  readonly isKnownProgram: boolean
  readonly hasPinnedLaws: boolean
  readonly hasMaxGives: boolean
  readonly termsAmbiguous: boolean
  readonly otherConcerns: number
  readonly hiddenOutgoingCount: number
  readonly exceedsCap: boolean
  readonly allLinesShown: boolean
}

/** Instantiated Rattle-proved Review Guard Wasm evaluator (single-call isolated Wasm instance per decision). */
export class ProvedReviewGuardWasm {
  private constructor(readonly module: WebAssembly.Module) {}

  /** Refuses any other module than the pinned one, and requires zero Wasm imports. */
  static fromBytes(bytes: Uint8Array): ProvedReviewGuardWasm {
    const hex = toHex(sha256(bytes))
    if (hex !== REVIEW_GUARD_WASM_SHA256) {
      throw new Error(`Review Guard Wasm SHA-256 mismatch: expected ${REVIEW_GUARD_WASM_SHA256}, got ${hex}`)
    }
    const module = new WebAssembly.Module(bytes as BufferSource)
    if (WebAssembly.Module.imports(module).length !== 0) {
      throw new Error('Review Guard Wasm must have zero imports')
    }
    return new ProvedReviewGuardWasm(module)
  }

  decide(input: ReviewGuardInput): ReviewGuardVerdict {
    const buf = new Uint8Array(64)
    const dv = new DataView(buf.buffer)
    dv.setBigUint64(0 * 8, input.isKnownProgram ? 1n : 0n, true)
    dv.setBigUint64(1 * 8, input.hasPinnedLaws ? 1n : 0n, true)
    dv.setBigUint64(2 * 8, input.hasMaxGives ? 1n : 0n, true)
    dv.setBigUint64(3 * 8, input.termsAmbiguous ? 1n : 0n, true)
    dv.setBigUint64(4 * 8, BigInt(Math.max(0, input.otherConcerns)), true)
    dv.setBigUint64(5 * 8, BigInt(Math.max(0, input.hiddenOutgoingCount)), true)
    dv.setBigUint64(6 * 8, input.exceedsCap ? 1n : 0n, true)
    dv.setBigUint64(7 * 8, input.allLinesShown ? 1n : 0n, true)

    const inst = new WebAssembly.Instance(this.module)
    const { memory, alloc, call } = inst.exports as {
      readonly memory: WebAssembly.Memory
      readonly alloc: (len: number) => number
      readonly call: (ptr: number, len: number) => bigint
    }
    const ptr = alloc(64)
    new Uint8Array(memory.buffer, ptr, 64).set(buf)
    const packed = call(ptr, 64)
    const outPtr = Number(packed >> 32n), outLen = Number(packed & 0xffffffffn)
    if (outLen !== 1) return 'refuse'
    const code = new Uint8Array(memory.buffer, outPtr, 1)[0]
    return code === 1 ? 'allow' : 'refuse'
  }
}

let cachedDefaultReviewGuard: ProvedReviewGuardWasm | null = null

/** Cached singleton of the pinned, Rattle-proved Review Guard Wasm module. */
export function defaultProvedReviewGuardWasm(): ProvedReviewGuardWasm {
  return (cachedDefaultReviewGuard ??= ProvedReviewGuardWasm.fromBytes(embeddedReviewGuardWasmBytes()))
}
