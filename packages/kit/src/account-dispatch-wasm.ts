/**
 * Rattle-proved Account Wish-Dispatch Core Wasm bridge (Spec 03 & Spec 18).
 *
 * Runs the zero-import, zero-axiom WebAssembly module compiled & proved directly over its `.wasm`
 * bytes by Chronolog's Rattle fork (`chronolog-rattle/chronolog/account_dispatch/`,
 * `Wasm.Promise.FileKeeps Passes`). Verifies the module's pinned SHA-256 before instantiating,
 * removing `rustc`/LLVM from the account wish-dispatch authorization TCB.
 */
import { sha256, toHex } from '@chronolog-ledger/core'
import { embeddedAccountDispatchWasmBytes } from './account-dispatch-wasm-bytes.js'

/** Pinned raw SHA-256 of the zero-import linked `packages/kit/wasm/account-dispatch.wasm` module. */
export const ACCOUNT_DISPATCH_WASM_SHA256 = '3e8ada6ae8229ebfdc8445898c31f999dedc81f2cb961b2d94b69ff75eb4bdf6'

export type AccountWishKind =
  | 'act' | 'take' | 'pass' | 'end' | 'join'
  | 'change' | 'propose' | 'stop' | 'finish' | 'say' | 'unsay'

const WISH_CODE: Readonly<Record<AccountWishKind, bigint>> = {
  act: 0n, take: 1n, pass: 2n, end: 3n, join: 4n,
  change: 5n, propose: 6n, stop: 7n, finish: 8n, say: 9n, unsay: 10n,
}

export interface AccountDispatchInput {
  readonly kind: AccountWishKind | number
  readonly ownDirect: boolean
  readonly ownOk: boolean
  readonly helpersDirect: boolean
  readonly helpersOk: boolean
  readonly waitMs: bigint
  readonly pendingReady: boolean
  readonly rightOk: boolean
  readonly sayOk: boolean
}

export interface AccountDispatchDecision {
  readonly allowed: boolean
  readonly agreesDeal: boolean
  readonly emitsWishGives: boolean
  readonly dropsWord: boolean
}

/** Instantiated Rattle-proved Account Wish-Dispatch Wasm evaluator (single-call isolated instance). */
export class ProvedAccountDispatchWasm {
  private constructor(readonly module: WebAssembly.Module) {}

  /** Refuses any other module than the pinned one, and requires zero Wasm imports. */
  static fromBytes(bytes: Uint8Array): ProvedAccountDispatchWasm {
    const hex = toHex(sha256(bytes))
    if (hex !== ACCOUNT_DISPATCH_WASM_SHA256) {
      throw new Error(`Account Dispatch Wasm SHA-256 mismatch: expected ${ACCOUNT_DISPATCH_WASM_SHA256}, got ${hex}`)
    }
    const module = new WebAssembly.Module(bytes as BufferSource)
    if (WebAssembly.Module.imports(module).length !== 0) {
      throw new Error('Account Dispatch Wasm must have zero imports')
    }
    return new ProvedAccountDispatchWasm(module)
  }

  decide(input: AccountDispatchInput): AccountDispatchDecision {
    const buf = new Uint8Array(72)
    const dv = new DataView(buf.buffer)
    const kindCode = typeof input.kind === 'number' ? BigInt(input.kind) : WISH_CODE[input.kind]
    dv.setBigUint64(0 * 8, kindCode, true)
    dv.setBigUint64(1 * 8, input.ownDirect ? 1n : 0n, true)
    dv.setBigUint64(2 * 8, input.ownOk ? 1n : 0n, true)
    dv.setBigUint64(3 * 8, input.helpersDirect ? 1n : 0n, true)
    dv.setBigUint64(4 * 8, input.helpersOk ? 1n : 0n, true)
    dv.setBigUint64(5 * 8, input.waitMs, true)
    dv.setBigUint64(6 * 8, input.pendingReady ? 1n : 0n, true)
    dv.setBigUint64(7 * 8, input.rightOk ? 1n : 0n, true)
    dv.setBigUint64(8 * 8, input.sayOk ? 1n : 0n, true)

    const inst = new WebAssembly.Instance(this.module)
    const { memory, alloc, call } = inst.exports as {
      readonly memory: WebAssembly.Memory
      readonly alloc: (len: number) => number
      readonly call: (ptr: number, len: number) => bigint
    }
    const ptr = alloc(72)
    new Uint8Array(memory.buffer, ptr, 72).set(buf)
    const packed = call(ptr, 72)
    const outPtr = Number(packed >> 32n), outLen = Number(packed & 0xffffffffn)
    if (outLen !== 4) return { allowed: false, agreesDeal: false, emitsWishGives: false, dropsWord: false }
    const out = new Uint8Array(memory.buffer, outPtr, 4)
    return {
      allowed: out[0] === 1,
      agreesDeal: out[1] === 1,
      emitsWishGives: out[2] === 1,
      dropsWord: out[3] === 1,
    }
  }
}

let cachedDefaultAccountDispatch: ProvedAccountDispatchWasm | null = null

/** Cached singleton of the pinned, Rattle-proved Account Wish-Dispatch Wasm module. */
export function defaultProvedAccountDispatchWasm(): ProvedAccountDispatchWasm {
  return (cachedDefaultAccountDispatch ??= ProvedAccountDispatchWasm.fromBytes(embeddedAccountDispatchWasmBytes()))
}
