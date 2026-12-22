import { readFileSync } from 'node:fs'
import { sha256, utf8 } from '@chronolog-ledger/core'
import { runProgram, type Program, type TransitionContext } from '@chronolog-ledger/crl-ref'
import type { IntentPlan, Signer } from '@chronolog-ledger/kit'
import { purchase, TEST_LEDGER, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'

/** The in-tree build of the CRL interpreter; suites pin it by constructing `CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)`. */
export const binary = new Uint8Array(readFileSync(new URL('../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)))

/** `chronolog:wasm` invokeJson on a fresh instance, as Chronolog calls it (unmetered here). */
export function nodeInvokeJson(_ref: string, exportName: string, input: unknown): unknown {
  const abi = new WebAssembly.Instance(new WebAssembly.Module(binary)).exports as unknown as
    { memory: WebAssembly.Memory; alloc(n: number): number } & Record<string, (p: number, n: number) => bigint>
  const data = new TextEncoder().encode(JSON.stringify(input))
  const ptr = abi.alloc(data.length)
  new Uint8Array(abi.memory.buffer, ptr, data.length).set(data)
  const out = abi[exportName]!(ptr, data.length)
  return JSON.parse(new TextDecoder().decode(new Uint8Array(abi.memory.buffer, Number(out >> 32n), Number(out & 0xffffffffn))))
}

/** One predicate run as the kernel asks for it. */
export interface Invocation { program: Program; view: TransitionContext; redeemer: Uint8Array; limit: bigint }
/** Every predicate run the kernel asks for while it decides `plan`, up to the first refusal. */
export function invocations(ledger: TestLedger, plan: IntentPlan): Invocation[] {
  const seen: Invocation[] = []
  ledger.try(plan, { wasmInterpreter: { runProgram(program, view, redeemer, limit) {
    seen.push({ program, view, redeemer, limit })
    return runProgram(program, view, limit)
  } } })
  return seen
}

/** A ledger where the buyer owns two coins of 100, with an agreed escrow whose deadline is 500 and an arbiter. */
export function escrowLedger() {
  const [buyer, seller, arbiter, other] = ['buyer', 'seller', 'arbiter', 'other'].map(testSigner) as [Signer, Signer, Signer, Signer]
  const p = purchase(TEST_LEDGER, buyer, seller, { coins: 2, arbiter })
  const ledger = new TestLedger([buyer, seller, arbiter, other], p.genesis)
  const deal = p.agree(sha256(utf8('Purchase one desk for 100 TEST_USD.')))
  ledger.now = 200n
  return { ledger, p, deal, buyer, seller, arbiter, other, lock: p.lock(p.coins[0]!, deal) }
}
