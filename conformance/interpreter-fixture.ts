import { execFile } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { encodeLedgerCbor, sha256, toCbor, utf8 } from '@chronolog-ledger/core'
import { runProgram, type Program, type TransitionContext } from '@chronolog-ledger/crl-ref'
import type { IntentPlan, Signer } from '@chronolog-ledger/kit'
import { purchase, TEST_LEDGER, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import { encodeCrlProgram, encodeTransitionContext, type WasmEvaluation } from '@chronolog-ledger/runtime'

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

/** A program, a context and a limit, as they are encoded in a request. */
export type EncodedCase = readonly [program: Uint8Array, view: Uint8Array, limit: bigint]
/** The same programs, on the wire, run by Lean's evaluator. */
export const leanEvaluations = (cases: Invocation[]) => leanAnswers(cases.map(c => [encodeCrlProgram(c.program), encodeTransitionContext(c.view), c.limit]))
/** In batches a ledger value can hold. */
export async function leanAnswers(cases: readonly EncodedCase[]): Promise<WasmEvaluation[]> {
  const batches: EncodedCase[][] = []
  let size = Infinity
  for (const c of cases) {
    const more = c[0].length + c[1].length + 32
    size += more
    if (size > 1_000_000) { batches.push([]); size = more }
    batches.at(-1)!.push(c)
  }
  const out: WasmEvaluation[] = []
  for (const batch of batches) out.push(...await leanBatch(batch))
  return out
}
// Waited for, not blocked on: a vitest worker that does not answer for a minute fails its run
async function leanBatch(batch: readonly EncodedCase[]): Promise<WasmEvaluation[]> {
  const cwd = fileURLToPath(new URL('../formal/lean/', import.meta.url))
  const output = await new Promise<string>((resolve, reject) => {
    execFile('lean', ['--run', 'Oracle/Parity.lean'], { cwd, env: { ...process.env, LEAN_PATH: cwd + '.lake/build/lib/lean' }, encoding: 'utf8' },
      (error, stdout) => { if (error) reject(error); else resolve(stdout) }).stdin!.end(encodeLedgerCbor(toCbor(batch.map(c => [...c]))))
  })
  return output.trim().split('\n').map((line): WasmEvaluation => {
    const [code, n] = line.split(' ')
    const fuelUsed = BigInt(n!)
    return code === 'accept' ? { ok: true, value: { tag: 'accept' }, fuelUsed } : { ok: false, code: code!, fuelUsed }
  })
}
