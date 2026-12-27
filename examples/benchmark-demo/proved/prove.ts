/**
 * Makes `score.json` anew: one hidden run of the example's evaluator (`crates/examples/evaluator`), with Chronolog's Wasm-native proof (its docs/WASM_NATIVE_PROOFS.md).
 *
 *   node_modules/.bin/tsx examples/benchmark-demo/proved/prove.ts CHRONOLOG
 *
 * CHRONOLOG is a checkout of Chronolog with its `node_modules`, of the version that the ledger uses: the package that the ledger has only checks proofs.
 * To be made again when the evaluator, the question in `question.ts` or the form of Chronolog's proofs changes. The salt is new each time.
 */
import { randomBytes } from 'node:crypto'
import { writeFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { PROVED_RUN_OPEN, programRef } from '@chronolog-ledger/runtime'
import { equalBytes, toHex } from '@chronolog-ledger/core'
import { MEMORY, runPlace } from '../run.js'
import { evaluator, input, question, whose } from './question.js'

const [chronolog] = process.argv.slice(2)
if (!chronolog) throw new Error('prove.ts CHRONOLOG')
const from = (path: string) => import(resolve(chronolog, 'packages', path)) as Promise<unknown>
interface Run { readonly output: { readonly exitCode: number; readonly stdout: string; readonly usage: { readonly wasmOps: number } }; readonly stated: { readonly run: Uint8Array } }
const [proofs, prover, records] = await Promise.all([from('materializer/src/wasi-process-proof.ts'), from('materializer/src/wasm-native-prover.ts'), from('records/src/index.ts')]) as [
  { runWasiProcessForProof(of: object): Promise<Run>; putWasiProcessProof(cas: unknown, of: object): Promise<object>; wasiProcessProofBundle(cas: unknown, certificate: object): Promise<object> },
  { wasmNativeAsk(run: Run, module: Uint8Array): Uint8Array; proveWasmNative(asked: Uint8Array): Promise<{ readonly run: Uint8Array; readonly receipt: Uint8Array }> },
  { ContentAddressedStore: new (of: object) => unknown; MemoryBytesStore: new () => object; putBlobDag(cas: unknown, bytes: Uint8Array, partition: string): Promise<{ readonly hash: string }>; casRef(hash: string): string },
]
const cas = new records.ContentAddressedStore({ store: new records.MemoryBytesStore() }), module = evaluator()
if (!equalBytes(await programRef(module), question.evaluatorRef)) throw new Error(`the question names another evaluator than ${toHex(await programRef(module))}`)
const run = await proofs.runWasiProcessForProof({
  cas, partition: 'public', context: {}, salt: new Uint8Array(randomBytes(32)), place: runPlace(whose, question), inputs: { args: [], timeMs: 0, stdinBase64: Buffer.from(input).toString('base64') },
  descriptor: { format: 'chronolog-wasi-process-descriptor/v4', profile: 'wasi-proc-v3', program: records.casRef((await records.putBlobDag(cas, module, 'public')).hash), maxFuel: Number(question.maxFuel), maxMemoryBytes: MEMORY },
})
const began = performance.now(), { run: name, receipt } = await prover.proveWasmNative(prover.wasmNativeAsk(run, module))
if (!equalBytes(name, run.stated.run)) throw new Error('the proof is of another run')
console.log(run.output.stdout, `\n${run.output.usage.wasmOps} instructions, ${receipt.length} bytes, ${Math.round(performance.now() - began)} ms`)
const certificate = await proofs.putWasiProcessProof(cas, { profile: 'wasm-native/v1', engine: 'program', image: toHex(question.evaluatorRef), receipt, run, open: PROVED_RUN_OPEN })
writeFileSync(new URL('score.json', import.meta.url), `${JSON.stringify(await proofs.wasiProcessProofBundle(cas, certificate))}\n`)
