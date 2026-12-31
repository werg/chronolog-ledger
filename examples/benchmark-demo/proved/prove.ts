/**
 * Makes `score.json` anew: one hidden run of the example's evaluator (`crates/examples/evaluator`), with Chronolog's Wasm-native proof (its docs/WASM_NATIVE_PROOFS.md).
 *
 *   node_modules/.bin/tsx examples/benchmark-demo/proved/prove.ts
 *
 * To be made again when the evaluator, the question in `question.ts` or the form of Chronolog's proofs changes. The salt is new each time.
 */
import { writeFileSync } from 'node:fs'
import { programRef, proveWasiRun } from '@chronolog-ledger/runtime'
import { equalBytes, toHex } from '@chronolog-ledger/core'
import { MEMORY, runPlace } from '../run.js'
import { evaluator, input, question, whose } from './question.js'

const module = evaluator()
if (!equalBytes(await programRef(module), question.evaluatorRef)) throw new Error(`the question names another evaluator than ${toHex(await programRef(module))}`)
const began = performance.now()
const proved = await proveWasiRun({
  module,
  place: runPlace(whose, question),
  stdin: input,
  maxFuel: Number(question.maxFuel),
  maxMemoryBytes: MEMORY,
})
console.log(proved.stdout, `\n${proved.fuelUsed} instructions, ${proved.proofBytes} bytes, ${Math.round(performance.now() - began)} ms`)
writeFileSync(new URL('score.json', import.meta.url), `${JSON.stringify(proved.bundle)}\n`)
