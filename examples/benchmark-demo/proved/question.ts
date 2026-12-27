import { readFileSync } from 'node:fs'
import { concatBytes, fromHex, sha256, uint32be, utf8 } from '@chronolog-ledger/core'
import type { LedgerId } from '@chronolog-ledger/kit'
import { keyCommitmentOf } from '../benchmark.js'
import { evaluatorInput, type ScoreQuestion } from '../run.js'

/** The question that `score.json` is a proof for: how well does a candidate tell whether one number is at least another? It is closed with a key, and the tasks are for the curator alone. */
const name = (of: string) => sha256(utf8(of)), numbers = (...of: number[]) => concatBytes(...of.map(n => uint32be(n >>> 0).reverse()))
/** Six pairs with the answer. That of the last is wrong, so whoever knows which number is larger solves five. */
const tasks = concatBytes(name('32 random bytes, which a real suite draws'), numbers(2), numbers(3, 1, 1, 1, 3, 0, 5, 5, 1, 9, 2, 1, 4, 8, 0, 2, 1, 0))
const key = name('a key that the winner shows for the prize'), weights = numbers(1, -1, 0)
/** As the evaluator opens it: SHA-256 of the key and a counter, laid over the text. */
export const candidate = weights.map((byte, i) => byte ^ sha256(concatBytes(key, numbers(i >>> 5)))[i & 31]!)

export const evaluator = (): Uint8Array => new Uint8Array(readFileSync(new URL('../../../crates/target/wasm32-unknown-unknown/contract/evaluator.wasm', import.meta.url)))
export const input = evaluatorInput(tasks, candidate, key)
export const secretKey = key
/** The ledger of the suites (`TEST_LEDGER`), so that the score can be entered there. */
export const whose: LedgerId = { logId: sha256(utf8('test-log')), domainId: 'ledger' }
export const question: ScoreQuestion = {
  subId: name('the first candidate'), benchId: name('which number is larger'), maxFuel: 2_000_000n, suiteRoot: sha256(tasks), candidateRef: sha256(candidate),
  evaluatorRef: fromHex('118a391fafb7a4b1d65b2fcce14663b71091debf5ec56e3d1ef9b3feacf20adc'), keyCommitment: keyCommitmentOf(key),
}
