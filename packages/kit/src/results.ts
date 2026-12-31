import { concatBytes, fixedBytes, onceId, sha256 } from '@chronolog-ledger/core'
import { decide, noteKey, type Speaking } from './account.js'
import type { IntentPlan, Contract } from './intent.js'

/**
 * What a program came to that is too long for every replica to run. Each of the checkers runs it again and agrees to what came out; they are the members of an
 * account, which says how many of them it takes and keeps the result as a note. Any contract that trusts them reads it there. `run` is the id of the derivation in
 * Chronolog, which names the program with all it was given and its limits, so there is one right answer.
 */
const noteOf = (run: Uint8Array): string => 'result/' + btoa(String.fromCharCode(...fixedBytes(run, 32))) // In hex it would be longer than a key may be
/**
 * The checkers record a result. Everybody who found the same makes this very plan, so each can agree to it alone (`approve`), and the last one enters it. Whoever
 * found another one agrees to nothing here.
 */
export const recordResult = (checkers: Contract, by: Speaking, run: Uint8Array, output: Uint8Array): IntentPlan =>
  ({ ...decide(checkers, by, { notes: { [noteOf(run)]: output } }), once: { id: onceId(null, sha256(concatBytes(run, output)).slice(4)) } })
/** Where it stands: for the `reads` of an ask, or to look it up. Nothing is there until enough of them have agreed. */
export const resultAt = (checkers: Contract, run: Uint8Array): { readonly at: Uint8Array; readonly key: Uint8Array } => ({ at: checkers.at, key: noteKey(noteOf(run)) })
