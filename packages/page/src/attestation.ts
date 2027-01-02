/**
 * What is proved of the ledger's part between somebody's yes and the money, and what is left to trust (Spec 18 §4): for a page with a proved app (`World.proofs`), beside what
 * `@chronolog/ui/proofs` says of the app itself, and for the approval window.
 *
 * **A part is here only if it runs** where this is shown. `attestation.test.ts` holds the theorems named here against the proofs in this repository, and the programs against the built modules.
 */
import { toHex } from '@chronolog-ledger/core'
import { REVIEW_GUARD_WASM_SHA256 } from '@chronolog-ledger/kit'
import { DELIVERY, DEVICE, summarize, type Guarantee, type Part, type Relied, type Summary } from '@chronolog/ui/proofs'

interface Proved { readonly id: string; readonly name: string; readonly basis: 'rust' | 'model'; readonly gives: readonly Guarantee[] }
/** The programs that the proofs of this repository are about, by the ids that a ledger knows them by. */
export const PROVED_PROGRAMS = {
  book: { id: '6c7dfcb65167833702d618abf27ac1523930c0f39a5d946d7bd7ffc0be4e3638', name: 'The money book', basis: 'model', gives: [
    { id: 'book:no-more-leaves', says: 'no more leaves a key than what its window showed, each once', theorem: 'Window.never_more_than_shown' },
    { id: 'book:cap', says: 'no account gives more than the cap of what it was asked', theorem: 'Window.took_bounded_by_maxGives' }] },
  account: { id: 'e5267f6b3d94b08b26009a216b55d4bc96ba80e3bd1586300786263d7683e686', name: 'Accounts', basis: 'rust', gives: [
    { id: 'account:by-leave', says: 'an account gives only by the word of those who decide about it, or within a right', theorem: 'RightsProof.only_act_or_take_emits_gives' },
    { id: 'account:limits', says: 'nobody takes more by a right than it allows in a period', theorem: 'RightsProof.never_more_in_a_period' }] },
  terms: { id: '1f4060ba6be66b7ee2f2cdd4d97958cb0c6a7025e522e8050bb666b721e5b765', name: 'What is set aside', basis: 'rust', gives: [
    { id: 'terms:as-said', says: 'what is set aside leaves only as its terms say', theorem: 'ConditionsProof.yes_says' }] },
  pool: { id: 'faef94aa2284ffe071756dd1cd3d76916060b88b53b673a0b0fadf120c45e9f2', name: 'The pool', basis: 'rust', gives: [
    { id: 'pool:fair', says: 'no trade makes a share worth less', theorem: 'PoolProof.trade_says' },
    { id: 'pool:leave', says: 'whoever leaves gets the exact part of everything', theorem: 'PoolProof.leave_says' }] },
  agent: { id: 'd79c06ef77f23f8a1db665f72ff93c23cdb410c5ff5fab8daf51f061901dfa22', name: 'The agent\u2019s purse', basis: 'rust', gives: [
    { id: 'agent:limits', says: 'all payments of a period together keep to its limits', theorem: 'RunwayProof.never_more_in_an_epoch' },
    { id: 'agent:stops', says: 'while it is stopped, nothing is ordered or paid out of it', theorem: 'PowersProof.a_stop_stops' }] },
} as const satisfies Record<string, Proved>
export type ProvedProgram = keyof typeof PROVED_PROGRAMS

const SHELL: Relied = { id: 'contract:shell', says: 'the part of these programs around what is proved, which reads and writes their state. It is tested' }
/** One program that runs, by its id. If the proofs are about another one, nothing is said of it but that. */
const programPart = (which: ProvedProgram, hash: string): Part => {
  const { id, name, basis, gives } = PROVED_PROGRAMS[which]
  return id === hash ? { name, hash, basis, gives, relies: basis === 'rust' ? [SHELL] : [] }
    : { name, hash, basis: 'tests', gives: [], relies: [{ id: `${which}:unknown`, says: `a program that no proof here is about (${name.toLowerCase()})` }] }
}
/** What an app's commands go to: the money book, and the programs at the accounts that it speaks of. */
export function ledgerParts(runs: { readonly book: Uint8Array; readonly account: Uint8Array } & { readonly [which in ProvedProgram]?: Uint8Array | undefined }): readonly Part[] {
  return [
    { name: 'The way to the ledger', hash: null, basis: 'tests', gives: [], relies: [
      { id: 'ledger:told', says: 'what this page tells the app of the ledger, and that it hands on what was signed' },
      { id: 'book:no-more-leaves', says: 'the ledger takes no more than what was shown' },
      { id: 'account:by-leave', says: 'an account does as it was asked' },
    ] },
    ...(Object.keys(PROVED_PROGRAMS) as ProvedProgram[]).flatMap(which => { const id = runs[which]; return id === undefined ? [] : [programPart(which, toHex(id))] }),
  ]
}

/** For the approval window: what stands between its words and the ledger. It runs no app and knows none, so it says nothing of the page that asks. */
export function windowAttestation(ids: { readonly account: string; readonly terms: string }): Summary {
  return summarize([
    { name: 'This window', hash: null, basis: 'tests', gives: [], relies: [
      { id: 'window:sums', says: 'the sums and lines are those of the transaction' },
      { id: 'window:gate', says: 'it refuses where something couldn\u2019t be shown' },
      { id: 'window:words', says: 'the words for each line, and the numbers that its last look goes by, are right' },
      { id: 'ledger:book', says: 'that the ledger runs the money book which the proofs are about. This window doesn\u2019t see which one it has' },
      { id: 'book:no-more-leaves', says: 'the ledger takes no more than what was shown' },
      { id: 'account:by-leave', says: 'an account does as it was asked' },
      DELIVERY, DEVICE,
    ] },
    { name: 'The sums', hash: null, basis: 'typescript', relies: [], gives: [{ id: 'window:sums', says: 'no line that leaves somebody is left out, and each sum is exact', theorem: 'filterOutgoingPays' }] },
    { name: 'The last look', hash: REVIEW_GUARD_WASM_SHA256, basis: 'bytes', relies: [], gives: [{ id: 'window:gate', says: 'one thing that isn\u2019t shown, or can\u2019t be read, and nobody is asked', theorem: 'Passes' }] },
    programPart('book', PROVED_PROGRAMS.book.id), programPart('account', ids.account), programPart('terms', ids.terms),
  ])
}
