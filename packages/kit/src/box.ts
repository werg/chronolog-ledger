import { expectTag, fixedBytes } from '@chronolog-ledger/core'
import { Bytes32Ty, recordTy, UnitTy } from '@chronolog-ledger/crl-ref'
import { accountOf, payAll, type Party, type Sum } from './accounts.js'
import { readTerms, under, UNIT, wire, type Guarding } from './codec.js'
import { accept, and, no, predicate, reject, rules, tx, yes } from './dsl.js'
import type { Held, IntentPlan } from './intent.js'

/**
 * A box: whoever has its key has what is in it. The key is a unit of a collection, so it is sold, given or pledged like any other thing (`sell`, `rows.ts`),
 * and with it all that the box holds. So several things go for one price, together or not at all, and what nobody can hand over by itself, such as a place in a
 * vesting, can be handed over in a box.
 *
 * It opens for whoever has the key free in their account and signs; they show it by a take of it from there, to themselves if they keep it.
 */
export interface BoxTerms { key: Uint8Array }
export const BOX_ERRORS: Readonly<Record<number, string>> = { 1401: 'box:wrong_action', 1402: 'box:no_key' }
export const BoxDatumTy = recordTy({ key: Bytes32Ty })
export const { program: box, ref: BOX_REF } = predicate(BoxDatumTy, UnitTy, d => {
  // The kernel asks whoever has it for each take from their account
  const shown = tx.takes.any(t => and(t.get('resourceId').eq(d.get('key')), t.get('from').cases({ Balance: () => yes }, no)))
  const opens = rules([shown, 1402])
  return tx.target.cases({ Take: () => opens, Grant: () => opens, Revocation: () => opens, Output: () => accept }, reject(1401))
})
const boxDatum = (t: BoxTerms) => wire({ key: t.key })
/** Put `sums` of `from`'s in a box that the unit `key` opens (`unitOf`). Output 0 is the box, and anybody can add to its account. */
export const boxUp = (from: Party, key: Sum, sums: readonly Sum[]): IntentPlan =>
  ({ ...payAll(from, sums.map(s => ({ ...s, to: { output: 0 } }))), outputs: [under(BOX_REF, boxDatum({ key: key.resourceId }))] })
export const readBox = (object: Guarding): BoxTerms | null => readTerms(object, BOX_REF, d => ({ key: fixedBytes(expectTag(d.key, 'bytes').value) }), boxDatum)
/** Take `sums` out of a box, by whoever has its key; they keep the key. */
export const openBox = (object: Held, t: BoxTerms, sums: readonly Sum[], by: Uint8Array): IntentPlan => ({ signers: [by], refs: [object], takes: [
  { from: { owner: by, resourceId: t.key }, amount: 1n, to: by }, ...sums.map(({ resourceId, amount }) => ({ from: { owner: accountOf(object), resourceId }, amount, to: by, redeemer: UNIT }))] })
