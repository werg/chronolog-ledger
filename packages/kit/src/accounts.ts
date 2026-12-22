import {
  asRecord, decodeLedgerCbor, encodeLedgerCbor, equalBytes, expectTag, fixedBytes, toCbor, type ObjectRef, type ResourceEntry, type VersionedObject,
} from '@chronolog-ledger/core'
import { Bytes32Ty, recordTy, U64Ty, UnitTy } from '@chronolog-ledger/crl-ref'
import { allocated, and, paysTo, predicate, reject, rules, signedBy, tx, when } from './dsl.js'
import type { IntentPlan, NewOutput } from './intent.js'

/**
 * Money in accounts: balances by principal and resource, kept by the kernel. Payments from one
 * account do not conflict with each other, and nobody picks coins or makes change. Every plan here
 * has a command id of its own, so two equal payments are two payments; pass `commandId` to make a
 * retry the same one.
 */
export interface Payment {
  from: Uint8Array
  to: Uint8Array
  resourceId: Uint8Array
  amount: bigint
  /** Pay by an allowance (a `SpendCap` `from` granted), which `by` holds. */
  allowance?: { capability: ObjectRef; by: Uint8Array }
  commandId?: Uint8Array
}
export const newCommandId = () => globalThis.crypto.getRandomValues(new Uint8Array(32))
const entry = (p: { resourceId: Uint8Array; amount: bigint }): ResourceEntry => ({ resourceId: p.resourceId, amount: p.amount })
const owner = (principalId: Uint8Array) => ({ kind: 'ownedByPrincipal' as const, principalId })
/** An output that adds to an account. Any module can settle into one by it: `{ ...output, toAccount: true }`. */
export const credit = (to: Uint8Array, ...resources: ResourceEntry[]): NewOutput => ({ ownership: owner(to), resources, toAccount: true })

function take(p: Omit<Payment, 'to'>, output: NewOutput): IntentPlan {
  const a = p.allowance
  return { signers: [a ? a.by : p.from], commandId: p.commandId ?? newCommandId(), outputs: [output],
    withdrawals: [{ principalId: p.from, resourceId: p.resourceId, amount: p.amount }],
    ...(a ? { refs: [a.capability], uses: [{ capability: a.capability, withdraw: p.from, resourceId: p.resourceId }] } : {}) }
}
/** From one account to another. */
export const pay = (p: Payment): IntentPlan => take(p, credit(p.to, entry(p)))
/** From an account into an object `to` owns. */
export const payOut = (p: Payment): IntentPlan => take(p, { ownership: owner(p.to), resources: [entry(p)] })
/** All an object of `from`'s holds, into the account of `to`. */
export const deposit = (object: VersionedObject, from: Uint8Array, to = from): IntentPlan =>
  ({ signers: [from], inputs: [{ object }], outputs: [credit(to, ...object.resources)] })

/**
 * A hold sets an amount aside for `payee` until `expiresMs`. Until then only the payee decides what
 * becomes of it, all or part: `capture` keeps an amount and returns the rest. After that anyone may
 * return all of it to the payer, and nothing else can happen to it. A payee accepts a hold by
 * reading it (`readHold`), not by signing.
 */
export interface HoldTerms { payer: Uint8Array; payee: Uint8Array; expiresMs: bigint }
export const HOLD_ERRORS: Readonly<Record<number, string>> = { 1101: 'hold:wrong_action', 1102: 'hold:not_payee', 1103: 'hold:expired_to_payer' }
export const HoldDatumTy = recordTy({ expiresMs: U64Ty, payee: Bytes32Ty, payer: Bytes32Ty })
export const { program: hold, ref: HOLD_REF } = predicate(HoldDatumTy, UnitTy, d => tx.target.cases({
  Input: i => when(tx.now.lt(d.get('expiresMs')),
    rules([signedBy(d.get('payee')), 1102]),
    rules([tx.inputs.at(i).has(held => allocated(i, o => and(paysTo(o, d.get('payer')), o.get('resources').eq(held.get('resources'))))), 1103])),
}, reject(1101)))

const datum = (t: HoldTerms) => encodeLedgerCbor(toCbor({ expiresMs: t.expiresMs, payee: t.payee, payer: t.payer }))
const HOLD_KIND = new Uint8Array(32)
const UNIT = encodeLedgerCbor(toCbor({ _unit: true }))
/** The terms of an object that is a hold, or null. The amount is what the object holds. */
export function readHold(object: VersionedObject): HoldTerms | null {
  const g = object.ownership
  if (g.kind !== 'ownedByPredicate' || !equalBytes(g.predicateRef[1], HOLD_REF[1])) return null
  try {
    const d = asRecord(decodeLedgerCbor(object.datum)), id = (k: string) => fixedBytes(expectTag(d[k], 'bytes').value)
    const t = { payer: id('payer'), payee: id('payee'), expiresMs: expectTag(d.expiresMs, 'uint').value }
    return equalBytes(datum(t), object.datum) ? t : null
  } catch { return null }
}
/** Set `amount` of `from`'s account aside for `to`. */
export const placeHold = (p: Payment & { expiresMs: bigint }): IntentPlan => take(p, { resources: [entry(p)],
  ownership: { kind: 'ownedByPredicate', predicateRef: HOLD_REF, paramsDigest: HOLD_KIND, checkOnInit: false },
  datum: datum({ payer: p.from, payee: p.to, expiresMs: p.expiresMs }) })
/** The payee keeps `amount` of a hold; the rest returns to the payer. All returns with an amount of 0. */
export function capture(object: VersionedObject, t: HoldTerms, amount: bigint): IntentPlan {
  const [held] = object.resources
  if (!held || !('amount' in held) || amount < 0n || amount > held.amount) throw new TypeError('hold: amount')
  const parts = [[t.payee, amount], [t.payer, held.amount - amount]] as const
  return { signers: [t.payee], inputs: [{ object, redeemer: UNIT }], outputs: parts.filter(([, n]) => n > 0n)
    .map(([who, n]) => ({ ...credit(who, { resourceId: held.resourceId, amount: n }), allocatedTo: object })) }
}
/** Return an expired hold to its payer. Anyone may. */
export const releaseExpired = (object: VersionedObject, t: HoldTerms, by: Uint8Array): IntentPlan =>
  ({ signers: [by], inputs: [{ object, redeemer: UNIT }], outputs: [{ ...credit(t.payer, ...object.resources), allocatedTo: object }] })
