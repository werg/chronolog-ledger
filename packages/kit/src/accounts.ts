import {
  sha256, utf8, expectTag, fixedBytes, objectPrincipal, toHex, type ObjectRef, type ResourceEntry, type VersionedObject, type Withdrawal,
} from '@chronolog-ledger/core'
import { Bytes32Ty, option, recordTy, U64Ty, UnitTy } from '@chronolog-ledger/crl-ref'
import { guardedBy, readTerms, wire, type Guarding } from './codec.js'
import { allocated, and, paysTo, predicate, reject, rules, signedBy, tx, when } from './dsl.js'
import type { IntentPlan, NewOutput } from './intent.js'

/**
 * A guarded object that something is done in the name of: its accounts pay, or it grants or revokes.
 * It is only read; its predicate judges by `redeemer`. The module that guards it makes this:
 * `asPerson`, `asTreasury`.
 */
export interface OnBehalf { object: ObjectRef; redeemer: Uint8Array; signers: readonly Uint8Array[] }
/** Whose accounts pay and who grants: a principal, who signs, or a guarded object. */
export type Party = Uint8Array | OnBehalf
/** What a plan needs to act for `p`: the principal, who signs, what is read, and what its predicate is given. */
export const actFor = (p: Party) => 'object' in p ? { who: accountOf(p.object), signers: p.signers, refs: [p.object], judged: { redeemer: p.redeemer } }
  : { who: p, signers: [p], refs: [], judged: {} }

/**
 * Money in accounts: balances by principal and resource, kept by the kernel. Payments from one
 * account do not conflict with each other, and nobody picks coins or makes change. Every plan here
 * has a command id of its own, so two equal payments are two payments; pass `commandId` to make a
 * retry the same one.
 */
export interface Payment {
  from: Party
  to: Uint8Array
  resourceId: Uint8Array
  amount: bigint
  /** Pay by an allowance (a `SpendCap` `from` granted), which `by` holds. */
  allowance?: { capability: ObjectRef; by: Uint8Array }
  commandId?: Uint8Array
}
export const newCommandId = () => globalThis.crypto.getRandomValues(new Uint8Array(32))
/**
 * The plan with a command id: its own, or one from `request`, or a random one. Without any, whoever guesses who paid whom
 * could look for the receipt (Spec 05 §1). So `request` is never made from words somebody could guess.
 */
export const withCommandId = (plan: IntentPlan, request?: string): IntentPlan =>
  ({ ...plan, commandId: plan.commandId ?? (request === undefined ? newCommandId() : sha256(utf8('chronolog-ledger/wallet-command/v1' + request))) })
const entry = (p: { resourceId: Uint8Array; amount: bigint }): ResourceEntry => ({ resourceId: p.resourceId, amount: p.amount })
const owner = (principalId: Uint8Array) => ({ kind: 'ownedByPrincipal' as const, principalId })
/** An output that adds to an account. Any module can settle into one by it: `{ ...output, toAccount: true }`. */
export const credit = (to: Uint8Array, ...resources: ResourceEntry[]): NewOutput => ({ ownership: owner(to), resources, toAccount: true })

/**
 * Whose accounts those of a guarded object are: pay it by `{ to: accountOf(object) }`, without
 * touching the object. Taking money out needs its predicate to accept the withdrawal; the object is
 * only read for that (`Party`). A successor keeps the accounts. When the object ends without one, what is left
 * stays there for good.
 */
export const accountOf = (object: Pick<ObjectRef, 'objectId'>) => objectPrincipal(object.objectId)

function take(p: Omit<Payment, 'to'>, output: NewOutput): IntentPlan {
  const a = p.allowance, { who, signers, refs, judged } = actFor(p.from), from = { principalId: who, resourceId: p.resourceId, amount: p.amount }
  return { commandId: p.commandId ?? newCommandId(), outputs: [output], ...(a
    ? { signers: [a.by], refs: [a.capability], withdrawals: [from], uses: [{ capability: a.capability, withdraw: who, resourceId: p.resourceId }] }
    : { signers, refs, withdrawals: [{ ...from, ...judged }] }) }
}
/** From one account to another. */
export const pay = (p: Payment): IntentPlan => take(p, credit(p.to, entry(p)))
/** Several payments out of one account, all or none. */
export function payAll(from: Party, payments: readonly { to: Uint8Array; resourceId: Uint8Array; amount: bigint }[], commandId = newCommandId()): IntentPlan {
  const { who, signers, refs, judged } = actFor(from), totals = new Map<string, Withdrawal>()
  for (const { resourceId, amount } of payments) {
    const k = toHex(resourceId)
    totals.set(k, { principalId: who, resourceId, amount: (totals.get(k)?.amount ?? 0n) + amount })
  }
  return { signers, commandId, refs, withdrawals: [...totals.values()].map(w => ({ ...w, ...judged })),
    outputs: payments.map(({ to, resourceId, amount }) => credit(to, { resourceId, amount })) }
}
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
 *
 * `reference` (32 bytes) says what the amount is for, such as the digest of an order. No rule reads it
 * and anyone may write any: whoever relies on a hold compares it with what they are owed for, so that
 * one hold does not count for two things.
 */
export interface HoldTerms { payer: Uint8Array; payee: Uint8Array; expiresMs: bigint; reference: Uint8Array | null }
export const HOLD_ERRORS: Readonly<Record<number, string>> = { 1101: 'hold:wrong_action', 1102: 'hold:not_payee', 1103: 'hold:expired_to_payer' }
export const HoldDatumTy = recordTy({ expiresMs: U64Ty, payee: Bytes32Ty, payer: Bytes32Ty, reference: option(Bytes32Ty) })
export const { program: hold, ref: HOLD_REF } = predicate(HoldDatumTy, UnitTy, d => tx.target.cases({
  Input: i => when(tx.now.lt(d.get('expiresMs')),
    rules([signedBy(d.get('payee')), 1102]),
    rules([tx.inputs.at(i).has(held => allocated(i, o => and(paysTo(o, d.get('payer')), o.get('resources').eq(held.get('resources'))))), 1103])),
}, reject(1101)))

const datum = (t: HoldTerms) => wire({ expiresMs: t.expiresMs, payee: t.payee, payer: t.payer, reference: t.reference && [1, t.reference] })
const UNIT = wire({ _unit: true })
/** The terms of an object that is a hold, or null. The amount is what the object holds. */
export function readHold(object: Guarding): HoldTerms | null {
  return readTerms(object, HOLD_REF, d => {
    const id = (k: string) => fixedBytes(expectTag(d[k], 'bytes').value), r = d.reference!
    return { payer: id('payer'), payee: id('payee'), expiresMs: expectTag(d.expiresMs, 'uint').value,
      reference: r.tag === 'null' ? null : fixedBytes(expectTag(expectTag(r, 'array').items[1], 'bytes').value) }
  }, datum)
}
/** Set `amount` of `from`'s account aside for `to`. */
export const placeHold = (p: Payment & { expiresMs: bigint; reference?: Uint8Array }): IntentPlan => take(p, { resources: [entry(p)],
  ownership: guardedBy(HOLD_REF),
  datum: datum({ payer: actFor(p.from).who, payee: p.to, expiresMs: p.expiresMs, reference: p.reference ? fixedBytes(p.reference) : null }) })
/** The payee keeps `amount` of a hold; the rest returns to the payer. All returns with an amount of 0. */
export function capture(object: VersionedObject, t: Omit<HoldTerms, 'reference'>, amount: bigint): IntentPlan {
  const [held] = object.resources
  if (!held || !('amount' in held) || amount < 0n || amount > held.amount) throw new TypeError('hold: amount')
  const parts = [[t.payee, amount], [t.payer, held.amount - amount]] as const
  return { signers: [t.payee], inputs: [{ object, redeemer: UNIT }], outputs: parts.filter(([, n]) => n > 0n)
    .map(([who, n]) => ({ ...credit(who, { resourceId: held.resourceId, amount: n }), allocatedTo: object })) }
}
/** Return an expired hold to its payer. Anyone may. */
export const releaseExpired = (object: VersionedObject, t: Omit<HoldTerms, 'reference'>, by: Uint8Array): IntentPlan =>
  ({ signers: [by], inputs: [{ object, redeemer: UNIT }], outputs: [{ ...credit(t.payer, ...object.resources), allocatedTo: object }] })
