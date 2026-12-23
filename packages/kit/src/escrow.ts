import {
  asRecord, bytesToU256, encodeLedgerCbor, expectTag, fixedBytes, statementDigest, statementType, toCbor, u256ToBytes, type SignedStatement,
} from '@chronolog-ledger/core'
import { Bytes32Ty, option, recordTy, U64Ty, UnitTy } from '@chronolog-ledger/crl-ref'
import { accountOf, type Sum } from './accounts.js'
import { readTerms, UNIT, type Guarding } from './codec.js'
import { accountIn, actsFor, and, emptied, goesTo, id, no, not, or, predicate, reject, rules, signedBy, SumTy, tx, u256, u64, when, type Term } from './dsl.js'
import { signStatement, type Held, type IntentPlan, type LedgerRef, type Signer } from './intent.js'

/**
 * Escrow: a buyer locks one asset (an amount or a unit) under an agreement buyer and seller signed.
 * Until the deadline the buyer or the agreement's arbiter releases it to the seller; from the
 * deadline on, or whenever the seller signs, it returns to the buyer. An arbiter may let someone
 * else decide with an `ActCap` of scope `escrow.release`. All of it goes at once or part by part, and
 * any number of escrows settle in one transition: each says of every take from its own account
 * whether it is right, so nothing can count for two of them.
 */
export interface EscrowTerms {
  buyer: Uint8Array
  seller: Uint8Array
  arbiter: Uint8Array | null
  asset: Sum
  deadlineMs: bigint
}
export interface EscrowAgreement extends EscrowTerms { documentDigest: Uint8Array }

export const ESCROW_AGREEMENT = statementType('chronolog-ledger/kit/escrow/agreement/v1')
export const ESCROW_RELEASE_SCOPE = 'escrow.release'
export const ESCROW_ERRORS: Readonly<Record<number, string>> = {
  1001: 'escrow:wrong_action', 1002: 'escrow:invalid_terms', 1003: 'escrow:agreement_unverified', 1004: 'escrow:invalid_lock',
  1005: 'escrow:expired', 1006: 'escrow:release_unauthorized', 1007: 'escrow:refund_unauthorized', 1008: 'escrow:wrong_payout', 1009: 'escrow:not_empty',
}

const terms = { arbiter: option(Bytes32Ty), asset: SumTy, buyer: Bytes32Ty, deadlineMs: U64Ty, seller: Bytes32Ty }
export const EscrowDatumTy = recordTy({ ...terms, agreement: Bytes32Ty })
export const EscrowAgreementTy = recordTy({ ...terms, documentDigest: Bytes32Ty })

const agreed = (d: Term) => tx.statements.any(s => and(s.get('digest').eq(d.get('agreement')), s.get('typeId').eq(id(ESCROW_AGREEMENT)),
  s.get('signers').contains(d.get('buyer')), s.get('signers').contains(d.get('seller')),
  s.get('payload').decode(EscrowAgreementTy).has(a => and(...Object.keys(terms).map(k => a.get(k).eq(d.get(k)))))))
const lock = (d: Term, index: Term) => rules(
  [and(u256(0n).lt(d.get('asset').get('amount')), d.get('buyer').ne(d.get('seller')), tx.now.lt(d.get('deadlineMs')), signedBy(d.get('buyer'))), 1002],
  [agreed(d), 1003],
  [tx.outputs.at(index).has(o => and(not(o.get('hasCapability')), accountIn(o.get('objectId'), d.get('asset').get('resourceId'), a => d.get('asset').get('amount').le(a.get('paidIn'))),
    o.get('ownership').cases({ SharedByPredicate: () => o.get('version').eq(u64(0n)) }, no))), 1004])
/** The seller gets some of it before the deadline when the buyer or the arbiter says so; the buyer afterwards, or when the seller says so. Nobody else gets any. */
const settles = (d: Term, t: Term) => when(goesTo(t, d.get('seller')),
  rules([tx.now.lt(d.get('deadlineMs')), 1005],
    [or(signedBy(d.get('buyer')), d.get('arbiter').has(a => actsFor(a, ESCROW_RELEASE_SCOPE, t.get('amount'), d.get('agreement')))), 1006]),
  when(goesTo(t, d.get('buyer')), rules([or(d.get('deadlineMs').le(tx.now), signedBy(d.get('seller'))), 1007]), reject(1008)))

export const { program: escrow, ref: ESCROW_REF } = predicate(EscrowDatumTy, UnitTy, d => tx.target.cases({
  OutputInit: i => lock(d, i),
  Take: i => tx.takes.at(i).match(reject(1001), t => settles(d, t)),
  Input: i => rules([emptied(i, d.get('asset').get('resourceId')), 1009]),
}, reject(1001)))

const wireTerms = (t: EscrowTerms) => ({ arbiter: t.arbiter && [1, t.arbiter], asset: { amount: u256ToBytes(t.asset.amount), resourceId: t.asset.resourceId }, buyer: t.buyer, deadlineMs: t.deadlineMs, seller: t.seller })

export const signEscrowAgreement = (ledger: LedgerRef, a: EscrowAgreement, buyer: Signer, seller: Signer): SignedStatement =>
  signStatement(ledger, ESCROW_AGREEMENT, encodeLedgerCbor(toCbor({ ...wireTerms(a), documentDigest: a.documentDigest })), [buyer, seller])
const escrowDatum = (t: EscrowTerms & { agreement: Uint8Array }) => encodeLedgerCbor(toCbor({ ...wireTerms(t), agreement: t.agreement }))
/** The terms of an object or output that is an escrow, with the digest of its agreement, or null. */
export const readEscrow = (object: Guarding): (EscrowTerms & { agreement: Uint8Array }) | null => readTerms(object, ESCROW_REF, d => {
  const id = (k: string, from = d) => fixedBytes(expectTag(from[k], 'bytes').value), a = asRecord(d.asset!), arbiter = d.arbiter!
  return { buyer: id('buyer'), seller: id('seller'), arbiter: arbiter.tag === 'null' ? null : fixedBytes(expectTag(expectTag(arbiter, 'array').items[1], 'bytes').value),
    asset: { resourceId: id('resourceId', a), amount: bytesToU256(id('amount', a)) }, deadlineMs: expectTag(d.deadlineMs, 'uint').value, agreement: id('agreement') }
}, escrowDatum)
/** Lock the asset. Output 0 is the escrow. */
export const lockEscrow = (ledger: LedgerRef, t: EscrowTerms, agreement: SignedStatement): IntentPlan => ({ signers: [t.buyer], statements: [agreement],
  takes: [{ from: { owner: t.buyer, resourceId: t.asset.resourceId }, amount: t.asset.amount, to: { output: 0 } }],
  outputs: [{ ownership: { kind: 'sharedByPredicate', domainId: ledger.domainId, predicateRef: ESCROW_REF, paramsDigest: ESCROW_AGREEMENT },
    datum: escrowDatum({ ...t, agreement: statementDigest(agreement.core) }), redeemer: UNIT }] })
/**
 * Settle an escrow, or with `amount` a part of it. Who signs is for whoever makes the plan: `signers` are the buyer, the seller or the arbiter, or whoever has
 * the arbiter's right to (`empower`). With all of it gone, so is the escrow.
 */
export function settleEscrow(object: Held, t: EscrowTerms, how: 'Release' | 'Refund', signers: readonly Uint8Array[], amount: { of: bigint; left: bigint } = { of: t.asset.amount, left: 0n }): IntentPlan {
  const guarded = { object, redeemer: UNIT }
  return { signers, once: { at: accountOf(object) }, ...amount.left ? { refs: [object] } : { inputs: [guarded] },
    takes: [{ from: { owner: accountOf(object), resourceId: t.asset.resourceId }, amount: amount.of, to: how === 'Release' ? t.seller : t.buyer, redeemer: UNIT }] }
}
