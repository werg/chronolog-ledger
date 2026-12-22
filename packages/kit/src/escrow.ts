import {
  asRecord, bytesToU256, encodeLedgerCbor, expectTag, fixedBytes, isUnits, quantity, statementDigest, statementType, toCbor, u256ToBytes,
  type ObjectRef, type ResourceEntry, type SignedStatement,
} from '@chronolog-ledger/core'
import { Bytes32Ty, option, recordTy, ResourceEntryView, U64Ty, UnitTy, variantTy } from '@chronolog-ledger/crl-ref'
import { readTerms, type Guarding } from './codec.js'
import { actsFor, allocated, and, holdsExactly, id, no, not, paysTo, predicate, reject, rules, signedBy, tx, u256, u64, or, type Term } from './dsl.js'
import { signStatement, type Guarded, type LedgerRef, type NewOutput, type Signer } from './intent.js'

/**
 * Escrow: a buyer locks one asset (an amount or units) under an agreement buyer and seller signed.
 * Until the deadline the buyer or the agreement's arbiter releases it to the seller; from the
 * deadline on, or whenever the seller signs, it returns to the buyer. An arbiter may let someone
 * else decide with an `ActCap` of scope `escrow.release`. Any number of escrows settle in one
 * transition, each by the outputs allocated to it.
 */
export interface EscrowTerms {
  buyer: Uint8Array
  seller: Uint8Array
  arbiter: Uint8Array | null
  asset: ResourceEntry
  deadlineMs: bigint
}
export interface EscrowAgreement extends EscrowTerms { documentDigest: Uint8Array }

export const ESCROW_AGREEMENT = statementType('chronolog-ledger/kit/escrow/agreement/v1')
export const ESCROW_RELEASE_SCOPE = 'escrow.release'
export const ESCROW_ERRORS: Readonly<Record<number, string>> = {
  1001: 'escrow:wrong_action', 1002: 'escrow:invalid_terms', 1003: 'escrow:agreement_unverified', 1004: 'escrow:invalid_lock',
  1005: 'escrow:expired', 1006: 'escrow:release_unauthorized', 1007: 'escrow:refund_unauthorized', 1008: 'escrow:wrong_payout',
}

const terms = { arbiter: option(Bytes32Ty), asset: ResourceEntryView, buyer: Bytes32Ty, deadlineMs: U64Ty, seller: Bytes32Ty }
export const EscrowDatumTy = recordTy({ ...terms, agreement: Bytes32Ty })
export const EscrowAgreementTy = recordTy({ ...terms, documentDigest: Bytes32Ty })
export const EscrowRedeemerTy = variantTy({ Lock: UnitTy, Refund: UnitTy, Release: UnitTy })

const agreed = (d: Term) => tx.statements.any(s => and(s.get('digest').eq(d.get('agreement')), s.get('typeId').eq(id(ESCROW_AGREEMENT)),
  s.get('signers').contains(d.get('buyer')), s.get('signers').contains(d.get('seller')),
  s.get('payload').decode(EscrowAgreementTy).has(a => and(...Object.keys(terms).map(k => a.get(k).eq(d.get(k)))))))
const pays = (d: Term, index: Term, who: string) => allocated(index, o => and(paysTo(o, d.get(who)), holdsExactly(o, d.get('asset'))))

const lock = (d: Term, index: Term) => rules(
  [and(not(d.get('asset').get('amount').eq(u256(0n))), d.get('buyer').ne(d.get('seller')), tx.now.lt(d.get('deadlineMs')), signedBy(d.get('buyer'))), 1002],
  [agreed(d), 1003],
  [tx.outputs.at(index).has(o => and(not(o.get('hasCapability')), holdsExactly(o, d.get('asset')),
    o.get('ownership').cases({ SharedByPredicate: () => o.get('version').eq(u64(0n)) }, no))), 1004])
const release = (d: Term, index: Term) => rules(
  [tx.now.lt(d.get('deadlineMs')), 1005],
  [or(signedBy(d.get('buyer')), d.get('arbiter').has(a => actsFor(a, ESCROW_RELEASE_SCOPE, d.get('asset').get('amount'), d.get('agreement')))), 1006],
  [pays(d, index, 'seller'), 1008])
const refund = (d: Term, index: Term) => rules(
  [or(d.get('deadlineMs').le(tx.now), signedBy(d.get('seller'))), 1007],
  [pays(d, index, 'buyer'), 1008])

export const { program: escrow, ref: ESCROW_REF } = predicate(EscrowDatumTy, EscrowRedeemerTy, (d, action) => action.cases({
  Lock: () => tx.target.cases({ OutputInit: i => lock(d, i) }, reject(1001)),
  Release: () => tx.target.cases({ Input: i => release(d, i) }, reject(1001)),
  Refund: () => tx.target.cases({ Input: i => refund(d, i) }, reject(1001)),
}))

const wireAsset = (r: ResourceEntry) => ({ amount: u256ToBytes(quantity(r)), resourceId: r.resourceId, units: isUnits(r) ? r.units : [] })
const wireTerms = (t: EscrowTerms) => ({ arbiter: t.arbiter && [1, t.arbiter], asset: wireAsset(t.asset), buyer: t.buyer, deadlineMs: t.deadlineMs, seller: t.seller })
const action = (name: 'Lock' | 'Release' | 'Refund') => encodeLedgerCbor(toCbor([name, { _unit: true }]))

export const signEscrowAgreement = (ledger: LedgerRef, a: EscrowAgreement, buyer: Signer, seller: Signer): SignedStatement =>
  signStatement(ledger, ESCROW_AGREEMENT, encodeLedgerCbor(toCbor({ ...wireTerms(a), documentDigest: a.documentDigest })), [buyer, seller])
const escrowDatum = (t: EscrowTerms & { agreement: Uint8Array }) => encodeLedgerCbor(toCbor({ ...wireTerms(t), agreement: t.agreement }))
/** The terms of an object or output that is an escrow, with the digest of its agreement, or null. */
export const readEscrow = (object: Guarding): (EscrowTerms & { agreement: Uint8Array }) | null => readTerms(object, ESCROW_REF, d => {
  const id = (k: string, from = d) => fixedBytes(expectTag(from[k], 'bytes').value), a = asRecord(d.asset!), arbiter = d.arbiter!
  const units = expectTag(a.units, 'array').items.map(u => fixedBytes(expectTag(u, 'bytes').value)), resourceId = id('resourceId', a)
  return { buyer: id('buyer'), seller: id('seller'), arbiter: arbiter.tag === 'null' ? null : fixedBytes(expectTag(expectTag(arbiter, 'array').items[1], 'bytes').value),
    asset: units.length ? { resourceId, units } : { resourceId, amount: bytesToU256(id('amount', a)) }, deadlineMs: expectTag(d.deadlineMs, 'uint').value, agreement: id('agreement') }
}, escrowDatum)
/** The output that locks the asset; the intent must name the agreement among its statements. */
export const lockEscrow = (ledger: LedgerRef, t: EscrowTerms, agreement: SignedStatement): NewOutput => ({
  ownership: { kind: 'sharedByPredicate', domainId: ledger.domainId, predicateRef: ESCROW_REF, paramsDigest: ESCROW_AGREEMENT },
  resources: [t.asset], datum: escrowDatum({ ...t, agreement: statementDigest(agreement.core) }), redeemer: action('Lock'),
})
/** Settle one escrow: its input and the payout allocated to it. */
export function settleEscrow(object: ObjectRef, t: EscrowTerms, how: 'Release' | 'Refund'): { input: Guarded; output: NewOutput } {
  return { input: { object, redeemer: action(how) }, output: { resources: [t.asset], allocatedTo: object,
    ownership: { kind: 'ownedByPrincipal', principalId: how === 'Release' ? t.seller : t.buyer } } }
}
