import {
  asRecord, bytesToU256, expectTag, fixedBytes, isUnits, quantity, u256ToBytes, type ResourceEntry, type VersionedObject,
} from '@chronolog-ledger/core'
import { Bytes32Ty, recordTy, ResourceEntryView, U256Ty, U64Ty, UnitTy, variantTy } from '@chronolog-ledger/crl-ref'
import { action, guardedBy, readTerms, wire, type Guarding } from './codec.js'
import { allocated, and, continues, held, holdsExactly, paysTo, predicate, reject, rules, signedBy, tx, u256, when, type Term } from './dsl.js'
import type { IntentPlan, NewOutput } from './intent.js'

/**
 * Trading without a middleman. Two people who both sign swap in one plain transition (`swap`). An
 * offer lets a stranger accept later: the goods wait in it, and whoever pays the maker the price
 * takes them. An order sells an amount at a rate, whole or in parts, what is unsold staying on
 * offer. Both are open until `expiresMs`; the maker may withdraw at any time.
 */
export interface OfferTerms { maker: Uint8Array; price: ResourceEntry; expiresMs: bigint }
/** `num` of `payIn` for every `den` of `sells`, rounded up in the maker's favour. */
export interface OrderTerms { maker: Uint8Array; sells: Uint8Array; payIn: Uint8Array; num: bigint; den: bigint; expiresMs: bigint }
export const OFFER_ERRORS: Readonly<Record<number, string>> = {
  1401: 'offer:wrong_action', 1402: 'offer:expired', 1403: 'offer:not_paid', 1404: 'offer:not_maker', 1405: 'offer:nothing_taken' }
export const OfferRedeemerTy = variantTy({ Take: UnitTy, Withdraw: UnitTy })
const guard = (d: Term, act: Term, take: (index: Term) => Term) => tx.target.cases({ Input: i => act.cases({
  Take: () => when(tx.now.lt(d.get('expiresMs')), take(i), reject(1402)),
  Withdraw: () => rules([signedBy(d.get('maker')), 1404]) }) }, reject(1401))

export const OfferDatumTy = recordTy({ expiresMs: U64Ty, maker: Bytes32Ty, price: ResourceEntryView })
export const { program: offer, ref: OFFER_REF } = predicate(OfferDatumTy, OfferRedeemerTy, (d, act) => guard(d, act, i =>
  rules([allocated(i, o => and(paysTo(o, d.get('maker')), holdsExactly(o, d.get('price')))), 1403])))

export const OrderDatumTy = recordTy({ den: U256Ty, expiresMs: U64Ty, maker: Bytes32Ty, num: U256Ty, payIn: Bytes32Ty, sells: Bytes32Ty })
const zero = u256(0n)
/** What stays on offer: what the output that continues input `i` holds. */
const unsold = (d: Term, i: Term) => tx.outputs.fold(zero, (o, n) => when(continues(o, i), held(o, d.get('sells')), n))
/** `pays * den / num >= sold` in whole numbers is exactly `pays >= sold * num / den`, so nothing rounds against the maker. */
const covers = (d: Term, i: Term, sold: Term) => tx.outputs.any(o => and(o.get('allocatedTo').is(i), paysTo(o, d.get('maker')),
  held(o, d.get('payIn')).mulDiv(d.get('den'), d.get('num')).has(paidFor => sold.le(paidFor))))
export const { program: order, ref: ORDER_REF } = predicate(OrderDatumTy, OfferRedeemerTy, (d, act) => guard(d, act, i =>
  tx.inputs.at(i).match(reject(1401), o => held(o, d.get('sells')).sub(unsold(d, i)).match(reject(1405), sold =>
    rules([zero.lt(sold), 1405], [covers(d, i, sold), 1403])))))

type Fields = ReturnType<typeof asRecord>
const id = (d: Fields, k: string) => fixedBytes(expectTag(d[k], 'bytes').value)
const wireEntry = (r: ResourceEntry) => ({ amount: u256ToBytes(quantity(r)), resourceId: r.resourceId, units: isUnits(r) ? r.units : [] })
const owner = (principalId: Uint8Array) => ({ kind: 'ownedByPrincipal' as const, principalId })

const offerDatum = (t: OfferTerms) => wire({ expiresMs: t.expiresMs, maker: t.maker, price: wireEntry(t.price) })
/** The output that offers `goods` for a price. */
export const makeOffer = (t: OfferTerms, goods: ResourceEntry[]): NewOutput => ({ ownership: guardedBy(OFFER_REF), datum: offerDatum(t), resources: goods })
export const readOffer = (object: Guarding): OfferTerms | null => readTerms(object, OFFER_REF, d => {
  const p = asRecord(d.price!), units = expectTag(p.units, 'array').items.map(u => fixedBytes(expectTag(u, 'bytes').value))
  return { maker: id(d, 'maker'), expiresMs: expectTag(d.expiresMs, 'uint').value,
    price: units.length ? { resourceId: id(p, 'resourceId'), units } : { resourceId: id(p, 'resourceId'), amount: bytesToU256(id(p, 'amount')) } }
}, offerDatum)
/** What a taker pays with: objects they own, and what goes back to them. */
export interface PayWith { from: readonly VersionedObject[]; change?: readonly ResourceEntry[] }
const paying = (by: Uint8Array, p: PayWith) => ({ inputs: p.from.map(object => ({ object })), change: (p.change ?? []).map(r => ({ ownership: owner(by), resources: [r] })) })
export function takeOffer(object: VersionedObject, t: OfferTerms, by: Uint8Array, payment: PayWith): IntentPlan {
  const { inputs, change } = paying(by, payment)
  return { signers: [by], inputs: [{ object, redeemer: action('Take') }, ...inputs], outputs: [
    { ownership: owner(t.maker), resources: [t.price], allocatedTo: object }, { ownership: owner(by), resources: object.resources }, ...change] }
}

const orderDatum = (t: OrderTerms) => wire({ den: u256ToBytes(t.den), expiresMs: t.expiresMs, maker: t.maker, num: u256ToBytes(t.num), payIn: t.payIn, sells: t.sells })
/** The output that puts `amount` up for sale at a rate. */
export function makeOrder(t: OrderTerms, amount: bigint): NewOutput {
  if (t.num <= 0n || t.den <= 0n) throw new TypeError('order: rate')
  return { ownership: guardedBy(ORDER_REF), datum: orderDatum(t), resources: [{ resourceId: t.sells, amount }] }
}
export const readOrder = (object: Guarding): OrderTerms | null => readTerms(object, ORDER_REF, d => ({ maker: id(d, 'maker'), sells: id(d, 'sells'),
  payIn: id(d, 'payIn'), num: bytesToU256(id(d, 'num')), den: bytesToU256(id(d, 'den')), expiresMs: expectTag(d.expiresMs, 'uint').value }), orderDatum)
/** What `amount` of an order costs. */
export const orderPrice = (t: OrderTerms, amount: bigint) => (amount * t.num + t.den - 1n) / t.den
export function takeOrder(object: VersionedObject, t: OrderTerms, amount: bigint, by: Uint8Array, payment: PayWith): IntentPlan {
  const [r] = object.resources
  if (!r || isUnits(r) || amount <= 0n || amount > r.amount) throw new TypeError('order: amount')
  const { inputs, change } = paying(by, payment), rest = r.amount - amount
  return { signers: [by], inputs: [{ object, redeemer: action('Take') }, ...inputs], outputs: [
    { ownership: owner(t.maker), resources: [{ resourceId: t.payIn, amount: orderPrice(t, amount) }], allocatedTo: object },
    { ownership: owner(by), resources: [{ resourceId: t.sells, amount }] },
    ...(rest ? [{ ownership: object.ownership, datum: object.datum, resources: [{ resourceId: t.sells, amount: rest }], successorOf: object }] : []), ...change] }
}
/** The maker takes back an offer or what is left of an order. */
export const withdrawOffer = (object: VersionedObject, maker: Uint8Array): IntentPlan => ({ signers: [maker],
  inputs: [{ object, redeemer: action('Withdraw') }], outputs: [{ ownership: owner(maker), resources: object.resources }] })

export interface SwapSide { who: Uint8Array; gives: VersionedObject }
/** Two owners exchange objects. Both sign; neither can get only half. */
export const swap = (a: SwapSide, b: SwapSide): IntentPlan => ({ signers: [a.who, b.who], inputs: [{ object: a.gives }, { object: b.gives }],
  outputs: [{ ownership: owner(b.who), resources: a.gives.resources }, { ownership: owner(a.who), resources: b.gives.resources }] })
