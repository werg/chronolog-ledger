import { type ResourceEntry, type VersionedObject } from '../../core/src/index.js';
import { type Guarding } from './codec.js';
import type { IntentPlan, NewOutput } from './intent.js';
/**
 * Trading without a middleman. Two people who both sign swap in one plain transition (`swap`). An
 * offer lets a stranger accept later: the goods wait in it, and whoever pays the maker the price
 * takes them. An order sells an amount at a rate, whole or in parts, what is unsold staying on
 * offer. Both are open until `expiresMs`; the maker may withdraw at any time.
 */
export interface OfferTerms {
    maker: Uint8Array;
    price: ResourceEntry;
    expiresMs: bigint;
}
/** `num` of `payIn` for every `den` of `sells`, rounded up in the maker's favour. */
export interface OrderTerms {
    maker: Uint8Array;
    sells: Uint8Array;
    payIn: Uint8Array;
    num: bigint;
    den: bigint;
    expiresMs: bigint;
}
export declare const OFFER_ERRORS: Readonly<Record<number, string>>;
export declare const OfferRedeemerTy: import("../../crl-ref/src/index.js").Ty;
export declare const OfferDatumTy: import("../../crl-ref/src/index.js").Ty;
export declare const offer: import("../../crl-ref/src/index.js").Program, OFFER_REF: import("../../core/src/index.js").CasRef;
export declare const OrderDatumTy: import("../../crl-ref/src/index.js").Ty;
export declare const order: import("../../crl-ref/src/index.js").Program, ORDER_REF: import("../../core/src/index.js").CasRef;
/** The output that offers `goods` for a price. */
export declare const makeOffer: (t: OfferTerms, goods: ResourceEntry[]) => NewOutput;
export declare const readOffer: (object: Guarding) => OfferTerms | null;
/** What a taker pays with: objects they own, and what goes back to them. */
export interface PayWith {
    from: readonly VersionedObject[];
    change?: readonly ResourceEntry[];
}
export declare function takeOffer(object: VersionedObject, t: OfferTerms, by: Uint8Array, payment: PayWith): IntentPlan;
/** The output that puts `amount` up for sale at a rate. */
export declare function makeOrder(t: OrderTerms, amount: bigint): NewOutput;
export declare const readOrder: (object: Guarding) => OrderTerms | null;
/** What `amount` of an order costs. */
export declare const orderPrice: (t: OrderTerms, amount: bigint) => bigint;
export declare function takeOrder(object: VersionedObject, t: OrderTerms, amount: bigint, by: Uint8Array, payment: PayWith): IntentPlan;
/** The maker takes back an offer or what is left of an order. */
export declare const withdrawOffer: (object: VersionedObject, maker: Uint8Array) => IntentPlan;
export interface SwapSide {
    who: Uint8Array;
    gives: VersionedObject;
}
/** Two owners exchange objects. Both sign; neither can get only half. */
export declare const swap: (a: SwapSide, b: SwapSide) => IntentPlan;
