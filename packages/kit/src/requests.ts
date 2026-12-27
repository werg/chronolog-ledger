import { equalBytes, fromHex, Marked, markKey, topic, toHex, treeRowPath, txId, type Path } from '@chronolog-ledger/core'
import { pay } from './accounts.js'
import { buildIntent, type IntentPlan, type LedgerId } from './intent.js'

/**
 * What a program that has no key asks a person to pay: a request for a payment as JSON, such as one a program in a Chronolog OS leaves for whoever looks at it
 * (`openRequests`, with `kind` 'ledger.pay'). The person sees the ledger's review of the transaction it makes and signs that. The program's words are not in it.
 */
export interface PaymentRequest {
  /** `to` and `asset`: ids as hex. `amount`: in the asset's smallest unit, as a decimal number in a string. */
  readonly body: unknown
  /** The id it is carried out under, once at most, as hex (`onceId`). Whoever keeps the requests gives each its own, so two equal ones are two payments. */
  readonly once: string
}
export const PAYMENT_REQUEST = 'ledger.pay'

const idOf = (value: unknown, what: string): Uint8Array => {
  if (typeof value !== 'string' || !/^[0-9a-f]{64}$/u.test(value)) throw new TypeError(`request: ${what} is not an id`)
  return fromHex(value)
}
/** The payment out of the key's account `from`. It throws for a request that says anything else than one payment, so that nothing in it goes unseen. */
export function askedPayment({ body, once }: PaymentRequest, from: Uint8Array): IntentPlan {
  if (typeof body !== 'object' || body === null || Object.keys(body).sort().join() !== 'amount,asset,to') throw new TypeError('request: not a payment')
  const { to, asset, amount } = body as Record<string, unknown>
  if (typeof amount !== 'string' || !/^[1-9][0-9]{0,38}$/u.test(amount) || BigInt(amount) >> 128n) throw new TypeError('request: not an amount')
  return pay({ from, to: idOf(to, 'to'), resourceId: idOf(asset, 'asset'), amount: BigInt(amount), once: { id: idOf(once, 'once'), at: from } })
}
/** Where the ledger at `domain` says what was carried out under the request's id for `from`, as `LogApplicationSession.show` names it. */
export const paidPath = (domain: string, { once }: Pick<PaymentRequest, 'once'>, from: Uint8Array): Path =>
  treeRowPath(domain, markKey(topic('account', from), { kind: 'once', onceId: idOf(once, 'once') }))
/**
 * What the row there says. `open`: not paid so far. Once the request's time is over, nobody can pay it any more, and the ledger forgets later that it was paid.
 * `other`: `from` carried out something else under this id, so that this request is never paid. Whoever only looks whether a row is there takes that for a payment.
 */
export function paidBy(ledger: LedgerId, request: PaymentRequest, from: Uint8Array, row: Uint8Array | null): 'open' | 'paid' | 'other' {
  if (row === null) return 'open'
  return equalBytes(Marked.decode(row).txId, txId(buildIntent({ ...ledger, author: null }, askedPayment(request, from)))) ? 'paid' : 'other'
}
/** What a program writes to ask for it. */
export const paymentRequest = (p: { readonly to: Uint8Array; readonly resourceId: Uint8Array; readonly amount: bigint }): { to: string; asset: string; amount: string } =>
  ({ to: toHex(p.to), asset: toHex(p.resourceId), amount: String(p.amount) })
