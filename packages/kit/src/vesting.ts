import { codec, utf8, type Of } from '@chronolog-ledger/core'
import type { Speaking } from './account.js'
import { accountOf } from './accounts.js'
import type { Asking, IntentPlan, Party, Thing } from './intent.js'

/**
 * Something that becomes somebody's over time (`crates/contracts/vesting`): nothing before `cliffMs`, evenly from `startMs` on, all of it at `endMs`. With all three
 * times the same it is locked until then. A `canceller`, if there is one, may stop it: what has vested is still the beneficiary's, and the rest goes to them.
 * Where nobody can stop it, rows do as well: one for each day (`setAside` with `fromDay`).
 */
const { amount, choice, id, nullable, record, u64 } = codec
export const VestingTerms = record({ beneficiary: id, canceller: nullable(id), resourceId: id, total: amount, startMs: u64, cliffMs: u64, endMs: u64 })
export type VestingTerms = Of<typeof VestingTerms>
const VestingWish = choice({ begin: { terms: VestingTerms }, claim: {}, cancel: {} })
export const TERMS_KEY = utf8('terms')

/** Lock `total` of `from`'s on these terms. */
export function vest(program: Uint8Array, from: Party, terms: VestingTerms): IntentPlan {
  const at: Asking = { thing: null, program, input: VestingWish.encode({ kind: 'begin', terms }), reads: [TERMS_KEY] }
  return { asks: [at], takes: [{ from: { owner: accountOf(from), resourceId: terms.resourceId }, amount: terms.total, to: at, by: from }] }
}
const asked = (at: Thing, t: VestingTerms, kind: 'claim' | 'cancel', to: Uint8Array, by: Speaking): IntentPlan => ({ asks: [{ ...at, input: VestingWish.encode({ kind }), reads: [TERMS_KEY],
  rows: [{ owner: at.thing, resourceId: t.resourceId }], pays: [{ of: t.resourceId, to }], signers: by.signers ?? [], after: by.accounts ?? [] }] })
/** Pay out all that has vested. Anybody may ask for it, `who`, and only the beneficiary gets it. */
export const claimVested = (at: Thing, t: VestingTerms, who: Uint8Array): IntentPlan => asked(at, t, 'claim', t.beneficiary, { signers: [who] })
/** Stop it, on the word of its canceller: a person who signs, or an account whose members agree. */
export function cancelVesting(at: Thing, t: VestingTerms, by: Speaking): IntentPlan {
  if (!t.canceller) throw new TypeError('vesting: cannot be cancelled')
  return asked(at, t, 'cancel', t.canceller, by)
}
/** How much of it nobody can have yet, as the contract counts it. */
export const unvestedAt = (t: VestingTerms, nowMs: bigint): bigint => nowMs >= t.endMs ? 0n : nowMs < t.cliffMs || nowMs <= t.startMs ? t.total : t.total - t.total * (nowMs - t.startMs) / (t.endMs - t.startMs)
