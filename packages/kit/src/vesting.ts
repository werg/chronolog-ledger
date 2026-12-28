import { codec, utf8, type Of } from '@chronolog-ledger/core'
import type { Speaking } from './account.js'
import { accountOf } from './accounts.js'
import type { Asking, IntentPlan, Party, Thing } from './intent.js'
import { unvested } from './sums.js'

/**
 * Something that becomes somebody's over time (`crates/contracts/vesting`): nothing before `cliffMs`, evenly from `startMs` on, all of it at `endMs`. With all three
 * times the same it is locked until then. A `canceller`, if there is one, may stop it: what has vested is still the beneficiary's, and the rest goes to them.
 * Where nobody can stop it, rows do as well: one for each day (`setAside` with `fromDay`).
 */
const { amount, choice, id, nullable, record, u64 } = codec
export const VestingTerms = record({ beneficiary: id, canceller: nullable(id), resourceId: id, total: amount, startMs: u64, cliffMs: u64, endMs: u64 })
export type VestingTerms = Of<typeof VestingTerms>
const VestingWish = choice({ begin: { terms: VestingTerms }, claim: { more: amount }, cancel: {} })
/** What the contract keeps under `VESTING_KEY`: its terms, and what it has paid the beneficiary. */
export const Vesting = record({ paid: amount, terms: VestingTerms })
export type Vesting = Of<typeof Vesting>
export const VESTING_KEY = utf8('vesting')

/** Lock `total` of `from`'s on these terms. */
export function vest(program: Uint8Array, from: Party, terms: VestingTerms): IntentPlan {
  const at: Asking = { thing: null, program, input: VestingWish.encode({ kind: 'begin', terms }) }
  return { asks: [at], takes: [{ from: { owner: accountOf(from), resourceId: terms.resourceId }, amount: terms.total, to: at, by: from }] }
}
const asked = (at: Thing, t: VestingTerms, wish: Of<typeof VestingWish>, to: Uint8Array, by: Speaking): IntentPlan => ({ asks: [{ ...at, input: VestingWish.encode(wish),
  rows: [{ owner: at.thing, resourceId: t.resourceId }], pays: [{ of: t.resourceId, to }], signers: by.signers ?? [], after: by.accounts ?? [] }] })
/**
 * Pay out all that has vested. Anybody may ask for it, `who`, and only the beneficiary gets it. `more`: what lies there beside what was locked, which is theirs
 * at once.
 */
export const claimVested = (at: Thing, t: VestingTerms, who: Uint8Array, more = 0n): IntentPlan => asked(at, t, { kind: 'claim', more }, t.beneficiary, { signers: [who] })
/** Stop it, on the word of its canceller: a person who signs, or an account whose members agree. */
export function cancelVesting(at: Thing, t: VestingTerms, by: Speaking): IntentPlan {
  if (!t.canceller) throw new TypeError('vesting: cannot be cancelled')
  return asked(at, t, { kind: 'cancel' }, t.canceller, by)
}
/** How much of it nobody can have yet, as the contract counts it. */
export const unvestedAt = (t: VestingTerms, nowMs: bigint): bigint => unvested(t.total, t.startMs, t.cliffMs, t.endMs, nowMs)
