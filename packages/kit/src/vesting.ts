import { expectTag, fixedBytes, u256ToBytes, bytesToU256 } from '@chronolog-ledger/core'
import { Bytes32Ty, option, recordTy, U256Ty, U64Ty, UnitTy, variantTy } from '@chronolog-ledger/crl-ref'
import { accountOf, pay, type Party } from './accounts.js'
import { action, readTerms, under, wire, type Guarding } from './codec.js'
import { accept, accountIn, and, emptied, givenBy, givesAsItEnds, goesTo, leaves, or, predicate, reject, rules, self, signedBy, tx, u256, when, yes, type Term } from './dsl.js'
import type { Held, IntentPlan } from './intent.js'

/**
 * Vesting: `total` of an asset becomes `beneficiary`'s over time, nothing before `cliffMs`, evenly
 * from `startMs` on, all of it at `endMs`. The beneficiary claims what has vested whenever they
 * like; what has not stays under the same terms. A `canceller`, if there is one, may stop it: what
 * has vested still goes to the beneficiary, the rest to the canceller. With all three times equal it
 * is a time lock.
 */
export interface VestingTerms {
  beneficiary: Uint8Array
  canceller: Uint8Array | null
  resourceId: Uint8Array
  total: bigint
  startMs: bigint
  cliffMs: bigint
  endMs: bigint
}
export const VESTING_ERRORS: Readonly<Record<number, string>> = {
  1201: 'vesting:wrong_action', 1202: 'vesting:not_beneficiary', 1203: 'vesting:not_vested', 1204: 'vesting:not_canceller', 1205: 'vesting:wrong_payout', 1206: 'vesting:not_empty' }
export const VestingDatumTy = recordTy({ beneficiary: Bytes32Ty, canceller: option(Bytes32Ty), cliffMs: U64Ty, endMs: U64Ty, resourceId: Bytes32Ty,
  startMs: U64Ty, total: U256Ty })
export const VestingRedeemerTy = variantTy({ Cancel: UnitTy, Claim: UnitTy })

const zero = u256(0n)
/**
 * What has not vested: all of it before the cliff, none from the end on. Between them nothing here can fail on terms that `vest` makes: the product is
 * taken whole before it is divided, and what comes out is less than the total. On others all of it stays, until the end.
 */
const unvested = (d: Term) => when(d.get('endMs').le(tx.now), zero, when(tx.now.lt(d.get('cliffMs')), d.get('total'),
  tx.now.sub(d.get('startMs')).match(d.get('total'), gone => d.get('endMs').sub(d.get('startMs')).match(d.get('total'), span =>
    d.get('total').mulDiv(gone.wide(), span.wide()).match(d.get('total'), vested => d.get('total').sub(vested).match(zero, rest => rest))))))
/** What take `t` leaves in the account, which must not be less than what has not vested. Only the beneficiary gets something. */
const claim = (d: Term, t: Term) => rules([signedBy(d.get('beneficiary')), 1202], [goesTo(t, d.get('beneficiary')), 1205],
  [tx.accounts.any(a => and(a.get('owner').eq(t.get('by')), a.get('resourceId').eq(t.get('resourceId')),
    or(a.get('resourceId').ne(d.get('resourceId')), leaves(a, n => unvested(d).le(n))))), 1203])
/** All of it leaves at once, and the beneficiary gets what has vested. So nobody can stop it twice and count the same part again. */
const cancel = (d: Term, i: Term) => rules([d.get('canceller').has(signedBy), 1204], [emptied(i, d.get('resourceId')), 1206],
  [self(i, o => accountIn(o.get('objectId'), d.get('resourceId'), a => a.get('balance').has(all => all.sub(unvested(d)).match(yes, due =>
    givenBy(o.get('objectId'), d.get('beneficiary'), d.get('resourceId')).has(n => due.le(n)))))), 1205])
const ends = (d: Term, i: Term) => rules([unvested(d).eq(zero), 1203], [emptied(i, d.get('resourceId')), 1206])
/** Take: `Claim` judges by itself; what is taken while it is stopped is judged where the object ends. */
export const { program: vesting, ref: VESTING_REF } = predicate(VestingDatumTy, VestingRedeemerTy, (d, act) => tx.target.cases({
  Take: i => tx.takes.at(i).match(reject(1201), t => act.cases({ Claim: () => claim(d, t),
    Cancel: () => rules([d.get('canceller').has(signedBy), 1204], [givesAsItEnds(i), 1206]) })),
  Input: i => act.cases({ Claim: () => ends(d, i), Cancel: () => cancel(d, i) }), Output: () => accept }, reject(1201)))

const datum = (t: VestingTerms) => wire({ beneficiary: t.beneficiary, canceller: t.canceller && [1, t.canceller], cliffMs: t.cliffMs, endMs: t.endMs,
  resourceId: t.resourceId, startMs: t.startMs, total: u256ToBytes(t.total) })
/** Lock `total` of `from`'s on these terms. Output 0 is the vesting; whatever else is paid into its account vests with it at the end. */
export function vest(from: Party, t: VestingTerms): IntentPlan {
  if (!(t.total > 0n && t.startMs <= t.cliffMs && t.cliffMs <= t.endMs)) throw new TypeError('vesting: terms')
  return { ...pay({ from, to: { output: 0 }, resourceId: t.resourceId, amount: t.total }), outputs: [under(VESTING_REF, datum(t), action('Claim'))] }
}
export const readVesting = (object: Guarding): VestingTerms | null => readTerms(object, VESTING_REF, d => {
  const id = (k: string) => fixedBytes(expectTag(d[k], 'bytes').value), at = (k: string) => expectTag(d[k], 'uint').value, c = d.canceller!
  return { beneficiary: id('beneficiary'), canceller: c.tag === 'null' ? null : fixedBytes(expectTag(expectTag(c, 'array').items[1], 'bytes').value),
    resourceId: id('resourceId'), total: bytesToU256(id('total')), startMs: at('startMs'), cliffMs: at('cliffMs'), endMs: at('endMs') }
}, datum)
/** What of `t.total` has vested at `nowMs`, as the predicate counts it. */
export const vestedAt = (t: VestingTerms, nowMs: bigint) => nowMs >= t.endMs ? t.total : nowMs < t.cliffMs ? 0n
  : t.total * (nowMs - t.startMs) / (t.endMs - t.startMs)
/** Claim all that has vested by `nowMs` of the `held` in its account; the fact must not be dated earlier. After the end the vesting goes with it. */
export function claimVested(object: Held, t: VestingTerms, held: bigint, nowMs: bigint): IntentPlan {
  const stays = t.total - vestedAt(t, nowMs), due = held - stays, judged = { redeemer: action('Claim') }
  if (due <= 0n) throw new TypeError('vesting: nothing to claim')
  return { signers: [t.beneficiary], validFromMs: nowMs, ...stays ? { refs: [object] } : { inputs: [{ object, ...judged }] },
    takes: [{ from: { owner: accountOf(object), resourceId: t.resourceId }, amount: due, to: t.beneficiary, ...judged }] }
}
/** Stop a vesting at `atMs`, the author time of the fact: of the `held` in its account the beneficiary has what vested by then. */
export function cancelVesting(object: Held, t: VestingTerms, held: bigint, atMs: bigint): IntentPlan {
  if (!t.canceller) throw new TypeError('vesting: cannot be cancelled')
  const rest = t.total - vestedAt(t, atMs), back = rest < held ? rest : held, judged = { redeemer: action('Cancel') }, from = { owner: accountOf(object), resourceId: t.resourceId }
  return { signers: [t.canceller], validFromMs: atMs, validUntilMs: atMs, inputs: [{ object, ...judged }],
    takes: ([[held - back, t.beneficiary], [back, t.canceller]] as const).filter(([n]) => n).map(([amount, to]) => ({ from, amount, to, ...judged })) }
}
