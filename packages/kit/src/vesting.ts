import { expectTag, fixedBytes, u256ToBytes, bytesToU256, type ResourceEntry, type VersionedObject } from '@chronolog-ledger/core'
import { Bytes32Ty, option, recordTy, U256Ty, U64Ty, UnitTy, variantTy } from '@chronolog-ledger/crl-ref'
import { action, guardedBy, readTerms, wire, type Guarding } from './codec.js'
import { and, allocated, continues, held, or, paysTo, predicate, reject, rules, self, signedBy, tx, u256, when, yes, type Term } from './dsl.js'
import type { IntentPlan, NewOutput } from './intent.js'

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
  1201: 'vesting:wrong_action', 1202: 'vesting:not_beneficiary', 1203: 'vesting:not_vested', 1204: 'vesting:not_canceller', 1205: 'vesting:wrong_payout' }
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
const claim = (d: Term, i: Term) => rules([signedBy(d.get('beneficiary')), 1202],
  [unvested(d).let(rest => or(rest.eq(zero), tx.outputs.any(o => and(continues(o, i), rest.le(held(o, d.get('resourceId'))))))), 1203])
const cancel = (d: Term, i: Term) => rules([d.get('canceller').has(signedBy), 1204],
  [self(i, o => held(o, d.get('resourceId')).sub(unvested(d)).match(yes, due => or(due.eq(zero),
    and(allocated(i, out => paysTo(out, d.get('beneficiary'))), tx.outputs.any(out => and(out.get('allocatedTo').is(i), due.le(held(out, d.get('resourceId'))))))))), 1205])
export const { program: vesting, ref: VESTING_REF } = predicate(VestingDatumTy, VestingRedeemerTy, (d, act) => tx.target.cases({
  Input: i => act.cases({ Claim: () => claim(d, i), Cancel: () => cancel(d, i) }) }, reject(1201)))

const datum = (t: VestingTerms) => wire({ beneficiary: t.beneficiary, canceller: t.canceller && [1, t.canceller], cliffMs: t.cliffMs, endMs: t.endMs,
  resourceId: t.resourceId, startMs: t.startMs, total: u256ToBytes(t.total) })
/** The output that locks `total` on these terms. */
export function vest(t: VestingTerms): NewOutput {
  if (!(t.total > 0n && t.startMs <= t.cliffMs && t.cliffMs <= t.endMs)) throw new TypeError('vesting: terms')
  return { ownership: guardedBy(VESTING_REF), datum: datum(t), resources: [{ resourceId: t.resourceId, amount: t.total }] }
}
export const readVesting = (object: Guarding): VestingTerms | null => readTerms(object, VESTING_REF, d => {
  const id = (k: string) => fixedBytes(expectTag(d[k], 'bytes').value), at = (k: string) => expectTag(d[k], 'uint').value, c = d.canceller!
  return { beneficiary: id('beneficiary'), canceller: c.tag === 'null' ? null : fixedBytes(expectTag(expectTag(c, 'array').items[1], 'bytes').value),
    resourceId: id('resourceId'), total: bytesToU256(id('total')), startMs: at('startMs'), cliffMs: at('cliffMs'), endMs: at('endMs') }
}, datum)
/** What of `t.total` has vested at `nowMs`, as the predicate counts it. */
export const vestedAt = (t: VestingTerms, nowMs: bigint) => nowMs >= t.endMs ? t.total : nowMs < t.cliffMs ? 0n
  : t.total * (nowMs - t.startMs) / (t.endMs - t.startMs)
const amountIn = (object: VersionedObject, t: VestingTerms) => {
  const [r] = object.resources
  if (!r || !('amount' in r) || object.resources.length !== 1) throw new TypeError('vesting: object')
  return { all: r.amount, entry: (amount: bigint): ResourceEntry => ({ resourceId: t.resourceId, amount }) }
}
const beneficiary = (t: VestingTerms) => ({ kind: 'ownedByPrincipal' as const, principalId: t.beneficiary })
/** Claim all that has vested by `nowMs`; the fact must not be dated earlier. */
export function claimVested(object: VersionedObject, t: VestingTerms, nowMs: bigint): IntentPlan {
  const { all, entry } = amountIn(object, t), stays = t.total - vestedAt(t, nowMs), due = all - stays
  if (due <= 0n) throw new TypeError('vesting: nothing to claim')
  return { signers: [t.beneficiary], validFromMs: nowMs, inputs: [{ object, redeemer: action('Claim') }],
    outputs: [{ ownership: beneficiary(t), resources: [entry(due)] },
      ...(stays ? [{ ownership: object.ownership, datum: object.datum, resources: [entry(stays)], successorOf: object }] : [])] }
}
/** Stop a vesting at `atMs`, the author time of the fact: the beneficiary has what vested by then. */
export function cancelVesting(object: VersionedObject, t: VestingTerms, atMs: bigint): IntentPlan {
  if (!t.canceller) throw new TypeError('vesting: cannot be cancelled')
  const { all, entry } = amountIn(object, t), rest = t.total - vestedAt(t, atMs), back = rest < all ? rest : all, due = all - back
  return { signers: [t.canceller], validFromMs: atMs, validUntilMs: atMs, inputs: [{ object, redeemer: action('Cancel') }],
    outputs: [...(due ? [{ ownership: beneficiary(t), resources: [entry(due)], allocatedTo: object }] : []),
      ...(back ? [{ ownership: { kind: 'ownedByPrincipal' as const, principalId: t.canceller }, resources: [entry(back)] }] : [])] }
}
