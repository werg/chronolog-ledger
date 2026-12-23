import { compareBytes, encodeUtf8LenPrefixed, equalBytes, expectTag, fixedBytes, asRecord, planId, prefixedHash, principalId, statementDigest, verifyMLDSA65Sync, type Capability, type IntentBody, type ObjectRef, type ResourceEntry, type SignedStatement, type VersionedObject, statementType } from '@chronolog-ledger/core'
import { Bytes32Ty, recordTy, U64Ty, UnitTy, vec, variantTy } from '@chronolog-ledger/crl-ref'
import { accountOf, type OnBehalf } from './accounts.js'
import { action, guardedBy, readTerms, wire, type Guarding } from './codec.js'
import {
  allocated, and, id, inItsName, or, paysTo, predicate, reject, rules, self, signedBy, tx, u64, when, type Term,
} from './dsl.js'
import { signStatement, type IntentPlan, type LedgerId, type LedgerRef, type NewOutput, type Signer } from './intent.js'

/**
 * Shared money and shared powers. A treasury is spent when members of enough weight sign the
 * transition or approved it beforehand: a joint account, a multi-signature wallet, a board. Its
 * money is best kept in its account (`accountOf`): anyone pays in without moving the treasury. An
 * approval names one exact transition, whatever it does: pay, grant an allowance, mint, change the members.
 * It works once, and is void once the treasury has moved. A motion asks a group to pay someone: the money waits
 * in it, members sign their consent whenever they like, each on their own device, and once enough
 * have, anyone may carry it out. After `closesMs` it can only go back.
 *
 * Up to 16 members, each with a weight. `readTreasury` and `readMotion` refuse a group that lists
 * someone twice or cannot reach its threshold.
 */
export interface Member { who: Uint8Array; weight: bigint }
export interface Group { members: readonly Member[]; threshold: bigint }
export const MAX_MEMBERS = 16

export const MembersTy = vec(recordTy({ weight: U64Ty, who: Bytes32Ty }), MAX_MEMBERS)
/** The weight of the members `test` holds for. */
export const weigh = (members: Term, test: (who: Term) => Term) => members.fold(u64(0n), (m, sum) =>
  when(test(m.get('who')), sum.add(m.get('weight')).match(sum, x => x), sum))
/** Sorted, unique, every weight positive, and a threshold the members can reach. */
export function checkGroup(g: Group): Group {
  const members = [...g.members].sort((a, b) => compareBytes(a.who, b.who)), sum = members.reduce((n, m) => n + m.weight, 0n)
  if (!members.length || members.length > MAX_MEMBERS || members.some((m, i) => m.weight <= 0n || (i > 0 && equalBytes(members[i - 1]!.who, m.who))) ||
      g.threshold <= 0n || g.threshold > sum || sum >= 1n << 63n) throw new TypeError('group: members')
  return { members, threshold: g.threshold }
}
export const wireMembers = (g: Group) => g.members.map(m => ({ weight: m.weight, who: m.who }))
type Fields = ReturnType<typeof asRecord>
const id32 = (d: Fields, k: string) => fixedBytes(expectTag(d[k], 'bytes').value), int = (d: Fields, k: string) => expectTag(d[k], 'uint').value
export const readGroup = (d: Fields): Group => checkGroup({ threshold: int(d, 'threshold'),
  members: expectTag(d.members, 'array').items.map(m => ({ who: id32(asRecord(m), 'who'), weight: int(asRecord(m), 'weight') })) })

export const TREASURY_ERRORS: Readonly<Record<number, string>> = { 1301: 'treasury:wrong_action', 1302: 'treasury:not_enough_signers' }
export const TREASURY_APPROVAL = statementType('chronolog-ledger/kit/treasury/approval/v1')
export const ApprovalTy = recordTy({ plan: Bytes32Ty })
/** Whether `who` approved this very plan apart (`approve`). */
export const approvedBy = (who: Term) => tx.statements.any(s => and(s.get('typeId').eq(id(TREASURY_APPROVAL)), s.get('signers').contains(who),
  s.get('payload').decode(ApprovalTy).has(a => a.get('plan').eq(tx.plan))))
export const TreasuryDatumTy = recordTy({ members: MembersTy, threshold: U64Ty })
export const { program: treasury, ref: TREASURY_REF } = predicate(TreasuryDatumTy, UnitTy, d => {
  const agreed = rules([d.get('threshold').le(weigh(d.get('members'), who => or(signedBy(who), approvedBy(who)))), 1302])
  return tx.target.cases(inItsName(agreed), reject(1301))
})
const treasuryDatum = (g: Group) => wire({ members: wireMembers(g), threshold: g.threshold })
/** An output only the group can spend. It may hold a capability: then the group is its holder. */
export const treasuryOf = (g: Group, holds: Pick<NewOutput, 'resources' | 'capability'>): NewOutput =>
  ({ ...holds, ownership: guardedBy(TREASURY_REF), datum: treasuryDatum(checkGroup(g)) })
export const readTreasury = (object: Guarding): Group | null => readTerms(object, TREASURY_REF, readGroup, treasuryDatum)
/**
 * A member's approval of `body`, whoever else signs or approves it. Show them `reviewIntent` of the
 * same body first. The final intent is that body with the approvals among its statements.
 */
export const approve = (body: IntentBody, member: Signer): SignedStatement => signStatement(body, TREASURY_APPROVAL, wire({ plan: planId(body) }), [member])
/** The input that spends a treasury; members of enough weight must sign the plan or have approved it. */
export const spendTreasury = (object: ObjectRef) => ({ object, redeemer: wire({ _unit: true }) })
/**
 * What a treasury does without being spent: `pay` or `payAll` out of its account, `allow` someone to,
 * `revoke` that. It is only read, so payouts do not wait for each other and approvals of other plans
 * stay good. `signers` are members, or whoever carries it out once members of enough weight approved
 * it (`approve`).
 */
export const asTreasury = (object: ObjectRef, signers: readonly Uint8Array[]): OnBehalf => ({ object, redeemer: wire({ _unit: true }), signers })
/** Other members, or another threshold. What the treasury holds and its accounts stay as they are; approvals given before are void. */
export function changeMembers(object: VersionedObject, signers: readonly Uint8Array[], next: Group): IntentPlan {
  const { resources, capability } = object
  return { signers, inputs: [spendTreasury(object)], outputs: [{ ...treasuryOf(next, { resources, capability }), successorOf: object }] }
}
export interface Approval { statement: SignedStatement; publicKey: Uint8Array }
/** The approvals of `body` that count, one a member, and what they weigh. `given` is what came in, from anyone. */
export function countApprovals(body: IntentBody, group: Group, given: readonly Approval[]): { weight: bigint; approvals: Approval[] } {
  const { logId, domainId, authorityCutMs } = body, payload = wire({ plan: planId(body) })
  const approvals = group.members.flatMap(({ who }) => given.filter(({ statement: s, publicKey }) => {
    const digest = statementDigest({ logId, domainId, authorityCutMs, typeId: TREASURY_APPROVAL, payload, signers: [who] })
    return equalBytes(principalId(publicKey), who) && s.signatures.length === 1 && equalBytes(statementDigest(s.core), digest) && verifyMLDSA65Sync(publicKey, digest, s.signatures[0]!)
  }).slice(0, 1))
  return { approvals, weight: group.members.reduce((n, m) => n + (approvals.some(a => equalBytes(principalId(a.publicKey), m.who)) ? m.weight : 0n), 0n) }
}

/**
 * A treasury that is there from a ledger's first state on, known by its name. Its account can issue an
 * asset (`asset(ledger, genesisTreasury(ledger, 'mint').account, ...)`): then no single key made it, and
 * its members alone can mint, burn, and end the rights to.
 */
export function genesisTreasury(ledger: LedgerId, name: string): { account: Uint8Array; found(g: Group, capability?: Capability): VersionedObject } {
  const objectId = prefixedHash('chronolog-ledger/kit/genesis-treasury/v1', ledger.logId, encodeUtf8LenPrefixed(ledger.domainId), encodeUtf8LenPrefixed(name))
  return { account: accountOf({ objectId }), found(g, capability) {
    const { ownership, datum } = treasuryOf(g, {})
    return { objectId, version: 0n, domainId: ledger.domainId, ownership, resources: [], datum: datum!, capability: capability ?? null,
      provenance: { originLogId: ledger.logId, originDomainId: ledger.domainId, createdTxId: new Uint8Array(32) } }
  } }
}

export interface MotionTerms extends Group { payee: Uint8Array; returnTo: Uint8Array; closesMs: bigint }
export const MOTION_CONSENT = statementType('chronolog-ledger/kit/motion/consent/v1')
export const MOTION_ERRORS: Readonly<Record<number, string>> = {
  1311: 'motion:wrong_action', 1312: 'motion:closed', 1313: 'motion:not_carried', 1314: 'motion:wrong_payout', 1315: 'motion:still_open' }
export const MotionDatumTy = recordTy({ closesMs: U64Ty, members: MembersTy, payee: Bytes32Ty, returnTo: Bytes32Ty, threshold: U64Ty })
export const MotionRedeemerTy = variantTy({ Carry: UnitTy, Return: UnitTy })
export const ConsentTy = recordTy({ motion: Bytes32Ty, version: U64Ty })

/** All the motion holds goes to `who` in one output. */
const paysAll = (d: Term, i: Term, who: string) => self(i, m => allocated(i, o => and(paysTo(o, d.get(who)), o.get('resources').eq(m.get('resources')))))
const consents = (m: Term) => (who: Term) => tx.statements.any(s => and(s.get('typeId').eq(id(MOTION_CONSENT)), s.get('signers').contains(who),
  s.get('payload').decode(ConsentTy).has(c => and(c.get('motion').eq(m.get('objectId')), c.get('version').eq(m.get('version'))))))
const carry = (d: Term, i: Term) => rules([tx.now.lt(d.get('closesMs')), 1312],
  [self(i, m => d.get('threshold').le(weigh(d.get('members'), who => or(signedBy(who), consents(m)(who))))), 1313],
  [paysAll(d, i, 'payee'), 1314])
const giveBack = (d: Term, i: Term) => rules([or(d.get('closesMs').le(tx.now), signedBy(d.get('payee'))), 1315], [paysAll(d, i, 'returnTo'), 1314])
export const { program: motion, ref: MOTION_REF } = predicate(MotionDatumTy, MotionRedeemerTy, (d, act) => tx.target.cases({
  Input: i => act.cases({ Carry: () => carry(d, i), Return: () => giveBack(d, i) }) }, reject(1311)))

const motionDatum = (t: MotionTerms) => wire({ closesMs: t.closesMs, members: wireMembers(t), payee: t.payee, returnTo: t.returnTo, threshold: t.threshold })
/** The output that puts money to a motion. */
export const moveThat = (t: MotionTerms, resources: ResourceEntry[]): NewOutput =>
  ({ ownership: guardedBy(MOTION_REF), datum: motionDatum({ ...t, ...checkGroup(t) }), resources })
export const readMotion = (object: Guarding): MotionTerms | null => readTerms(object, MOTION_REF, d =>
  ({ ...readGroup(d), closesMs: int(d, 'closesMs'), payee: id32(d, 'payee'), returnTo: id32(d, 'returnTo') }), motionDatum)
/** A member's consent, for this motion only. It cannot be taken back. */
export const consent = (ledger: LedgerRef, object: ObjectRef, member: Signer): SignedStatement =>
  signStatement(ledger, MOTION_CONSENT, wire({ motion: object.objectId, version: object.version }), [member])
const settle = (object: VersionedObject, name: 'Carry' | 'Return', to: Uint8Array, by: Uint8Array): IntentPlan => ({ signers: [by],
  inputs: [{ object, redeemer: action(name) }], outputs: [{ ownership: { kind: 'ownedByPrincipal', principalId: to }, resources: object.resources, allocatedTo: object }] })
/** Pay the payee, with consents of enough weight. Anyone may. */
export const carryMotion = (object: VersionedObject, t: MotionTerms, consents: readonly SignedStatement[], by: Uint8Array): IntentPlan =>
  ({ ...settle(object, 'Carry', t.payee, by), statements: consents })
/** Return the money of a motion that closed, or that its payee declines. */
export const returnMotion = (object: VersionedObject, t: MotionTerms, by: Uint8Array): IntentPlan => settle(object, 'Return', t.returnTo, by)
