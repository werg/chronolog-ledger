import { compareBytes, encodeUtf8LenPrefixed, equalBytes, expectTag, fixedBytes, asRecord, freshObjectId, planId, prefixedHash, principalId, statementDigest, toHex, verifyMLDSA65Sync, type Capability, type IntentBody, type ObjectRef, type ResourceEntry, type SignedStatement, type VersionedObject, statementType } from '@chronolog-ledger/core'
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
/** Nobody twice, every weight positive, and a threshold the members can reach; in whatever order they are. */
function readable(g: Group): Group {
  const sum = g.members.reduce((n, m) => n + m.weight, 0n)
  if (!g.members.length || g.members.length > MAX_MEMBERS || new Set(g.members.map(m => toHex(m.who))).size < g.members.length || g.members.some(m => m.weight <= 0n) ||
      g.threshold <= 0n || g.threshold > sum || sum >= 1n << 63n) throw new TypeError('group: members')
  return g
}
/** The same group, sorted: how this module writes one. A genesis may name members before their ids are known, so readers take any order. */
export const checkGroup = (g: Group): Group =>
  ({ members: [...readable(g).members].sort((a, b) => compareBytes(a.who, b.who)), threshold: g.threshold })
export const wireMembers = (g: Group) => g.members.map(m => ({ weight: m.weight, who: m.who }))
type Fields = ReturnType<typeof asRecord>
const id32 = (d: Fields, k: string) => fixedBytes(expectTag(d[k], 'bytes').value), int = (d: Fields, k: string) => expectTag(d[k], 'uint').value
const readGroup = (d: Fields): Group => readable({ threshold: int(d, 'threshold'),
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
/**
 * Other members, or another threshold. What the treasury holds and its accounts stay as they are;
 * approvals given before are void. What it passed on before (`passOn`, `allow`) stays valid: someone who
 * leaves may still hold a right to mint. Name in `ends` what is to end in the same transition.
 */
export function changeMembers(object: VersionedObject, signers: readonly Uint8Array[], next: Group, ends: readonly ObjectRef[] = []): IntentPlan {
  const { resources, capability } = object, { redeemer } = spendTreasury(object)
  return { signers, inputs: [spendTreasury(object)], outputs: [{ ...treasuryOf(next, { resources, capability }), successorOf: object }],
    ...(ends.length ? { revoke: ends.map(({ objectId, version }) => ({ objectId, version, redeemer })) } : {}) }
}
export interface Approval { statement: SignedStatement; publicKey: Uint8Array }
/** How many entries of one member `countApprovals` checks a signature of. */
export const MAX_TRIES = 8
/**
 * The approvals of `body` that count, one a member, and what they weigh. `given` may come from anyone:
 * whatever is not a good approval is passed over, whatever it is. Of entries in one member's name only the
 * first `MAX_TRIES` that approve this body are checked, so that strangers can't make it slow. Whoever
 * collects approvals checks each when it comes in and drops a bad one, and nobody is crowded out.
 */
export function countApprovals(body: IntentBody, group: Group, given: readonly Approval[]): { weight: bigint; approvals: Approval[] } {
  const { logId, domainId, authorityCutMs } = body, payload = wire({ plan: planId(body) }), digests = given.map(g => {
    try { return { g, who: toHex(principalId(g.publicKey)), digest: toHex(statementDigest(g.statement.core)) } } catch { return null }
  })
  const good = (g: Approval, digest: Uint8Array) => { try { return g.statement.signatures.length === 1 && verifyMLDSA65Sync(g.publicKey, digest, g.statement.signatures[0]!) } catch { return false } }
  let weight = 0n
  const approvals = group.members.flatMap(m => {
    const digest = statementDigest({ logId, domainId, authorityCutMs, typeId: TREASURY_APPROVAL, payload, signers: [m.who] }), who = toHex(m.who), wants = toHex(digest)
    const one = digests.filter(d => d?.who === who && d.digest === wants).slice(0, MAX_TRIES).find(d => good(d!.g, digest))
    if (!one) return []
    weight += m.weight
    return [one.g]
  })
  return { weight, approvals }
}

/** What every object of a ledger's first state was made by. It follows from the ledger's id alone. */
export const genesisId = (ledger: LedgerId) => prefixedHash('chronolog-ledger/genesis/v1', fixedBytes(ledger.logId), encodeUtf8LenPrefixed(ledger.domainId))
/**
 * A treasury that is there from a ledger's first state on, as its object number `index`; the numbers of
 * a genesis' objects go from 0 up without a gap. Its account is known before anything it holds, so it
 * can be the issuer of an asset (`asset(ledger, genesisTreasury(ledger, 0).account, ...)`): then no
 * single key made it, and its members alone can mint, burn, and end the rights to.
 */
export function genesisTreasury(ledger: LedgerId, index: number): { account: Uint8Array; found(g: Group, capability?: Capability): VersionedObject } {
  const createdTxId = genesisId(ledger), objectId = freshObjectId(createdTxId, index)
  return { account: accountOf({ objectId }), found(g, capability) {
    const { ownership, datum } = treasuryOf(g, {})
    return { objectId, version: 0n, domainId: ledger.domainId, ownership, resources: [], datum: datum!, capability: capability ?? null,
      provenance: { originLogId: ledger.logId, originDomainId: ledger.domainId, createdTxId } }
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
