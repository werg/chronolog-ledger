import { asRecord, compareBytes, equalBytes, expectTag, fixedBytes, type CborVal, type ObjectRef, type VersionedObject } from '@chronolog-ledger/core'
import { Bytes32Ty, option, recordTy, U64Ty, UnitTy, variantTy, vec } from '@chronolog-ledger/crl-ref'
import type { OnBehalf } from './accounts.js'
import { action, guardedBy, readTerms, wire, type Guarding } from './codec.js'
import { and, inItsName, no, or, predicate, reject, rules, self, signedBy, tx, yes, type Term } from './dsl.js'
import type { Guarded, IntentPlan, NewOutput } from './intent.js'
import { approvedBy, checkGroup, MembersTy, weigh, wireMembers, type Group } from './treasury.js'

/**
 * One account for a person with several devices. Every device has a key of its own, and any one of
 * them pays from the account, grants and revokes allowances over it, and adds a device. The account's
 * address (`accountOf`) stays the same whatever the devices are, so others pay the person, not a
 * device. Pay from it as from any account: `pay({ from: asPerson(object, device), … })`.
 *
 * Every other change, such as removing a device, takes a while: a device proposes it
 * (`proposeChange`), and `waitMs` later anyone can put it in place (`finishChange`). Until then any
 * device stops it (`stopChange`), and so do the people the owner chose for `recovery`, enough of them
 * together. Those people can propose a change too, which is how someone gets back in who lost every
 * device. And they and a device together change anything at once (`changeNow`).
 *
 * So whoever steals a device can spend what is in the account, but cannot shut its owner out: the
 * owner's other devices stop that, and with the people they chose they remove the stolen device at
 * once. Two devices agreeing is not enough for that, since a thief can add a device to agree with.
 * What this cannot do:
 * - Without `recovery`, a stolen device and the others stop each other for good.
 * - Someone whose only device left is the stolen one cannot be helped: it stops every recovery.
 * - Allowances outlive the device that granted them. After a theft, revoke those you do not know.
 * To bound what a phone can lose, leave it off the list and give its key an allowance with an amount
 * per day (`allow`), which the kernel counts. Choose a wait longer than the person is ever offline, and
 * much longer than the ledger takes to become final.
 *
 * Contracts that ask for a signature name a key. Where one also takes a power to act (`actsFor`), the
 * person's account can grant it to a device: `empower({ from: asPerson(object, device), … })`.
 */
export interface PersonRules {
  devices: readonly Uint8Array[]
  /** Who can help: the people the owner chose, and how many of them it takes. */
  recovery: Group | null
  waitMs: bigint
}
export interface PersonTerms extends PersonRules {
  /** A change under way: these rules can take over at `readyAtMs`, unless someone stops them. */
  pending: PersonRules & { readyAtMs: bigint } | null
}
export const MAX_DEVICES = 16
export const PERSON_ERRORS: Readonly<Record<number, string>> = {
  1331: 'person:wrong_action', 1332: 'person:not_a_device', 1333: 'person:not_agreed', 1334: 'person:too_soon', 1335: 'person:wrong_successor' }

/** Without `recovery` there are no members, and a threshold they do not reach. */
const RulesTy = recordTy({ devices: vec(Bytes32Ty, MAX_DEVICES), members: MembersTy, threshold: U64Ty, waitMs: U64Ty })
export const PersonDatumTy = recordTy({ pending: option(recordTy({ readyAtMs: U64Ty, rules: RulesTy })), rules: RulesTy })
/** What is done with the account object itself. In its name only `Use` is possible. */
export const PersonRedeemerTy = variantTy({ Add: UnitTy, Change: UnitTy, Finish: UnitTy, Propose: UnitTy, Stop: UnitTy, Use: UnitTy })

/** Input `i` goes on under the same guard with a datum that passes `test`, and holds what it held unless `spends`. */
const goesOn = (i: Term, test: (next: Term) => Term, spends = no) => self(i, m => tx.outputs.any(o => and(
  o.get('identity').cases({ Successor: j => j.eq(i) }, no), o.get('ownership').eq(m.get('ownership')), or(spends, o.get('resources').eq(m.get('resources'))),
  o.get('hasCapability').eq(m.get('hasCapability')), o.get('datumBytes').decode(PersonDatumTy).has(test))))
const agrees = (who: Term) => or(signedBy(who), approvedBy(who))
export const { program: person, ref: PERSON_REF } = predicate(PersonDatumTy, PersonRedeemerTy, (d, act) => {
  const now = d.get('rules'), wrong = reject(1331), device = now.get('devices').any(agrees)
  const chosen = now.get('threshold').le(weigh(now.get('members'), agrees))
  const kept = (n: Term) => n.get('rules').eq(now), settled = (n: Term) => n.get('pending').isNone(), someone = (r: Term) => r.get('devices').any(() => yes)
  return tx.target.cases({ ...inItsName(act.cases({ Use: () => rules([device, 1332]) }, wrong)), Input: i => act.cases({
    Use: () => rules([device, 1332], [goesOn(i, n => n.eq(d), yes), 1335]),
    Add: () => rules([device, 1332], [goesOn(i, n => and(n.get('pending').eq(d.get('pending')), n.get('rules').get('members').eq(now.get('members')),
      n.get('rules').get('threshold').eq(now.get('threshold')), n.get('rules').get('waitMs').eq(now.get('waitMs')), now.get('devices').every(x => n.get('rules').get('devices').contains(x)))), 1335]),
    Propose: () => rules([or(device, chosen), 1333], [goesOn(i, n => and(kept(n), n.get('pending').has(p => someone(p.get('rules'))))), 1335],
      [goesOn(i, n => n.get('pending').has(p => tx.now.add(now.get('waitMs')).has(t => t.le(p.get('readyAtMs'))))), 1334]),
    Stop: () => rules([or(device, chosen), 1333], [goesOn(i, n => and(kept(n), settled(n))), 1335]),
    Change: () => rules([device, 1332], [chosen, 1333], [goesOn(i, n => and(settled(n), someone(n.get('rules')))), 1335]),
    Finish: () => rules([d.get('pending').has(p => p.get('readyAtMs').le(tx.now)), 1334],
      [goesOn(i, n => and(settled(n), d.get('pending').has(p => p.get('rules').eq(n.get('rules'))))), 1335]),
  }) }, wrong)
})

const NOBODY: Group = { members: [], threshold: 1n }
const wireRules = (r: PersonRules) => { const g = r.recovery ?? NOBODY; return { devices: r.devices, members: wireMembers(g), threshold: g.threshold, waitMs: r.waitMs } }
const personDatum = (t: PersonTerms) => wire({ pending: t.pending ? [1, { readyAtMs: t.pending.readyAtMs, rules: wireRules(t.pending) }] : null, rules: wireRules(t) })
/** Devices sorted, each once; a group that can reach its threshold; a wait. */
function checkRules(r: PersonRules): PersonRules {
  const devices = [...r.devices].sort(compareBytes)
  if (!devices.length || devices.length > MAX_DEVICES || devices.some((d, i) => i > 0 && equalBytes(devices[i - 1]!, d)) || r.waitMs <= 0n) throw new TypeError('person: rules')
  return { devices, recovery: r.recovery && checkGroup(r.recovery), waitMs: r.waitMs }
}
type Holds = Pick<NewOutput, 'resources' | 'capability'>
const output = (t: PersonTerms, holds: Holds): NewOutput => ({ ...holds, ownership: guardedBy(PERSON_REF), datum: personDatum(t) })
/** An output that is a person's account. Money is better paid to its `accountOf`. */
export const personOf = (r: Omit<PersonRules, 'recovery'> & { recovery?: Group | null }, holds: Holds = {}): NewOutput =>
  output({ ...checkRules({ ...r, recovery: r.recovery ?? null }), pending: null }, holds)

/** As it is, also where `personOf` would not have made it so: whoever has a device must see what a thief proposed, to stop it. */
export const readPerson = (object: Guarding): PersonTerms | null => readTerms(object, PERSON_REF, d => {
  const id = (v: CborVal | undefined) => fixedBytes(expectTag(v, 'bytes').value), int = (v: CborVal | undefined) => expectTag(v, 'uint').value, items = (v: CborVal | undefined) => expectTag(v, 'array').items
  const rulesOf = (v: CborVal | undefined): PersonRules => {
    const r = asRecord(v!), group = { threshold: int(r.threshold), members: items(r.members).map(m => ({ who: id(asRecord(m).who), weight: int(asRecord(m).weight) })) }
    return { devices: items(r.devices).map(id), waitMs: int(r.waitMs), recovery: !group.members.length && group.threshold === NOBODY.threshold ? null : group }
  }
  const p = d.pending?.tag === 'null' ? null : asRecord(items(d.pending)[1]!)
  return { ...rulesOf(d.rules), pending: p && { ...rulesOf(p.rules), readyAtMs: int(p.readyAtMs) } }
}, personDatum)
const termsOf = (object: VersionedObject): PersonTerms => {
  const t = readPerson(object)
  if (!t) throw new TypeError('person: not an account of a person')
  return t
}

/** What `device` does in the person's name, or whoever carries it out once a device approved it (`approve`). */
export const asPerson = (object: ObjectRef, device: Uint8Array): OnBehalf => ({ object, redeemer: action('Use'), signers: [device] })
/** Consume the account object and put it back, to use a capability it holds or take out `resources` it holds; a device signs. */
export const usePerson = (object: VersionedObject, resources = object.resources): { input: Guarded; output: NewOutput } =>
  ({ input: { object, redeemer: action('Use') }, output: { ...output(termsOf(object), { resources, capability: object.capability }), successorOf: object } })
const go = (object: VersionedObject, t: PersonTerms, how: 'Add' | 'Change' | 'Finish' | 'Propose' | 'Stop', signers: readonly Uint8Array[]): IntentPlan => ({ signers,
  inputs: [{ object, redeemer: action(how) }], outputs: [{ ...output(t, { resources: object.resources, capability: object.capability }), successorOf: object }] })
/** Add devices, at once. A change under way goes on and does not include them. The people for recovery stay as they are written: the predicate compares them. */
export const addDevices = (object: VersionedObject, devices: readonly Uint8Array[], device: Uint8Array): IntentPlan => {
  const t = termsOf(object)
  return go(object, { ...checkRules({ ...t, recovery: null, devices: [...t.devices, ...devices] }), recovery: t.recovery, pending: t.pending }, 'Add', [device])
}
const changed = (t: PersonTerms, change: Partial<PersonRules>) => checkRules({ devices: change.devices ?? t.devices, waitMs: change.waitMs ?? t.waitMs,
  recovery: change.recovery === undefined ? t.recovery : change.recovery })
/**
 * Propose a change, in place of any other under way. `readyAtMs` must be `waitMs` or more after the
 * transition is made; leave some room for everyone to sign. `signers` is a device, or enough of the
 * people chosen for recovery, or anyone once those approved this very plan (`approve`).
 */
export const proposeChange = (object: VersionedObject, change: Partial<PersonRules>, readyAtMs: bigint, signers: readonly Uint8Array[]): IntentPlan => {
  const t = termsOf(object)
  return go(object, { ...t, pending: { ...changed(t, change), readyAtMs } }, 'Propose', signers)
}
/** Stop the change under way; by a device, or enough of the people chosen for recovery. */
export const stopChange = (object: VersionedObject, signers: readonly Uint8Array[]): IntentPlan => go(object, { ...termsOf(object), pending: null }, 'Stop', signers)
/** Change anything at once; by a device and enough of the people chosen for recovery. */
export const changeNow = (object: VersionedObject, change: Partial<PersonRules>, signers: readonly Uint8Array[]): IntentPlan =>
  go(object, { ...changed(termsOf(object), change), pending: null }, 'Change', signers)
/** Put a change nobody stopped in place. Anyone may, once its time has come. */
export const finishChange = (object: VersionedObject, by: Uint8Array): IntentPlan => {
  const { pending } = termsOf(object)
  if (!pending) throw new TypeError('person: no change under way')
  return go(object, { devices: pending.devices, recovery: pending.recovery, waitMs: pending.waitMs, pending: null }, 'Finish', [by])
}
