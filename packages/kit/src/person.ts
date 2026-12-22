import { asRecord, compareBytes, equalBytes, expectTag, fixedBytes, type CborVal, type ObjectRef, type VersionedObject } from '@chronolog-ledger/core'
import { Bytes32Ty, option, recordTy, U64Ty, UnitTy, variantTy, vec } from '@chronolog-ledger/crl-ref'
import type { OnBehalf } from './accounts.js'
import { action, guardedBy, readTerms, wire, type Guarding } from './codec.js'
import { and, inItsName, no, or, predicate, reject, rules, self, signedBy, tx, yes, type Term } from './dsl.js'
import type { IntentPlan, NewOutput } from './intent.js'
import { approvedBy, checkGroup, MembersTy, readGroup, weigh, wireMembers, type Group } from './treasury.js'

/**
 * One account for a person with several devices. Every device has a key of its own, and any one of
 * them acts for the person: pays, grants and revokes allowances, adds a device or removes one. The
 * account's address (`accountOf`) stays the same whatever the devices are, so others pay the person,
 * not a device. Pay from it as from any account: `pay({ from: asPerson(object, device), … })`.
 *
 * Someone who loses every device gets back in by `recovery`: people they chose, enough of them
 * together, name new devices, and `waitMs` later anyone can put those in place. Until then any device
 * stops it (`changePerson`), so choose a wait longer than the person is ever offline, and much longer
 * than the ledger takes to become final. Recovery does not help against a stolen device that still
 * is on the list: it can do all the others can, until one of them removes it.
 *
 * Contracts that ask for a signature name a key. Where one also takes a power to act (`actsFor`), the
 * person's account can grant it to a device: `empower({ from: asPerson(object, device), … })`.
 */
export interface Recovery extends Group { waitMs: bigint }
export interface PersonTerms {
  devices: readonly Uint8Array[]
  recovery: Recovery | null
  /** A recovery under way: these devices take over at `readyAtMs`, unless a device objects. */
  pending: { devices: readonly Uint8Array[]; readyAtMs: bigint } | null
}
export const MAX_DEVICES = 16
export const PERSON_ERRORS: Readonly<Record<number, string>> = {
  1331: 'person:wrong_action', 1332: 'person:not_a_device', 1333: 'person:recovery_not_agreed', 1334: 'person:too_soon', 1335: 'person:wrong_successor' }

const DevicesTy = vec(Bytes32Ty, MAX_DEVICES)
export const PersonDatumTy = recordTy({ devices: DevicesTy, pending: option(recordTy({ devices: DevicesTy, readyAtMs: U64Ty })),
  recovery: option(recordTy({ members: MembersTy, threshold: U64Ty, waitMs: U64Ty })) })
export const PersonRedeemerTy = variantTy({ Finish: UnitTy, Recover: UnitTy, Use: UnitTy })

/** Input `i` goes on with all it holds, under the same rules, with terms that pass `test`. */
const goesOn = (i: Term, test: (next: Term) => Term) => self(i, m => tx.outputs.any(o => and(
  o.get('identity').cases({ Successor: j => j.eq(i) }, no), o.get('ownership').eq(m.get('ownership')), o.get('resources').eq(m.get('resources')),
  o.get('hasCapability').eq(m.get('hasCapability')), o.get('datumBytes').decode(PersonDatumTy).has(test))))
const same = (a: Term, b: Term, ...fields: string[]) => and(yes, ...fields.map(k => a.get(k).eq(b.get(k))))
const recover = (d: Term, i: Term) => rules(
  [d.get('recovery').has(r => r.get('threshold').le(weigh(r.get('members'), who => or(signedBy(who), approvedBy(who))))), 1333],
  [goesOn(i, n => and(same(n, d, 'devices', 'recovery'), n.get('pending').has(p => p.get('devices').any(() => yes)))), 1335],
  [goesOn(i, n => n.get('pending').has(p => d.get('recovery').has(r => tx.now.add(r.get('waitMs')).has(t => t.le(p.get('readyAtMs')))))), 1334])
const finish = (d: Term, i: Term) => rules(
  [d.get('pending').has(p => p.get('readyAtMs').le(tx.now)), 1334],
  [goesOn(i, n => and(same(n, d, 'recovery'), n.get('pending').isNone(), d.get('pending').has(p => same(n, p, 'devices')))), 1335])
export const { program: person, ref: PERSON_REF } = predicate(PersonDatumTy, PersonRedeemerTy, (d, act) => {
  const wrong = reject(1331), use = rules([d.get('devices').any(who => or(signedBy(who), approvedBy(who))), 1332])
  const used = act.cases({ Use: () => use }, wrong)
  return tx.target.cases({ ...inItsName(used), Input: i => act.cases({ Use: () => use, Recover: () => recover(d, i), Finish: () => finish(d, i) }) }, wrong)
})

const personDatum = (t: PersonTerms) => wire({ devices: t.devices, pending: t.pending ? [1, { devices: t.pending.devices, readyAtMs: t.pending.readyAtMs }] : null,
  recovery: t.recovery ? [1, { members: wireMembers(t.recovery), threshold: t.recovery.threshold, waitMs: t.recovery.waitMs }] : null })
/** Sorted, each once. */
function checkDevices(devices: readonly Uint8Array[]): readonly Uint8Array[] {
  const sorted = [...devices].sort(compareBytes)
  if (!sorted.length || sorted.length > MAX_DEVICES || sorted.some((d, i) => i > 0 && equalBytes(sorted[i - 1]!, d))) throw new TypeError('person: devices')
  return sorted
}
function checkRecovery(r: Recovery): Recovery {
  if (r.waitMs <= 0n) throw new TypeError('person: recovery')
  return { ...checkGroup(r), waitMs: r.waitMs }
}
/** An output that is a person's account. What it is to hold is better paid to its `accountOf`. */
export const personOf = (t: { devices: readonly Uint8Array[]; recovery?: Recovery | null }, holds: Pick<NewOutput, 'resources' | 'capability'> = {}): NewOutput =>
  output({ devices: checkDevices(t.devices), recovery: t.recovery ? checkRecovery(t.recovery) : null, pending: null }, holds)
const output = (t: PersonTerms, holds: Pick<NewOutput, 'resources' | 'capability'>): NewOutput => ({ ...holds, ownership: guardedBy(PERSON_REF), datum: personDatum(t) })

export const readPerson = (object: Guarding): PersonTerms | null => readTerms(object, PERSON_REF, d => {
  const maybe = <T>(v: CborVal | undefined, read: (fields: ReturnType<typeof asRecord>) => T): T | null => v?.tag === 'null' ? null : read(asRecord(expectTag(v, 'array').items[1]!))
  const devices = (v: CborVal | undefined) => expectTag(v, 'array').items.map(x => fixedBytes(expectTag(x, 'bytes').value)), int = (v: CborVal | undefined) => expectTag(v, 'uint').value
  return { devices: devices(d.devices), pending: maybe(d.pending, p => ({ devices: devices(p.devices), readyAtMs: int(p.readyAtMs) })),
    recovery: maybe(d.recovery, r => checkRecovery({ ...readGroup(r), waitMs: int(r.waitMs) })) }
}, personDatum)
const termsOf = (object: VersionedObject): PersonTerms => {
  const t = readPerson(object)
  if (!t) throw new TypeError('person: not an account of a person')
  return t
}

/** What `device` does in the person's name, or whoever carries it out once a device approved it (`approve`). */
export const asPerson = (object: ObjectRef, device: Uint8Array): OnBehalf => ({ object, redeemer: action('Use'), signers: [device] })
const next = (object: VersionedObject, t: PersonTerms, how: 'Use' | 'Recover' | 'Finish', signers: readonly Uint8Array[]): IntentPlan => ({ signers,
  inputs: [{ object, redeemer: action(how) }], outputs: [{ ...output(t, { resources: object.resources, capability: object.capability }), successorOf: object }] })
/** Change the devices or who can recover them; it stops a recovery under way. With no change it does only that. */
export const changePerson = (object: VersionedObject, change: { devices?: readonly Uint8Array[]; recovery?: Recovery | null }, device: Uint8Array): IntentPlan => {
  const t = termsOf(object), recovery = change.recovery === undefined ? t.recovery : change.recovery
  return next(object, { devices: checkDevices(change.devices ?? t.devices), recovery: recovery && checkRecovery(recovery), pending: null }, 'Use', [device])
}
/**
 * Begin a recovery: `devices` take over at `readyAtMs`, which must be `waitMs` or more after the
 * transition is made; leave some room for everyone to sign. `signers` are those who can recover, or
 * anyone once enough of them approved this very plan (`approve`).
 */
export const startRecovery = (object: VersionedObject, devices: readonly Uint8Array[], readyAtMs: bigint, signers: readonly Uint8Array[]): IntentPlan =>
  next(object, { ...termsOf(object), pending: { devices: checkDevices(devices), readyAtMs } }, 'Recover', signers)
/** Put the devices of a recovery nobody stopped in place. Anyone may, once its time has come. */
export const finishRecovery = (object: VersionedObject, by: Uint8Array): IntentPlan => {
  const t = termsOf(object)
  if (!t.pending) throw new TypeError('person: no recovery')
  return next(object, { devices: t.pending.devices, recovery: t.recovery, pending: null }, 'Finish', [by])
}
