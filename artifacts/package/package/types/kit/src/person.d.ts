import { type ObjectRef, type VersionedObject } from '../../core/src/index.js';
import type { OnBehalf } from './accounts.js';
import { type Guarding } from './codec.js';
import type { Guarded, IntentPlan, NewOutput } from './intent.js';
import { type Group } from './treasury.js';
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
    devices: readonly Uint8Array[];
    /** Who can help: the people the owner chose, and how many of them it takes. */
    recovery: Group | null;
    waitMs: bigint;
}
export interface PersonTerms extends PersonRules {
    /** A change under way: these rules can take over at `readyAtMs`, unless someone stops them. */
    pending: PersonRules & {
        readyAtMs: bigint;
    } | null;
}
export declare const MAX_DEVICES = 16;
export declare const PERSON_ERRORS: Readonly<Record<number, string>>;
export declare const PersonDatumTy: import("../../crl-ref/src/index.js").Ty;
/** What is done with the account object itself. In its name only `Use` is possible. */
export declare const PersonRedeemerTy: import("../../crl-ref/src/index.js").Ty;
export declare const person: import("../../crl-ref/src/index.js").Program, PERSON_REF: import("../../core/src/index.js").CasRef;
type Holds = Pick<NewOutput, 'resources' | 'capability'>;
/** An output that is a person's account. Money is better paid to its `accountOf`. */
export declare const personOf: (r: Omit<PersonRules, "recovery"> & {
    recovery?: Group | null;
}, holds?: Holds) => NewOutput;
/** As it is, also where `personOf` would not have made it so: whoever has a device must see what a thief proposed, to stop it. */
export declare const readPerson: (object: Guarding) => PersonTerms | null;
/** What `device` does in the person's name, or whoever carries it out once a device approved it (`approve`). */
export declare const asPerson: (object: ObjectRef, device: Uint8Array) => OnBehalf;
/** Consume the account object and put it back, to use a capability it holds or take out `resources` it holds; a device signs. */
export declare const usePerson: (object: VersionedObject, resources?: import("../../core/src/index.js").ResourceEntry[]) => {
    input: Guarded;
    output: NewOutput;
};
/** Add devices, at once. A change under way goes on and does not include them. */
export declare const addDevices: (object: VersionedObject, devices: readonly Uint8Array[], device: Uint8Array) => IntentPlan;
/**
 * Propose a change, in place of any other under way. `readyAtMs` must be `waitMs` or more after the
 * transition is made; leave some room for everyone to sign. `signers` is a device, or enough of the
 * people chosen for recovery, or anyone once those approved this very plan (`approve`).
 */
export declare const proposeChange: (object: VersionedObject, change: Partial<PersonRules>, readyAtMs: bigint, signers: readonly Uint8Array[]) => IntentPlan;
/** Stop the change under way; by a device, or enough of the people chosen for recovery. */
export declare const stopChange: (object: VersionedObject, signers: readonly Uint8Array[]) => IntentPlan;
/** Change anything at once; by a device and enough of the people chosen for recovery. */
export declare const changeNow: (object: VersionedObject, change: Partial<PersonRules>, signers: readonly Uint8Array[]) => IntentPlan;
/** Put a change nobody stopped in place. Anyone may, once its time has come. */
export declare const finishChange: (object: VersionedObject, by: Uint8Array) => IntentPlan;
export {};
