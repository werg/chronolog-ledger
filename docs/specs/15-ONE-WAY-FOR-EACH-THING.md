# One way for each thing

Status: design of 2026-12-23. Nothing here is built. Where it differs from another page, this one holds, and the other is changed when the Rust rules are.

The ledger and Chronolog have grown several mechanisms for the same job. This page names one for each job, says what goes, and where each of its abilities went. **Nothing anybody can do today may be lost.**

**The rule from now on:** a new kind of thing comes in only if it replaces at least one that is there. A setting of something that exists comes first. Whatever stays beside something similar has its reason here.

## 1. In short

| Job | Today, or planned so far | The one way |
|---|---|---|
| Something is signed | transaction, statement, approval, handover, validator's statement, committee's certificate | **an entry**, in the log or carried in another one |
| Nothing happens twice | object versions, `consumed`, key numbers, `receipts` or `plan/<id>`, `requests`, charge rows, renewal numbers | **three guards**: a thing, a signature, an intention (section 2) |
| Not more than so much | a card's limits, limits of a permission, free transactions, allowance by carrier | **one limit** with one counter (section 3) |
| May somebody do it | capability objects, `grants`, roles, offices, a device's rights | **one permission** (section 3) |
| It takes effect later, unless stopped | notice for the rules, a person's slow change | **one waiting act** (section 3) |
| Several agree | voters' proposals, a treasury's approvals, helpers, recovery, renewal of presence | **an entry that carries the others' signatures** |
| From one ledger to another | effects and outbox, imports, certificates, handovers, `Unused` | **a message**, shown by a path (Chronolog's `ANSWERS_PLAN.md`) |
| "Domain D had root R at time T" | finality certificate, settlement certificate, checkpoint claim, point | **a vote that names the root** |
| Who decides what is final | notary, committee, members present | **one program** with settings (section 4) |

## 2. Nothing happens twice

Three things can come twice, and each has one guard.

| What must not come twice | Guard | Where |
|---|---|---|
| A thing is used | The object is gone, or has another version. Its id comes from a transaction's hash and never comes back | with its holder |
| A signature is used | **The device's last date.** Each entry of a device is dated after the one before it (Spec 14 §4.1). An entry counts only if its date is after the last one that counted for this device | the device's row, 6 bytes |
| An intention is carried out | **`commandId`**, marked with whoever gives | the giver's topic |

What the second one replaces:

- **The key number is no guard any more.** It belongs to the signature, which cannot be checked without it. The device's own store sees to it that no number is used too often, as before.
- **Charge rows go**, and with them the division by days and a tree that holds parts of which only the digest is known. A refused transaction that is charged moves the last date too, so it cannot come again and be charged again.
- **The renewal number of a card is not needed.** An old `renew` has an old date.
- The payer does not lose anything: a skipped entry is dead for good, just as with key numbers.

What the third one replaces:

- **`plan/<id>` and `receipts` go.** The same plan signed by A and by B can only happen twice if both rely on something signed that can be used again, such as a treasury's approval. **So an approval names a `commandId`, and a transaction that carries one has to have it.** The mark lies with whoever gives: the first by id of those whose money or power is used. That follows from the plan and not from who signs it. So general transactions leave no topic of their own behind.
- *What a transaction did* is answered from the log's history (`outcome`), and not from a second copy in the state.

**`consumed` goes.** The mark only told "used already" from "never existed". The history tells it, and the state no longer grows with every object used.

## 3. Permission, limit, waiting

**A permission** says who may do what for whom: spend, mint, burn, act. It has a time, a limit and perhaps a list of payees, and can be passed on. A device's card is one too: *this key may act for this person, up to this much*. So both have the same form, the same check and the same way to be taken back. What a device has beyond that is only that its key signs.

**A limit** says: at most this much of that, in all, at once, and in each period. It has one counter, `{ since, used }`, which lies with whoever gives. It is used for

- a device's daily limit and a permission's limits;
- the number of free transactions of an account: what is counted is then the work of a transaction and not an asset.

**Work costs a price beyond what is free.** There is no third way for strangers. Whoever carries a stranger's transaction can be its payer, and then it comes out of their free ones. A host limits what comes over its links, and that is no rule of the ledger.

**A waiting act** has `{ digest, from, who may stop it }`. A change of the rules and a person's slow change differ only in who may make and who may stop them. A recovery has no waiting act and no end act: it is one start, signed by a quorum (Spec 09 §4).

**What stays beside it, and why**

- *A freeze* is no limit. The asset decides on it and not the owner, and it stops everything.
- *A hold* is no rule. It is what a device shows before something is final.
- *Live signals* (a cursor, a voice level) are no entries, since nobody signs them: 109 bytes instead of 5.4 KB, up to 60 times a second. **What has no signature is not an entry.**
- *A finding* (Spec 07) is no signature. It is something every device works out itself.

## 4. Order and finality

**Two presets instead of seven.**

| Preset | Settings | Replaces |
|---|---|---|
| `members`, the default | who validates: fixed machines, or those present of a group; how many may lie; how long a window is | `personal` (one fixed machine), a committee by anchors, members present |
| `agreed` | one machine, several that may fail, or several that may lie; sealed entries or not | `ordered`, `replicated`, `consensus`, `market` |

The ledger's rules depend on neither. Batches of an agreed order keep their certificate, because a vote there has its place by height and round.

**Votes** are described in [10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §2. *Enrolled* is no notion of its own: it is being in a group of the log's authority. *Present* is a right in it that runs out.

## 5. What lies in the state

| Topic | Rows |
|---|---|
| `account/<id>` | balances with a freeze, the person (helpers, what waits), devices, permissions given with their counters, objects held, `commandId`s carried out |
| `asset/<id>`, `supply/<id>` | definition; what circulates |
| `program/<hash>`, `object/<id>` | code; what never changes |

That is ten kinds of rows. Specs 03 and 13 have eighteen tables together. The four for messages and points are Chronolog's and serve every program.

Gone are `consumed`, `receipts`, `requests` as a table of its own, `imports`, `intentions`, `numbers`, `charges0`, `charges1`, and the lists of assets, accounts and devices by number.

**An object has an owner or a program that guards it.** `ownedByPredicate` and `sharedByPredicate` become one guard. The second only added the domain, which the object's topic says already.

## 6. What goes from the code

| Goes | Where | When |
|---|---|---|
| `SettlementQC`, `committee.ts`, `attest.ts`, `imports.ts` in two packages, the kit's `handover.ts` | ledger | with messages |
| `record.ts`, a file format of its own for a ledger's history | ledger | when Chronolog writes a log's entries, votes among them, to one file |
| The tree for `charges`, `consumed`, `receipts`, `intentions`, `imports` | ledger | with the Rust rules |
| `voters.ts` with its own way of proposing | ledger | when several signatures on an entry are one thing in Chronolog |
| `AnchorStatement`, checkpoint claims, certificates by anchors | Chronolog | votes as entries |

## 7. Still to be checked

Those who build the rules and the proofs have to agree to the first four before the format is settled.

1. **The last date in place of the key number:** does it hold in every order, after a recovery, and for a transaction that several devices sign?
2. **Approvals with a `commandId` in place of `plan/<id>`:** is there anything else signed that can be used again? "A plan happens once" becomes "an approval is used once".
3. **`consumed`:** does a proof or a vault rest on the mark?
4. **A device as a permission:** does it make the plain payment longer or slower? If so, only the form is shared and not the row.
5. **Unique things.** Today a unit of a non-fungible asset has an id, lies in an object, and has a row of its own for good. A unique thing could simply be an object under a definition. Open.
