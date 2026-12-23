# One way for each thing

Status: design of 2026-12-23. Nothing here is built. Where it differs from another page, this one holds, and the other is changed when the Rust rules are.

The ledger and Chronolog have grown several mechanisms for the same job. This page names one for each job, says what goes, and where each of its abilities went. **Nothing anybody can do today may be lost.**

**The rule from now on:** a new kind of thing comes in only if it replaces at least one that is there. A setting of something that exists comes first. Whatever stays beside something similar has its reason here.

## 1. In short

| Job | Today, or planned so far | The one way |
|---|---|---|
| Something is signed | transaction, statement, approval, handover, validator's statement, committee's certificate | **an entry**, in the log or carried in another one |
| Nothing happens twice | object versions, `consumed`, key numbers, `receipts` or `plan/<id>`, `requests`, charge rows, renewal numbers, imports | **three guards**: a thing, a signature, an intention, and one bit for each message taken (section 2) |
| Not more than so much | a card's limits, limits of a permission, free transactions, allowance by carrier | **one limit** with one counter (section 3) |
| May somebody do it | capability objects, `grants`, roles, offices, a device's rights | **one permission** (section 3) |
| It takes effect later, unless stopped | notice for the rules, a person's slow change | **one waiting act** (section 3) |
| Several agree | voters' proposals, a treasury's approvals, helpers, a step of the log, renewal of presence | **an entry that carries the others' signatures** |
| From one ledger to another | effects and outbox, imports, certificates, handovers, `Unused` | **a message**, shown by a path (Chronolog's `ANSWERS_PLAN.md`) |
| Something outside the ledger is set off, such as a payout | an intention, and a `release` in the same entry with a destination | **an open job: a row** (below) |
| "Domain D had root R at time T" | finality certificate, settlement certificate, checkpoint claim, point | **a vote that names the root** |
| Who decides what is final | notary, committee, members present | **one program** with settings (section 4) |

**An open job is a row,** written by the entry that sets it off and laid with whoever carries it out: `{ id, from: the contract, what }`. There is no release beside it. It goes when they enter "done", for as many as they like in one entry.

- *Only the contract makes one, and names who carries it out.* So whoever enters a transaction can't choose where it goes. Before, they did, and the other signers hadn't signed it.
- *Only if there is something to do outside.* Today every consumed object with a contract writes an intention, also when a payment stays within the ledger. Those would be rows that nobody ever takes away. Whoever wants to know what happened reads the history.
- *It is there until it's done,* without a time limit. A checkpoint carries it and a path shows it, so a service that was off for a week finds it, and `history` need not keep contents for this. If a service stays away for good, its open jobs stand there for all to see, and hold up nobody.
- *It counts once its entry is accepted and final.* Where topics are settled one by one, that means final in **every** topic the entry writes, and the topic in which the row lies doesn't show this by itself. So a reader looks at the entry's other topics too, or at a closing up to its date. Without that, the model at once finds a service that acts on an entry which is out in the other topic (`TopicPlaces.tla`, not on this branch yet). *The same goes for every row that somebody adds to another one's topic,* a payment too.
- *It is an add:* its id follows from the entry, so no two of them conflict, and none comes back once it's gone.
- *Whoever causes it pays for the row,* and its size has a limit.
- *Twice outside:* a service that stops between paying and saying "done" finds the job again. So it hands the row's id on to whatever it calls, or looks there first. No ledger can take that off its hands.
- *Where money hangs on it,* that is a row with conditions ([17-LAWS.md](17-LAWS.md) §2): if the service does nothing until a day, the owner has it back. "Done" is only the service's word.

## 2. Nothing happens twice

Three things can come twice, and each has one guard.

| What must not come twice | Guard | Where |
|---|---|---|
| A thing is used | The object is gone, or has another version. Its id comes from a transaction's hash and never comes back | with its holder |
| A signature is used | **The device's running number**, 4 bytes, over all its cards. An entry counts only if its number is above the last one that counted for this device | the device's row |
| An intention is carried out | **`once: { at, id }`** in every transaction: an id, and the account where its mark lies. The id says how long it can be tried | the topic of `at` |

What the second one replaces:

- **The key number goes.** The card holds the running number it starts at, and the daily key's number is the difference. So a number names one place in one key's life, and a payment carries one number in place of two.
- **Charge rows go**, and with them the division by days and a tree that holds parts of which only the digest is known. A refused transaction that is charged moves the number too, so it cannot come again and be charged again.
- **The renewal number of a card is not needed.** A renewal needs a start above the last number that counted.
- The payer does not lose anything: a skipped entry is dead for good, just as with key numbers.

Three rules go with it:

- *Acts on a person stand outside the numbers* and name the step they go on from ([13-people.md](13-people.md) §4.7). Otherwise, after another orderer has given up batches, a later entry that gets in first would kill the locking out of a stolen phone.
- *Only the device whose entry it is moves its number.* Whoever else signs, signs all that has an effect, `once` included. So if two of the signers each enter it, the mark lets it happen once.
- *An entry dated ahead is turned away at once* and not held. Otherwise a device whose clock runs a year ahead would lock its owner out for a year.

*Turned down: the last date in place of a number.* It would save the 4 bytes, but has exactly that hole.

What the third one replaces:

- **`plan/<id>`, `requests` and `receipts` go.** `at` stands in the body, so it is the same whoever signs or enters. The mark goes when no try can be valid any more, so the state does not grow with every payment.
- *What a transaction did* is answered from the log's list of outcomes, one item for each entry, refused ones too. It stands under the same root as the state, which a vote names, so that a payment can be shown to another log.

**A message to another log is a row too,** `out/<receiver>/<id>`, like an open job. Whoever takes it leaves a mark with that id, as `once` does, and a path to that mark under a final root lets the sender take the row away. There are no running numbers: they would make all entries for one receiver wait for each other.

**A message with value has no end.** It can always be taken, nobody loses money by being late, and its mark stays for good: a row of 32 bytes. One without value may have an end, and `once` covers it.

- *Turned down: an end after which the money comes back, by a proof that there is no mark.* The receiver drops marks after the end. So a message that was taken would look like one that wasn't, and the money would be there twice.
- *What is lost by that:* the sender can't take back what nobody takes. Whoever it was meant for can send it back. If the other log stops for good, the way out of a vault has to help (Spec 06 §1.4).
- *Hidden messages with value* need no rule of their own. The receiving log doesn't see which row was taken. The sending log's members can work out the mark of each of their rows, so one of them shows row and mark, and the row goes. That tells them nothing they couldn't work out before. **So such a message is hidden from the receiving log, and not from the sending one.** None are offered yet (Spec 13 §10).

**`consumed` goes together with the old imports.** Until then a vault rests on it: home has to tell a used deposit from an invented one. With messages, home holds the hash of each deposit or it does not. **So messages come in the same release as the new layout.**

## 3. Permission, limit, waiting

**A permission** says who may do what for whom: spend, mint, burn, act. It has a time, a limit and perhaps a list of payees, and can be passed on. Roles and offices are treasuries with members (Spec 13 §11).

**A limit** says: at most this much of that, in all, at once, and in each period. It has one counter, `{ since, used }`, which lies with whoever gives. It is used for

- a device's daily limit and a permission's limits;
- the number of free transactions of an account: what is counted is then the work of a transaction and not an asset.

**Work costs a price beyond what is free.** There is no third way for strangers. Whoever carries a stranger's transaction can be its payer, and then it comes out of their free ones. A host limits what comes over its links, and that is no rule of the ledger.

**A waiting act** has `{ digest, from, who may stop it }`. A change of the rules and a person's slow change differ only in who may make and who may stop them. A step that names another orderer is the same thing: two of the owner's keys at once, or one and the wait (Spec 09 §4).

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
| `account/<id>` | balances, the person (helpers, what waits), devices, permissions given with their counters, objects held, what has been carried out |
| `asset/<id>`, `freezes/<id>`, `supply/<id>` | definition; who is frozen; what circulates |
| `program/<hash>`, `object/<id>` | code; what never changes |

That is twelve kinds of rows with `units`. Specs 03 and 13 have eighteen tables together. The four for messages and points are Chronolog's and serve every program.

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

## 7. What the review settled, and what is open

Settled by reasoning with those who build the rules and the proofs, none of it built:

- *A card shares only the form and the check of a limit with a permission.* As a permission it would make each payment at least 167 bytes longer.
- *Unique things keep a row* in `supply/<id>`. As single objects a transaction could move 32 in place of 512.
- *The ledger's id of a transaction is the entry's id.* A plain payment then takes about 10 steps of hashing in place of 4 (calculated).

- *A balance is a plain value of 16 bytes*, the lowest first. It needs no fixed record of its own, also not for hidden proofs of "at least so much" (Spec 13 §2.3).

Open: whether the root a vault's post names can be that of a vote.
