# Places: what a transaction touches

Status: the format, settled 23 December 2026. Nothing here is built. It belongs in the first release, because it decides how the state is laid out and what a person signs.

It changes Spec 05 (the tables), Spec 13 (accounts, assets, devices, the plain payment) and what Chronolog's fold goes by. Section 8 lists it.

## 1. Why

Today two payments between four people who have nothing to do with each other count as a conflict. The ledger is one topic, and Chronolog's fold goes by topics. So they run one after the other, a payment that comes late makes every later one run again, and nothing is final before the whole ledger is closed up to it.

**A ledger stays one program with one state and one root, called once for each transaction.** So "no money is made or lost" stays a statement about one function, and a contract still sees the whole transaction. What changes is what counts as a conflict: no longer the ledger, but the **place**.

## 2. Places

A **place** is one row of the state: a table and a key. A transaction does one of three things to a place:

| | What it means | Conflicts with |
|---|---|---|
| **read** | the outcome may depend on what is there | write, add |
| **write** | what is there afterwards is new | read, write, add |
| **add** | a number there grows, and nothing depends on how large it was | read, write. **Not with another add** |

**The list is known before the transaction runs, from the signed bytes alone.** No state is needed for it, so every device has the same list, also one that is behind.

- Most of it stands in the body anyway: accounts, objects, definitions, permissions.
- What only follows from the *content* of an object that is named, **the transaction names itself**: the program that guards it, the assets in it, the ancestors of a permission, the account of its holder. A reference gives an object's id and version and not its content, so without that the list would depend on what a device already has. `proofs.places` holds them, sorted, next to `proofs.accounts` (Spec 13 §6.3). The payer signs them, so no carrier can change them, and the author's device fills them in.
- **Reading outside the list refuses the transaction** (`place:not_named`), with nothing changed, on every device alike. It is not a fault of the device: then one odd entry would stop everybody for good. A test build stops loudly there.
- *A place whose content a device does not have is asked for.* That is never a refusal. Otherwise what a device happens to hold would decide the outcome.
- *No rule reads a whole table*, counts its rows, or asks for the next free number.
- A program that cannot say what it touches says **all**. Then everything after it waits, and runs again. No transaction of the ledger does. `assumes` on the whole topic counts as all, and a ledger does not offer it.

**A refused transaction has its list too.** Money that comes late can make a refused payment possible, so it has to run again like any other.

## 3. The tables

**Everything stands under a hash, and nothing is numbered.** A number is the length of a list when something is added. In the order of the authors' times an addition that comes late moves all numbers after it. A payment that was signed with a number then means something else. If an asset is signed as a number, somebody can define a worthless one of their own so that it takes this number. A recovery that gives up batches moves numbers as well.

| Table | Key | What is there | How it changes |
|---|---|---|---|
| `balances` | owner ‖ asset, 64 bytes | the amount. No row means 0, and a row is never 0 | **add** by whoever pays in, read and write by whoever spends |
| `freezes` | owner ‖ asset | since when, and by whom. Only while an account is frozen | when it is frozen or released |
| `assets` | the asset's id | its definition | once, when it is defined |
| `devices` | the hash of the device's card | the rights, or the mark that it was removed | when it is added, changed or removed |
| `uses` | the same | used key numbers, and what was spent today | read and write with every payment from this device |
| `charges` | day ‖ entry | the fee | once |

The other tables have hashes for keys already. `numbers` and `accounts` go.

**Accounts and balances**

- **An account has no opening.** Whoever has something has a row. So a payment asks nothing about its payee, and two payments to one shop have nothing to do with each other.
- The key is owner and asset as they are. The tree hashes keys to their place itself, and this way all accounts of a person can be listed. That is for interfaces: no rule lists anything.
- A freeze is looked up for the payer only. A frozen account can still be paid (Spec 13 §12).
- **An add never fails.** What circulates of an asset stays below 2^128, so no balance grows too large. That is to be proved for every way in which money comes in, the genesis included. In the module, a balance that is too large is a fault and not a refusal.
- **A fee is an add** to the account it goes to, by each payment. It is not summed up and booked later: in between it would be in no account.
- **The price for opening an account goes** (Spec 13 §8.2), since it would ask about the payee. What limits made-up accounts stands below.
- **A contract sees the balance** only of accounts that money leaves, and of those that belong to a guarded object the transaction reads or uses up. The vaults need the second for their limits. If it saw every balance touched, as today, each deposit would be a read.

**Devices**

- Every signature names the hash of the card. Otherwise a carrier could choose between two cards with the same key, and one payment could be carried out twice.
- A removed card leaves its mark for good. If it could be added again, its key numbers would begin at 0, old payments would count again, and its key would be used more often than is safe.
- Renewing a device gives a new card, and so always takes a new daily key.

**Charges**

- `day` is `floor(validUntilMs / 86,400,000)`. It is a fixed length, so that no change of the config changes what a key means.
- The time is checked before the charge is looked up. So nothing reads or writes a day that is over, and nothing has to be dropped. **A device may throw away what is in such a day and keep only its digest.** The root stays the same, so it need not agree with anybody when. About 100 bytes a day remain. The tree has to be able to hold a part of which only the digest is known, in checkpoints too.
- It throws away only what was already over in the oldest state that a recovery could still go back to. That holds for everything that is thrown away because of its age.

**Who may fill the state.** Accounts, receipts, objects and definitions stay for good, and anybody can make up ids. So a ledger that takes payments from strangers needs one of two things, whatever its layout:

- *A price.* Whoever creates a row pays for it, by the count of Spec 03 §2.2, which follows from the bytes alone.
- *An allowance by time*, in units of that count and not in number of payments. It cannot go by the paying account, since those cost nothing. It goes by who brought the entry into the log: a member or a host the log knows. A stranger's payment counts against whoever carries it. Members have their own share, and strangers cannot use it up.

A smallest amount for each asset would not help: anybody can define an asset of their own, and a share or an exit below it would be stuck.

**What a plain payment touches**

| | Places |
|---|---|
| read | the payer's freeze, the payer's device, the asset |
| read and write | the payer's balance, the device's `uses`, the request if there is a `commandId` |
| add | the payee's balance, and the balance fees go to |

**What stays one after the other in any layout:** payments from the same account or the same device, a payment that spends what another pays in, mints of one asset, and uses of one object.

## 4. The plain payment

```text
transaction = 01 ‖ payment (160) ‖ card (192) ‖ signature (3,280)          3,633 bytes
```

| Bytes of the payment | What they hold |
|---|---|
| 0–31 | the payee's id |
| 32–63 | the asset's id |
| 64–79 | the amount, above 0 |
| 80–83 | the daily key number |
| 84–87 | the last minute in which it may be carried out |
| 88–95 | a random salt |
| 96–127 | a memo or a claim |
| 128–159 | `commandId`, or 32 zeros |

The payer is in the card, and the account for fees follows from the ledger's rules, which are in the key the payment is hashed with. The card names its two limits with whole asset ids, so it grows from 128 to 192 bytes. All in all 96 bytes more than with numbers.

## 5. Running side by side, and again

**The result is always that of running everything one by one in the ledger's order.** What the places decide is only what has to wait, and what has to run again:

- Transactions whose lists do not conflict can run at once.
- An add asks nothing about the old balance, but the new root still needs it. So what is kept of a transaction that need not run again is "+10", and not the new balance.
- An add takes effect at its own place in the order. If the payee spends from the same account later in the same batch or window, that payment comes after it and sees the money.
- If one comes late, those after it run again that conflict with it, and those that conflict with a place which then came out differently. All others stay as they are.

- **Another program or config** makes everything after it run again.
- For each entry a run gives what it added, also for a refused one that pays a fee.
- **The root after a single step** is made only once the entry is final, when nothing can come before it any more. A late entry changes every later root even where no outcome changes. Nobody signs a step that is not final (Spec 07).

How much that saves depends on the ledger. Estimated from 0.16 ms for each payment, measured without the signature check on a prototype of the Rust rules: with a window of 5 s one late payment costs up to 8 ms today at 10 payments a second, 80 ms at 100 and 0.8 s at 1,000. So speed counts only in large ledgers. Sections 6 and 7 matter in all of them.

## 6. Final by account

A window is closed for the entries of one owner as soon as the validators have decided about all of that owner's entries up to then ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md)). **A payment is final before the rest of the ledger is closed if**

1. the window is closed for the payer up to its time, so no other payment of theirs with an earlier date can come any more, and
2. the balance that is already final covers this payment **and all earlier ones from that account in this window, the refused ones too**.

**Before the first holds, nothing is final,** however much the account holds. A payer can send a payment, show it, and then send another with an earlier date that takes the money. So a payee waits out the payer's window in any case, and is only spared waiting for everybody else's.

The second is needed for this reason. An account holds 1. Ada sends 2, which is refused, then 1, which goes through. Now a deposit of 1 comes in, dated before both. The 2 go through, and the 1 is refused. With the rule, the payment of 1 has to wait, since 2 and 1 are more than the account holds. A small program went through 945,000 such cases with three payments and up to two late deposits. "The account covers this payment" was wrong in 30,521 of them, the rule above in none.

A refusal for lack of money is final only when everything up to it is closed, because a deposit can come from anywhere.

## 7. Shards

In a large group a drawn part of the validators decides about an entry (Spec 10). **An entry goes to the shard of whoever spends**, by the hash of the owner's id. So two payments of the same money always meet in the same shard, and the earlier one wins. What freezes an account or removes a device goes there as well.

- An entry that spends from several owners counts only if each of their shards lets it in.
- **A shard only decides what is in.** Every device still works out the whole ledger, so no shard can make money, however many of its members lie.
- An add needs no consent from the payee's shard.

## 8. Places in Chronolog, and what changes elsewhere

**In Chronolog**

- A program can say, for a command, which places of its topic it touches (`touches`: reads, writes, adds, or all). It is asked with the bytes of the command and nothing else. The fold then goes by topic *and* place. A program that says nothing keeps the whole topic as its one place. Any program with a large state can use this, not only the ledger.
- A place can be addressed like a topic: `ledger/account/<id>`, `ledger/object/<id>`. Views and subscriptions take such a name. A device that shows one account need not follow the others.
- **Places come into being by being used.** Nobody with a special right has to make them, no more than a process under `proc-tree/`.

**Contracts.** Whoever may write in the log may add a contract, and that is so unless a ledger says otherwise. Four limits always hold:

- its work is limited, and counted before it runs;
- the room it takes is paid for or comes out of an allowance, as for every row (section 3);
- it goes by the hash of its code, and an instance by the hash of the code and of who made it, so nobody can take a name that others expect;
- it decides only about what people have put into it.

**In the other pages**

| Page | What changes |
|---|---|
| 03 | `programs` is `open` by default |
| 05 | the tables of section 3; the list of places; the rule about reading outside it |
| 07 | a step is shown with the places on its list, and its size is counted by them |
| 11 | runs side by side stay, and go by places |
| 04 | which balances a contract sees |
| 13 §2 | `balances`, `freezes`, `assets`, `devices` and `uses` as maps; `accounts` and `numbers` go |
| 13 §4, §5 | acts name devices by the hash of their card, `change.remove` too, and limits name assets by id. Today a number that moves lets a limit hold for another asset, or removes the laptop instead of the stolen phone |
| 13 §6.3 | `proofs.places`. The numbers in `proofs.accounts` go |
| 13 §6.6 | the form of section 4 |
| 13 §8.2 | the price for opening goes |
| 13 §8.5 | `charges0` and `charges1` become `charges`, by day |

## 9. To be proved and tested

**In Lean**

- The outcome of a transaction and what it writes depend only on the places in its list.
- Two transactions that do not conflict can be swapped: the state is the same, and so are both outcomes.
- Adds can be swapped, and the state's root does not depend on their order.
- What circulates of an asset stays below 2^128, whatever way money comes in.
- Section 6: what is final by that rule stays accepted, whatever deposits still come.

**Tests**

- Random transactions, refused ones among them, with entries that come late: the result is that of a full run from the start, in state, outcomes and fuel.
- A transaction that leaves out a place it needs is refused alike everywhere, whatever a device holds.

## 10. What it costs, and what was turned down

- **96 bytes more** for each plain payment, about 3 percent.
- **Hidden proofs of whole batches** become about a third dearer for each payment (estimated), since a path in a map can be longer than one in a list. No such proof is planned now.
- *A topic for each account.* Chronolog's fold, measured on a busy machine: with 10,000 topics each payment takes 54 ms if a program is shown all topics, as happens today, against 2 ms with 200. A copy of the engine takes 40 ms against 0.2. That could be mended. This could not: every payment would be two or more program calls. Each would have to trust that the other ran with the same amount, and a contract would have to be judged in every topic, with a state it does not have there.
- *Numbers given out when a window closes:* the balance would have two homes, and the closing would change the state.
- *Shortened hashes:* the whole ones would have to come along to find the rows, and somebody could make two assets with the same short id.
- *Reporting afterwards what was read:* it works as well, but then a conflict is noticed only once the work is done, and nothing can be sent to a shard before it runs.
