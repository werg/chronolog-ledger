# Accounts and contracts are topics

Status: the format, decided by the owner on 23 December 2026: topics are what runs side by side, for people's accounts and for contracts, and the same accounting runs over them. Nothing here is built. It belongs in the first release, because it decides how the state is laid out and what a person signs.

It changes Spec 05 (the tables), Spec 13 (accounts, assets, devices, the plain payment) and Chronolog's fold. Section 8 lists it.

## 1. Why

Today the ledger is one topic. Chronolog runs entries side by side when they touch different topics, so two payments between four people who have nothing to do with each other count as a conflict. They run one after the other, a payment that comes late makes every later one run again, and nothing is final before the whole ledger is closed up to it.

**So each person and each contract is a topic of its own.** What Chronolog has for topics then holds for them: they run side by side, have an address, can be followed one at a time, and come into being when they are first used.

**The accounting stays one program that sees the whole transaction.** It is called once, with the state of every topic the transaction names, and gives back what changes in each. All of it counts, or none. So "no money is made or lost" stays a statement about one function, and a contract still sees everything it has to decide about.

## 2. The topics

| Topic | What is in it |
|---|---|
| `account/<id>` of a person | everything of one person: balances in all currencies, freezes, devices and their use, objects they hold, permissions they gave, requests they were the first to sign, charges, free transactions used |
| `account/<id>` of a contract | one contract: which code guards it, its data, the objects under it, and its own balances in all currencies |
| `asset/<id>` | what circulates of a currency or a kind of thing. Its definition is fixed by its id, so reading that conflicts with nothing |
| `program/<hash>` | the code of a contract, once and for good |
| `object/<id>` | an object that can never change |
| `plan/<id>` | that this plan has been carried out |

- **Persons and contracts share one kind of name.** A payment holds 32 bytes that do not say which of the two it pays. Money paid to a contract's id under another kind of name would be lost.
- **A plan has its own topic.** The same plan can often be signed by one of several people. If its mark lay with whoever signed, it could happen twice. So its id leaves out who signs, who pays the fee and which topics are named. Plain payments have none, since the key number does it.
- *Requests* lie with the first signer by id, or with the first contract used where nobody signs.
- *The mark of an object that was used up* stays where the object lay. A reference to an object names its holder.
- **Every row lies in exactly one topic.** With that, what is proved about whole tables stays true.

**One account for all currencies.** A person has one topic, and in it a row for each currency they have something of. Today the rows of one person's currencies have nothing to do with each other.

- *One thing to follow, to freeze, to give rights to, and to send to a shard.*
- *A swap, or a fee in another currency,* touches one topic on each side.
- *Final by account* (section 6) goes by person in any case: devices, their key numbers and their limits are shared by all currencies.
- *It costs little.* Two payments by one person in different currencies conflict. They mostly do already, since they come from one device. Whoever pays *in* conflicts with nobody.
- *A proof stays small.* A topic is a part of the state's tree, and only the row that matters is shown.

Currencies never mix: each has its own row, and what comes in and goes out must match for each by itself.

## 3. What a transaction does to a topic

| | What it means | Conflicts with |
|---|---|---|
| **read** | the outcome may depend on what is there | write, add |
| **write** | what is there afterwards is new | read, write, add |
| **add** | a balance there grows, and nothing depends on how large it was | read, write. **Not with another add** |

**The topics are named in the signed entry**, with what is done to each. No state is needed for that, so every device has the same list, also one that is behind.

- What only follows from the *content* of an object, such as the contract that guards it or who holds it, the author's device looks up and names. A permission lies with all its ancestors in the topic of whoever gave the first one, so that is the one to name. The payer signs the list, so no carrier can change it.
- **Using a topic that is not named refuses the transaction** (`topic:not_named`), with nothing changed, on every device alike. It is not a fault of the device: then one odd entry would stop everybody for good.
- *A topic whose content a device does not have is asked for.* That is never a refusal.
- *No rule goes through all topics or all rows of a table*, or asks for the next free number.
- A refused transaction has its list too. Money that comes late can make it possible, so it has to run again like any other.

**What only this entry can create is an add too:** a new object, one that arrives with somebody, a new permission, an effect. Otherwise sending somebody an object would hold up all their payments. A new object's id follows from the transaction, so the entry cannot name it by that. It says "what output 3 makes".

**A plain payment** writes the payer's topic, and adds to the payee's and to the one fees go to. It reads nothing else.

**What stays one after the other in any layout:** payments by the same person, a payment that spends what another pays in, mints of one asset, and uses of one contract.

**Everything stands under a hash, and nothing is numbered.** A number is the length of a list when something is added. In the order of the authors' times an addition that comes late moves all numbers after it, and so does a recovery that gives up batches. A payment that was signed with a number then means something else. If an asset is signed as a number, somebody can define a worthless one of their own so that it takes this number.

**An asset's id covers its whole definition**, by a hash of it. Today it covers log, domain, issuer and a salt. Two different definitions could then have the same id and change places when an entry comes late.

**Leaving out a topic is no refusal towards others.** `topic:not_named` says nothing about whether the transaction would have been allowed. For a vault it is no answer to a request, like a step that could not be run (Spec 07 §2). Otherwise "it was refused" would be true of an exit that only left something out by a mistake.

**Balances**

- **Nobody has to open an account.** Having something is enough. No row means 0, and a row is never 0, so the state does not depend on the order of the additions.
- **An add never fails.** What circulates of an asset stays below 2^128, so no balance grows too large. That is to be proved for every way in which money comes in, the genesis included. In the module, a balance that is too large is a fault and not a refusal.
- **An add needs no right in the payee's topic.** Everything else does, and it is the accounting that decides.
- **A fee is an add**, by each payment. It is not summed up and booked later: in between it would be in no account. The price for opening an account goes (Spec 13 §8.2), since it would ask about the payee.
- A freeze concerns the payer only. Somebody who is frozen can still be paid (Spec 13 §12).
- **A contract sees the balance** only of those that money leaves, and its own. If it saw every balance touched, as today, each deposit would be a read.

**Devices**

- Every signature names the hash of the card. Otherwise a carrier could choose between two cards with the same key, and one payment could be carried out twice.
- A removed card leaves its mark for good. If it could be added again, its key numbers would begin at 0, old payments would count again, and its key would be used more often than is safe.
- Renewing a device gives a new card, and so always takes a new daily key.

**Charges**

- `day` is `floor(validUntilMs / 86,400,000)`. It is a fixed length, so that no change of the config changes what a key means.
- The time is checked before the charge is looked up. So nothing reads or writes a day that is over, and nothing has to be dropped. **A device may throw away what is in such a day and keep only its digest.** The root stays the same, so it need not agree with anybody when. About 100 bytes a day remain. The tree has to be able to hold a part of which only the digest is known. A checkpoint carries these digests in place of the contents, and the root is worked out from them, so a new device need not fetch the days that are over.
- It throws away only what was already over in the oldest state that a recovery could still go back to. That holds for everything that is thrown away because of its age.

**Who may fill the state.** Accounts, receipts, objects and definitions stay for good, and anybody can make up ids. So every ledger needs one of three things, whatever its layout. The first two are for ledgers that take payments from strangers:

- *A price.* Whoever creates a row pays for it, by the count of Spec 03 §2.2, which follows from the bytes alone.
- *An allowance by time*, in units of that count and not in number of payments. It cannot go by the paying account, since those cost nothing. It goes by who brought the entry into the log: a member or a host the log knows. A stranger's payment counts against whoever carries it. Members have their own share, and strangers cannot use it up.

- *A number of free transactions for each account*, in a ledger that knows its accounts, such as ku. The config names how many are free in what period. Beyond that the price holds. The counter lies in the person's topic, which the payer writes in any case, so nobody else waits. The period goes by the entry's date. One transaction of ordinary size counts as one, and a large one as several, by the count. One that is refused after it has made work counts too.

*A price or free transactions need windows that close*, or an agreed order. Where nobody closes anything, an entry can be dated into any period. An entry dated ahead waits until its time, so nobody uses up the next period's.

**Who gets free transactions never decides whose money moves.** Somebody given a right by the ledger's rules may say which accounts have them. An account that never had them, or loses them, can still pay by paying the price, and somebody else may pay it for them. Otherwise letting people in would become a way of freezing them. So such a ledger has a price, and a change of the price is a change of the rules, with its waiting time.

A smallest amount for each asset would not help: anybody can define an asset of their own, and a share or an exit below it would be stuck.

## 4. The plain payment

```text
transaction = 01 ‖ payment (192) ‖ card (192) ‖ signature (3,280)          3,665 bytes
```

| Bytes of the payment | What they hold |
|---|---|
| 0–31 | the payee's id, a person or a contract |
| 32–63 | the asset's id |
| 64–95 | the entry before it from this device (section 4.1) |
| 96–111 | the amount, above 0 |
| 112–117 | the author's time, in ms |
| 118–119 | the daily key number, and in the highest bit whether it may cost the fee |
| 120–123 | the last minute in which it may be carried out |
| 124–127 | a random salt |
| 128–159 | a memo or a claim |
| 160–191 | `commandId`, or 32 zeros |

The payer is in the card, and the account for fees follows from the ledger's rules, which are in the key the payment is hashed with. The card names its two limits with whole asset ids, so it grows from 128 to 192 bytes. All in all 128 bytes more than in Spec 13.

*May it cost something?* A late entry of the payer's own can use up what was free, and a payment sent as free would then cost money. Without the bit it is refused instead.

The list of topics needs no bytes here: payer, payee and fee account are all there is.

### 4.1 Each device signs a chain

**Every entry names the one before it from the same device,** by its hash. In the general form too.

- *Nothing can be slipped in.* A device that later signs an entry with an earlier date has to put it at the end, or sign two entries that name the same one before. Those two together prove that it lied.
- *Gaps show.* Whoever gets an entry knows whether one before it is missing, and asks for it. A device keeps its entries until they are final.
- An entry that came too late and is out stays a link. The next one names it.
- A device that has lost its memory gets a new card and begins a new chain.

A chain alone does not stop somebody from spending twice. They can sign two entries after the same one and show each to somebody else. That takes the validators, who let in only one ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §7). Nor does it order what a person's two devices do at the same moment, since both chains are honest. That is what the topic's history is for.

## 5. Running side by side, and again

**The result is always that of running everything one by one in the ledger's order.** The topics only decide what has to wait, and what has to run again:

- Transactions whose topics do not conflict can run at once.
- If one comes late, those after it run again that hang together with it: that share a topic with it, or with one that runs again, unless both only read it or both only add to it. All others stay as they are.
- An add takes effect at its own place in the order. If the payee spends later in the same window, that payment sees the money. What is kept of a transaction that need not run again is "+10", and not the new balance. A refused one that pays a fee keeps that too.
- **The root after a single step** is made only once the entry is final, when nothing can come before it any more. Nobody signs a step that is not final (Spec 07).
- Another program or config makes everything after it run again.

How much that saves depends on the ledger. Estimated from 0.16 ms for each payment, measured without the signature check on a prototype of the Rust rules: with a window of 5 s one late payment costs up to 8 ms today at 10 payments a second, 80 ms at 100 and 0.8 s at 1,000. So speed counts in large ledgers. Sections 6 and 7 matter in all of them.

## 6. Final by account

A window is closed for the entries of one owner as soon as the validators have decided about all of that owner's entries up to then ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md)). **A payment is final before the rest of the ledger is closed if**

1. the window is closed for the payer's topic up to its time, so no other payment of theirs with an earlier date can come any more, and
2. the balance that is already final covers this payment **and all earlier ones from that account in this window, the refused ones too**, and for each the fee it may cost.

**Before the first holds, nothing is final,** however much the account holds. A payer can send a payment, show it, and then send another with an earlier date that takes the money. So a payee waits out the payer's window in any case, and is only spared waiting for everybody else's.

The second is needed for this reason. An account holds 1. Ada sends 2, which is refused, then 1, which goes through. Now a deposit of 1 comes in, dated before both. The 2 go through, and the 1 is refused. With the rule, the payment of 1 has to wait, since 2 and 1 are more than the account holds. A small program went through 945,000 such cases with three payments and up to two late deposits. "The account covers this payment" was wrong in 30,521 of them, the rule above in none.

A refusal for lack of money is final only when everything up to it is closed, because a deposit can come from anywhere.

## 7. Shards

In a large group a drawn part of the validators decides about an entry ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §6). **An entry goes to the shard of each topic it writes**, by the hash of the topic's name. So two payments of the same money always meet in the same shard, and the earlier one wins. What freezes somebody or removes a device writes the same topic, and so goes there as well.

- An entry that writes several topics counts only if each of their shards lets it in.
- **A shard only decides what is in.** Every device still works out the whole ledger, so no shard can make money, however many of its members lie.
- An add needs no consent from the payee's shard.

## 8. What has to change

**In Chronolog**, for every program and not only for the ledger:

1. **A command over several topics of one program.** The entry names them with read, write or add. The program is called once, gets these topics and no others, and what it gives back counts for all or for none.
2. **Topics on the fly, several levels deep.** The log says under which names, and by which commands. The first use does not hold up anything else. Today a first use runs alone, and there is one level.
3. **Many topics must cost nothing.** Measured on a busy machine: with 10,000 topics each payment takes 54 ms, because a program is shown all of them, against 2 ms with 200. A copy of the engine takes 40 ms against 0.2. A run gets only what it names, and copies share what has not changed.
4. **Add** as something a command can do to a topic.
5. **After a late entry only what hangs together with it runs again**, and refused entries keep their list.
6. **Views, rights, finality and shards by topic.** A device that shows one person need not follow the others.
7. **One root**: the state's tree has a part for each topic.

**Contracts.** Whoever may write in the log may add a contract, and that is so unless a ledger says otherwise. The accounting runs its code, so no topic needs a program of its own. Four limits always hold:

- its work is limited, and counted before it runs;
- the room it takes is paid for or comes out of an allowance, as for every row (section 3);
- its code goes by its hash, and an instance by the hash of the code and of who made it, so nobody can take a name that others expect;
- it decides only about what people have put into it.

**In the other pages**

| Page | What changes |
|---|---|
| 03 | the twelve tables are divided among the topics; `programs` is `open` by default; what an asset's id covers |
| 04 | which balances a contract sees |
| 05 | the tree by topics; the list in the entry; the rule about using others |
| 07 | a step is shown with the topics it names, and its size is counted by them; `topic:not_named` shows no `Refused` |
| 11 | one call over several topics; entries run side by side |
| 13 §2 | persons, devices, balances and freezes in the person's topic; `accounts`, `numbers` and all lists go |
| 13 §4, §5 | acts name devices by the hash of their card, `change.remove` too, and limits name assets by id. Today a number that moves lets a limit hold for another asset, or removes the laptop instead of the stolen phone |
| 13 §6.3 | the list of topics. The numbers in `proofs.accounts` go |
| 13 §6.6 | the form of section 4 |
| 13 §8.2, §8.5 | the price for opening goes; `charges0` and `charges1` become `charges`, by day |

## 9. To be proved and tested

**In Lean**

- The outcome of a transaction and what it changes depend only on the topics it names.
- Two transactions that do not conflict can be swapped: the state is the same, and so are both outcomes.
- Adds can be swapped, and the state's root does not depend on their order.
- What circulates of an asset stays below 2^128, whatever way money comes in.
- Section 6: what is final by that rule stays accepted, whatever deposits still come.

**Tests**

- Random transactions, refused ones among them, with entries that come late: the result is that of a full run from the start, in state, outcomes and fuel.
- A transaction that leaves out a topic it needs is refused alike everywhere, whatever a device holds.
- 100,000 persons cost a payment no more than 100 do.

## 10. What it costs, and what was turned down

- **128 bytes more** for each plain payment, about 4 percent.
- **Hidden proofs of whole batches** become about a third dearer for each payment (estimated), since a path in a map can be longer than one in a list. No such proof is planned now.
- *One call of the program for each topic:* each would have to trust that the others ran with the same amount, and a contract would have to be judged in every topic, with a state it does not have there.
- **A topic more for each general transaction**, `plan/<id>`, for good.
- *A topic for each person and currency:* the parts of one person would be closed, followed and frozen one by one, while their devices tie them together anyway.
- *Numbers given out when a window closes:* the balance would have two homes, and the closing would change the state.
- *Shortened hashes:* the whole ones would have to come along to find the rows, and somebody could make two assets with the same short id.
- *Reporting afterwards what was used:* then a conflict is noticed only once the work is done, and nothing can be sent to a shard before it runs.
