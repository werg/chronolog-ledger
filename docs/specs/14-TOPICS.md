# Accounts and contracts are topics

Status: the format, decided by the owner on 23 December 2026: topics are what runs side by side, for people's accounts and for contracts, and the same accounting runs over them. **Built:** a topic for each account, contract, row, asset and supply, each with a state tree of its own, and with a program of its own for the money book and each contract, `once` ([Spec 05 §1](05-AUTHENTICATED-STATE-AND-WITNESSES.md)), and freezes ([Spec 13 §6](13-people.md)). What becomes final by account (§6) is Chronolog's `lasts`, which `LedgerSession.lasts` passes on. Devices are members of an `account` ([Spec 13 §1](13-people.md)), and work costs nothing ([Spec 20 §2.5](20-FOUNDATION-COMPLETENESS.md)).

> Which mechanisms went, and why these stayed: [15-ONE-WAY-FOR-EACH-THING.md](15-ONE-WAY-FOR-EACH-THING.md). The signed form of an entry is Chronolog's (its `ENTRY_FORMAT.md`).

## 1. Why

Chronolog runs entries side by side when they touch different topics. When the ledger was one topic, two payments between four people who have nothing to do with each other counted as a conflict. They ran one after the other, a payment that came late made every later one run again, and nothing was final before the whole ledger was closed up to it.

**So each person and each contract is a topic of its own.** What Chronolog has for topics then holds for them: they run side by side, have an address, can be followed one at a time, and come into being when they are first used.

**One program sees all of a deal: the money book.** It is asked once, with the state of every topic of its own that the deal names. The contracts below it are asked first, each with its own state, and it hears their answers and strikes the deal ([03 §2.2](03-RESOURCES-AND-AUTHORITY.md)). All of it counts, or none. So "no money is made or lost" stays a statement about one function, and a contract still sees everything it has to decide about.

## 2. The topics

| Topic | What is in it |
|---|---|
| `frozen/<id>` | whether one holder is frozen in one asset, by a hash of both. Only for an asset whose id says that it can be frozen (Spec 13 §6.2). It belongs to the rules |
| `book` | which program the money book is, with all that follows below it |
| `book/account/<id>` | everything of one person or one contract: balances in all currencies, what has been carried out in its name |
| `book/state/<id>` | one contract: which program it has, and its state. Contracts may begin topics below their own |
| `book/asset/<id>` | the definition of a currency or a kind of thing. Its id fixes it |
| `book/supply/<id>` | how much of it circulates, and for unique things a row for each one there ever was, so that no seat 14 is issued twice |
| `book/row/<id>` | one row that was laid: what lies in it, whose it is, and its terms ([Spec 03 §2.4](03-RESOURCES-AND-AUTHORITY.md)) |

- **Persons and contracts share one kind of name.** A payment holds 32 bytes that do not say which of the two it pays. Money paid to a contract's id under another kind of name would be lost.
- *A contract's topic* bears its id, and money is paid to that same id. Its money lies in the book's topic of that id, where its program can't write.
- *Whoever makes something of an asset* names the asset as read. Its content is fixed, but it may arrive late, and then what was refused for lack of it runs again. Whoever only moves something need not name it. A program that an entry begins or asks is content that the entry declares.
- The mark of an import lies with whoever acted on it.
- **Every row lies in exactly one topic.** With that, what is proved about whole tables stays true.

**One account for all currencies.** A person has one topic, and in it a row for each currency they have something of. 

- *One thing to follow, to give rights to, and to send to a shard.*
- *A swap* touches one topic on each side.
- *Final by account* (section 6) goes by person in any case: whoever decides about an account does so for all its currencies.
- *It costs little.* Two payments by one person in different currencies conflict. They mostly do already, since they come from one device. Whoever pays *in* conflicts with nobody.
- *A proof stays small.* A topic is a part of the state's tree, and only the row that matters is shown.

Currencies never mix: each has its own row, and what comes in and goes out must match for each by itself.

## 3. What a transaction does to a topic

| | What it means | Conflicts with |
|---|---|---|
| **read** | the outcome may depend on what is there | write, add |
| **write** | what is there afterwards is new | read, write, add |
| **add** | a balance there grows, and nothing depends on how large it was | read, write. **Not with another add** |

**Where members settle each topic by itself, two of these are told apart further** (`Uses::told`, `toldUses` in Lean), so that nobody waits for what makes no difference to them:

- **spend** is a write that more money coming in cannot make fail. It is so for whoever only pays from their own account, for a row and for a supply. It is not so for a contract, which may answer anything once it has more, nor for an account whose state the entry looks at.
- **fixed** is a read of what never changes once it is there: an asset's definition.
- **Turns:** an entry is settled first in the accounts of its signers, then in the contracts it asks, one after the other by their ids, and then in all else together (Spec 10 §3, item 5).

*Tested* on random histories: whatever is accepted is accepted as well when somebody pays any of its signers right before. *To be proved in Lean.*

**The topics follow from the signed entry alone**, with what is done to each. No state is needed for that, so every device has the same list, also one that is behind.

- **Each program has a second function for it** (`bound`): the bytes of what it is asked in, its topics and what it asks below out. It sees no state, has a small limit of its own, and goes by the program and the ledger's rules in force at the entry's place. An entry signed for others is refused free of charge and never run under the old ones. So is one where the function fails, on every device alike.
- For a general transaction it gives what follows from the bytes: signers, asks and what they read, rows, payees. For a payment that is payer and payee.
- So there is no second list that a carrier could get wrong. A host that only passes entries on and does not have the program can be told the topics, but nobody relies on that.

- What only follows from the *content* of something, such as which row holds an offer or what a contract has to look at, the author's device looks up and names. The payer signs that, so no carrier can change it.
- **Using a topic that is not named refuses the transaction** (`topic:not_named`), with nothing changed, on every device alike. It is a refusal like any other, also towards a vault (Spec 07 §7.1): otherwise somebody could request a transaction that leaves out a topic, and no honest post could answer it. A client checks its own list before it signs. It is not a fault of the device: then one odd entry would stop everybody for good.
- *A topic whose content a device does not have is asked for.* That is never a refusal.
- *No rule goes through all topics or all rows of a table*, or asks for the next free number.
- A refused transaction has its list too. Money that comes late can make it possible, so it has to run again like any other.

**What only this entry can create is an add too:** a new row. So two people who send somebody something do not conflict with each other. A new row's id follows from the transaction, so the entry cannot name it by that: it isn't named at all. A contract's id is known before it begins ([03 §1.2](03-RESOURCES-AND-AUTHORITY.md)), so an entry names it like any account, and where an ask begins it, its `state/<id>` is written.

**Something that arrives does conflict with the payments of whoever gets it**, since those write the same topic. If it comes late, their later payments run again. That does no harm:

- *Running again is not waiting.* When a payment is final depends on the entries of the payer's own devices and on the balance already settled (section 6), and not on what arrives.
- *Nobody has to agree to it*, neither the payee nor their shard.
- A stranger who sends many small things late costs the payee's readers some computing. The price or the limit for each account bounds that.

**A payment** writes the payer's topic, and adds to the payee's. It reads nothing else. In an asset that can be frozen it brings a path with it (Spec 13 §6.2), and still waits for no other topic.

**What stays one after the other in any layout:** payments by the same person, a payment that spends what another pays in, mints of one asset, and uses of one contract.

**Everything stands under a hash, and nothing is numbered.** A number is the length of a list when something is added. In the order of the authors' times an addition that comes late moves all numbers after it, and so does another orderer who gives up batches. A payment that was signed with a number then means something else. If an asset is signed as a number, somebody can define a worthless one of their own so that it takes this number.

**An asset's id covers its whole definition**, by a hash of it. If it covered less, two different definitions could have the same id and change places when an entry comes late.

**Balances**

- **Nobody has to open an account.** Having something is enough. A balance is 16 bytes, the lowest first and always as many, and the row goes when it is zero. So the state does not depend on the order of the additions.
- *A list of running totals*, for hidden proofs of what somebody was paid, is a topic of its own (`totals/<account>/<asset>`) for accounts that ask for it. No payment waits because of it.
- **An add never fails.** What circulates of an asset stays below 2^128, so no balance grows too large. That is to be proved for every way in which money comes in, the genesis included. In the module, a balance that is too large is a fault and not a refusal.
- **An add needs no right in the payee's topic.** Chronolog checks once whether the author may write under names like `account/*` at all. Everything else the accounting decides.
- A freeze concerns only whoever something is taken from, and only where the asset's id says that somebody can freeze it. Then the topic that says it is read. Somebody who is frozen can still be paid (Spec 13 §6).
- **A contract sees the balance** only of those that money leaves. If it saw every balance touched, each deposit would be a read.
- **Of its own money it sees what it has counted, and not what has merely arrived.** An act takes in a named amount, and is refused if less has arrived ([17-LAWS.md](17-LAWS.md) §4). Otherwise the price of a share would depend on payments that have no place in the contract's history, and nothing would be final there before the whole ledger is closed. Paying out takes from what is counted.

**What has been carried out** (`once`)

- The body of every transaction names `{ at, id }`: *an intention, and the account where its mark lies*. `at` is somebody who signs it, or a contract *whose answer takes the id*. So the mark lies in the same place whoever enters the transaction, and it happens once.
- **That a contract merely runs is not enough.** An id made from a name, such as a bill's number, can be guessed. Whoever may do anything at all with a contract could otherwise use up the id with a trifle, and the bill would be refused. So its program says whether this act may take the id, and one that says nothing takes none. A treasury takes it for what enough members approved, and an escrow anybody may prod takes none.
- **The first 4 bytes of `id` say how long it can be carried out at all,** in minutes, at most about 32 days ahead. Whoever signs the same intention again takes over the whole `id`, so no try is valid longer. After that the mark can go.
- The marks lie in two halves by time. The older one is emptied with one write, and only by an entry whose time is past *every* end in it. An entry's last minute lies at or before the end in its `id`, and both go by that same time.
- `ff ff ff ff` means for good, for whoever asks for it.
- **Only an entry that is accepted writes the mark,** never one that is refused.
- **A new `id` for the same payment is safe only once the device has held a batch dated after the old one's end for as long as the app wants, an hour by default** ([Spec 13 §2](13-people.md)). Without that a client signs again with the old one, or waits. Otherwise a new orderer could date their batches a little earlier, and the old try would go through as well.
- **Whoever signs something for a transaction that somebody else enters signs the whole of it,** or the whole plan, and with it all of `once`. An approval that left out how long it is good for could be used once with each end. So a co-signer signs everything that has an effect: `once`, the rules, the last minute. Whoever enters it adds only their number, the date and the entry before. **What is refused counts for whoever enters it,** or one signer could enter the same body ten times at the others' cost.

**Who may fill the state.** Accounts, contracts and definitions stay for good, and anybody can make up ids. Holding back who writes without end is the log's, by one limit on work for each person ([Spec 20 §2.5](20-FOUNDATION-COMPLETENESS.md)). The ledger has no price and no free share of its own.

A smallest amount for each asset would not help: anybody can define an asset of their own, and a share or an exit below it would be stuck.

## 4. A payment is an entry

**It has no form of its own.** Whoever pays writes the entry themselves, so its signature, date, device and place after their last entry are the log's own ([Spec 20 §2.5](20-FOUNDATION-COMPLETENESS.md)). What is left of a payment is 639 bytes (measured). A second way to say the same would save about 400 of some 4,000 bytes, most of which are the signature, and the kernel, Lean and every window that shows a payment would have to know both.

**`once.id` is its salt as well.** Nobody with a say in the content can prepare two payments that one signature fits. And whoever is shown a payment's id from a private ledger can't test guesses about what is in it, if 28 random bytes are in there. With an id that follows from a name they can test the name ([Spec 13 §2](13-people.md)).

### 4.1 Each device signs a chain

Every entry names the one before it from the same key (`after`; Chronolog's `docs/ENTRY_FORMAT.md` §3 and §6, where a domain is chained). What the ledger has from it:

- *Nothing can be slipped in.* Whoever later signs an entry with an earlier date has to put it at the end, or name the same one before twice. Everybody can see that, and validators let in only one of the two ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §3).
- *Gaps show.* Whoever gets an entry knows whether one before it is missing, and asks for it.
- **The log checks the chain, not the accounting,** which cannot know an entry that never got in.
- **An entry goes by names and not by outcomes.** One that was refused stays a link and holds up nothing behind it, so a device can send several at once.
- **Two entries after the same one cost a payer nothing.** An honest device does it too, after a crash that lost its last write, or from a copy of its disk. One of the two counts. *A validator's votes are different* ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §2).

A chain alone does not stop somebody from spending twice. They can sign two entries after the same one and show each to somebody else. That takes the validators. Nor does it order what a person's two devices do at the same moment, since both chains are honest. That is what the topic's history is for.

## 5. Running side by side, and again

**The result is always that of running everything one by one in the ledger's order.** The topics only decide what has to wait, and what has to run again:

- Transactions whose topics do not conflict can run at once.
- If one comes late, those after it run again that hang together with it: that share a topic with it, or with one that runs again, unless both only read it or both only add to it. All others stay as they are.
- An add takes effect at its own place in the order. If the payee spends later in the same window, that payment sees the money. What is kept of a transaction that need not run again is "+10", and not the new balance.
- **The root after a single step** is made only once the entry is final, when nothing can come before it any more. Nobody signs a step that is not final (Spec 07).
- Another program or config makes everything after it run again.

How much that saves depends on the ledger. Estimated from 0.16 ms for each payment, measured without the signature check on a prototype of the Rust rules: with a window of 5 s one late payment costs up to 8 ms today at 10 payments a second, 80 ms at 100 and 0.8 s at 1,000. So speed counts in large ledgers. Sections 6 and 7 matter in all of them.

## 6. Final by account

**Built,** by the name of *lasting* (Chronolog's `docs/FINALITY.md`; `LedgerSession.lasts`). An app says "paid" once a payment lasts, about one exchange after it was written, and final it is at the next closing. The ledger's program says for each topic whether more money there could make the entry fail (`spend`, `crates/book/src/topics.rs`). The second condition below is kept in a stricter form that needs no sums: *while an earlier entry over the same account is refused or open, no later one lasts.* So the case of 2, then 1, then a late 1 can't happen to anybody who was told "paid" (`members.test.ts`). In the hour in which its program was bound, a payment also waits until the log's authority is final past it.

A window is closed for the entries of one owner as soon as the validators have decided about all of that owner's entries up to then ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md)). **A payment is final before the rest of the ledger is closed if**

1. the window is closed up to its time for the payer's topic, and for every other whose changeable content it reads, so nothing that matters to it can come with an earlier date (what has only arrived in a contract is not among that content, section 3), and
2. the balance that is already final covers this payment **and everything earlier that takes from that account in this window, the refused ones too**, also by somebody with a permission.

**Before the first holds, nothing is final,** however much the account holds. A payer can send a payment, show it, and then send another with an earlier date that takes the money. So a payee waits out the payer's window in any case, and is only spared waiting for everybody else's.

The second is needed for this reason. An account holds 1. Ada sends 2, which is refused, then 1, which goes through. Now a deposit of 1 comes in, dated before both. The 2 go through, and the 1 is refused. With the rule, the payment of 1 has to wait, since 2 and 1 are more than the account holds. A small program went through 945,000 such cases with three payments and up to two late deposits. "The account covers this payment" was wrong in 30,521 of them, the rule above in none.

**An entry over somebody else's topic holds up nobody's other payments.** As long as it is open there, it counts among what takes from the account, with all it could cost. So the next payment is final if the balance covers both. It waits only if the money is not enough for both, or if the open entry changes more than money there, such as a device.

**If such an entry is out, it needs a new date, and so a new number and signature.** Whoever does not want to be there for that signs only the body, with `once` and its last minute, and has somebody else enter it (section 3). Any carrier can then enter the same body again, and it takes effect once.

A refusal for lack of money is final only when everything up to it is closed, because a deposit can come from anywhere.

## 7. Shards

The members present are drawn into groups, and each decides about the topics that fall to it in a period ([10-MEMBER-CONSENSUS.md](10-MEMBER-CONSENSUS.md) §6). Such a group is the shard of its topics. With few members it is one group, everybody. **An entry goes to the shard of each topic it writes.** So two payments of the same money always meet in the same shard, and only one gets the place. What freezes somebody or removes a device writes the same topic, and so goes there as well.

- An entry that writes several topics counts only if each of their shards lets it in.
- **A shard only decides what is in.** Every device still works out the whole ledger, so no shard can make money, however many of its members lie.
- An add needs no consent from the payee's shard.

## 8. Who may add a contract

What this page asked of the log is Chronolog's since: one command over several topics of a program, topics that begin on the fly at any depth, `add`, running again only what hangs together, one root over all topics, views and finality by topic, and chained domains (its `docs/BATCH_PROGRAMS.md`, `docs/TOPIC_TREE.md`, `docs/STATE_TREE.md`, `docs/ENTRY_FORMAT.md`).

Whoever may write in the log may add a contract, and that is so unless a ledger says otherwise. So each contract is the program of its own topic: it has its own code and state, says itself what it becomes, and runs beside those that touch other topics. Nobody binds it, and the log's authority doesn't know of it (`fund-log.test.ts`: a member with nothing but `write` starts one with a program nobody had seen). The book hands it its question and carries out what it answers about money, instead of the log asking it directly, because an entry about money has to hold for all it touches or for nothing. Three limits always hold:

- its work is limited, and counted before it runs;
- its code goes by its hash, and an instance by the hash of the code and of who made it, so nobody can take a name that others expect;
- it decides only about what people have put into it.

## 9. To be proved and tested

**In Lean**

- The outcome of a transaction and what it changes depend only on the topics it names.
- Two transactions that do not conflict can be swapped: the state is the same, and so are both outcomes.
- Adds can be swapped, and the state's root does not depend on their order.
- What circulates of an asset stays below 2^128, whatever way money comes in.
- Section 6: what is final by that rule stays accepted, whatever deposits still come, **and with the same outcome**. For contracts too: a step sees of arrived money only whether enough of it is there.

**Tests**

- Random transactions, refused ones among them, with entries that come late: the result is that of a full run from the start, in state, outcomes and fuel.
- A transaction that leaves out a topic it needs is refused alike everywhere, whatever a device holds.
- 100,000 persons cost a payment no more than 100 do.

## 10. What it costs, and what was turned down

- **Hidden proofs of whole batches** become about a third dearer for each payment (estimated), since a path in a map can be longer than one in a list. No such proof is planned now.
- *One call of the program for each topic:* each would have to trust that the others ran with the same amount, and a contract would have to be judged in every topic, with a state it does not have there.
- *A topic for each person and currency:* the parts of one person would be closed, followed and frozen one by one, while their devices tie them together anyway.
- *Numbers given out when a window closes:* the balance would have two homes, and the closing would change the state.
- *Shortened hashes:* the whole ones would have to come along to find the rows, and somebody could make two assets with the same short id.
- *Reporting afterwards what was used:* then a conflict is noticed only once the work is done, and nothing can be sent to a shard before it runs.
