# 07 — Disputes: a Vault That Need Not Trust the Other Ledger's Committee

**Status:** Built. What decides whether a post stands is proved about the Rust that runs (§11). **A vault that goes by a watch must not hold real money** before somebody outside this project has reviewed all this, and before the model and the proofs of [28 §3.4](28-WHAT-IS-LEFT-TO-BUILD.md) are there.
**Central question:** *A vault holds one ledger's money for use on another. How can it pay only what the other ledger's own rules produced, even if everyone who signs for that ledger lies?*

> **Owns** `BookOf`, `StepInput`, the steps tree, `Claim`, `Carried` and the evidence for all of them, how a watch has another ledger's book judged (`crates/contracts/watch/src/judge.rs`, `packages/core/src/watch.ts`), and the contract `watch` with its base `dispute` (`crates/contracts`; `packages/kit/src/watch.ts`).

*Home* is the ledger that issues the money and holds the vault. *Away* is the ledger (an L2) where claims on it are used.

---

## 1. Whose word a vault takes

A vault ([Spec 06 §2](06-COMPOSITION-AND-MINIMAL-CORE.md)) goes by the word of the other ledger's signers (a source), or by that of a contract on its own ledger: a **watch**. That is the only difference between the two, so there is one kind of vault.

| | A committee | A watch |
|---|---|---|
| An exit is paid | as soon as a state holding it is signed | once a state holding it has *stood*: for `askMs` nobody asked about it, or everybody got an answer |
| A dishonest quorum away can | take everything in the vault | delay, reorder and leave out. It cannot take money that nobody gave it |
| What it rests on | honest signers | one person who looks at home at least once every `askMs`, and acts |
| What it shows at home | exits | exits, and each transaction someone asks about |

**Take a committee** when everyone who puts money in would also hand that sum to the signers: friends, a club, one firm's own ledgers. It pays within seconds, and nobody has to watch.

**Take a watch** in every other case, and when nobody can say who will be signing in a year.

What a vault goes by never changes, and a wallet says which it is before a deposit. Many vaults can go by one watch.

## 2. How it works

1. **Post.** Anyone may bring to home a state that the away committee signed, together with a *claim*: "these `count` steps, committed to by this tree, lead from that earlier state to this one". The post puts up a bond.
2. **Ask.** For `askMs` the post can be asked, against a smaller sum:
   * *Step `i`*: show that step `i` is what the book makes of its input.
   * *Data*: show all the steps.
   * *Omitted*: show what became of a request made at home long enough ago (§5).
3. **Answer.** Whoever can answers within `answerMs`. An answer is something home finds out itself by running the ledger's money book (§3), never somebody's word. It ends that question and no other.
4. **Strike.** If a question goes unanswered, anyone may strike the post with it. The post is gone, and whoever asked gets their money back and part of the post's.
5. **Stand.** A post stands when its time to be asked is over and no question is open, if it goes on from the state that stood last. That state is then the *tip*. The watch writes it under `stands`, and vaults go by that row alone.

```mermaid
stateDiagram-v2
    [*] --> Posted: post (bond)
    Posted --> Posted: all steps shown, its time begins again
    Posted --> Struck: a question unanswered for answerMs
    Posted --> Stood: askMs passed, no question open, and it goes on from the tip
    Struck --> [*]
    Stood --> [*]: the new tip
```

**A post counts its open questions.** While one is open it can't stand, whatever the time. So there is no last moment to which a strike could come too late. Nor can asking delay a post for ever: nothing can be asked after `askMs`, and each question ends within `answerMs` by an answer or by a strike. So a post that is honest and answered stands after `askMs + answerMs` at the latest, and after twice that if its steps had to be shown.

**After *Data*.** Showing all the steps begins the post's time again, once: from then on everyone has the whole `askMs` to ask about what they now see. Someone who was refused the steps may only learn of them then.

**Why there is no bisection.** Bisection finds one bad step among many without showing the others. It needs both sides to know the same input. Here the committee chooses the input, so someone the steps were hidden from cannot say which half is wrong. Someone who does know the steps needs no search: the tree holds the state after every step, so they compare it with their own and name the first that differs. A dispute takes one round when the steps are known, and two when they had to be asked for.

**Why the poster shows, and not the asker.** The burden is on whoever wants money out. Steps too large to check, a program nobody knows, missing data, a malformed proof and silence all come to the same thing: no answer, so the post falls. The asker needs no proof, only the number of a step.

**Why the committee does not sign the steps.** The claim is the poster's, and binds only the poster's bond. A false claim about a true state costs its poster a bond and does not brand the state. A false state has no true claim, so every post of it can be struck.

**Many at once.** All posts and questions of a watch are rows of its state, so its entries come one after another, and none fails because another was first.

## 3. Evidence: what home finds out itself

A question is answered with evidence that lies beside the deal and that the watch alone is shown (`brings`, [Spec 04 §2](04-PROGRAMS.md)). **The watch checks it,** and asks Chronolog's runner for the verdict where a program has to run. The kernel of home knows nothing of steps, claims or other ledgers' programs.

| Evidence | Shows | What it holds |
|---|---|---|
| `step` | step `index` of the claim is what the away ledger's book makes of its input, from the state after the step before to the state the claim says comes after it | the two leaves and their paths, the step's input, a witness |
| `data` | all the claim's steps | every step's input, and the state and clock after it |
| `refused` | that book refuses, in the state the claim leads to and at that state's time, the transaction that was asked for | the transaction, a witness |
| `Carried` (for a request, §5) | what the transaction is that home is asked to have carried out: what the book alone decides about, at any time | the book's input, the programs that the entry declares, and all signatures |

* **The away ledger's own book judges.** The runner takes the module that the claim names, by its hash, runs it on the witness with the contracts below it, and says what comes of it and the roots after it (Chronolog's `judge` for one layer). The watch takes the roots of all topics from the state before, puts those after in their place, and compares the root that gives.
* **What a shown step rests on at home.** If the step brings a row of home's state, such as a deposit, the watch looks at that row itself. The entry names it among its `reads`, or there is no answer. A step that was shown anything else of any other ledger doesn't hold, since home has only the poster's word for it (§7).
* **Default: nothing is shown.** Whatever is missing, malformed, too large or unknown answers no question, on every replica alike: not that a step holds, and not that a transaction was refused either. The witness is never looked up in a replica's own store, where some would have a node and others not. An error that is the host's own fault is thrown on and never taken for an answer.
* **No answer convicts nobody, for either side.** A step that home could not run to its end shows neither that it holds nor that its poster lied ([Spec 12 §8](12-CHANGING-THE-PROGRAM.md)). What then counts is only who had to show something in time.

This is the line between *what* is shown and *how*. A validity proof can later become other evidence for the same questions, for a new watch. The money in vaults that go by the old one stays under what it was put in for.

### 3.1 Books, steps, claims

`BookOf` is everything about the away ledger that decides what a transaction does to money there, apart from the transaction and the state:

```ts
interface BookOf {
  logId: Bytes32; domainId: string   // where the ledger is
  program: Bytes32                   // the content hash of its book
  config: Uint8Array                 // the book's own config: how much a deal may take, the notice of what is below, that others check it
}
```

A watch holds its hash, `SHA-256("chronolog-ledger/book-of/v1" || CBOR(BookOf))`. The rules above the book aren't in it.

A **step** is what the book did with one input that it carried out and that counted:

```ts
interface StepInput {
  atMs: U64                          // the time that counted for it
  fuel: U32                          // what the entry let the book take
  input: Uint8Array                  // BookInput (Spec 03 §2.1)
  given: Uint8Array                  // what the rules handed the book (RulesToBook, §8.2)
  shown: ShownPart[]                 // what the entry was shown: rows of home's contracts, and nothing else (§7)
  content: Bytes32[]                 // the programs that the entry declared
}
```

Its *clock* is `atMs`. Time never goes back from one step to the next. What the book refused is no step, since it changed nothing, and nor is what the rules refused. What a committee wrongly refused is a thing left out (§5).

The **steps tree** is a binary Merkle tree of the leaves `(hash of the input, root after, clock, hash of the keys)`, padded with empty leaves to a power of two; only a private ledger has keys to show. A **claim** is `{ book, from, fromMs, to, throughMs, count, steps }`. Each end is a state with the time up to which it has everything: `fromMs` is the `throughMs` of the state it goes on from, and the watch refuses a post that says another. *All roots in it are those of the topic `book` with everything below it.* So what else changes on the log or in the rules doesn't show in a claim.

A step holds when all of this does:

* the book given hashes to `claim.book`, and the entry at home declares its module and those of the contracts;
* leaf `index` is in the tree and `index < count`; the state and clock before it are leaf `index − 1`'s, or `claim.from` and `claim.fromMs` for the first;
* the input is dated no earlier than the clock before it and no later than `claim.throughMs`, and the leaf's clock is its date;
* all that it was shown is rows of home's contracts, and each says at home now what the step says;
* the book accepts it there and arrives at the leaf's root. For the last step that is `claim.to`.

If every step of a claim holds, `claim.to` is reachable from `claim.from` by the book. So if it is not, some step does not hold, and asking about that one is asking what cannot be answered. That is the whole argument, and it is proved (`Claims.false_claim`, §11.1). A claim of no steps has to end where it began.

**A step shows no entry.** On a ledger that others check, everybody signs the deal itself, whoever enters it too ([Spec 03 §2.1](03-RESOURCES-AND-AUTHORITY.md)). So the book checks all signatures from the input and what it was given, and the watch needs to know nothing about how entries are written.

### 3.2 When the program changes

A claim is about the money book and names its module. The rules above the book are no part of a claim, so they can change in the middle of one. Which program a contract has stands in its topic, so the witness shows it. The book itself is hardly ever exchanged. §8.4 says what happens then.

## 4. What a quorum could lie about in a step's context

| Input | What binds it | What is left to a dishonest quorum |
|---|---|---|
| Who acts, and what they do | their signatures on the deal, checked by the run | nothing |
| The book: program and config | the hash the watch holds | nothing |
| Which program a contract has | its row in the state before the step | an exchange that the away ledger's rules announced, once the whole notice is over (§8.3) |
| What the rules handed down (`given`) | the book believes none of it (§8.2) | that they said no. Then there is no step, and it is a thing left out (§5) |
| Statements, keys | their own signatures and hashes | nothing |
| A row of home's state, such as a deposit | home looks at its own state: that contract says exactly that there now. The certificate alone is not enough | nothing. Not even home's own quorum can invent a deposit |
| Anything else about home (a balance, a row that isn't there, who took one, a proof without rows) | it counts as not so, since it changes, and home could not look it up later | nothing |
| The root and the time that a part of home names | nothing: home doesn't keep its old roots | any root and any time, beside true rows. So a contract on a checkable ledger must not decide about money by them |
| Something of a third ledger, of the away log's other domains, or on nobody's word | the step doesn't hold. Home sees no votes of those signers, and the name of a source is only what the poster wrote | nothing |
| Time | not before the step ahead of it, nor before the time up to which the state it goes on from has everything; and not after the new state's own time, which is not after home's | moving a transaction within those bounds: a row could be taken after its day, if a party to it helps. Who depends on time needs a margin of one posting interval |
| Which entry it was | nothing, and it makes no difference: ids follow from the deal | nothing. One that is entered twice counts once, by its `once` |
| Order | nothing | any order of transactions people signed (§5) |

**So a contract whose rows steps elsewhere rest on must leave them as they are.** A vault never changes or removes a deposit while the other ledger may still show a step that let it in; it removes one only when it is closed.

**A state that stood has everything that is dated up to its time.** So no step of a later claim is dated before that. The time of the last step is not enough as a bound: a committee could then have a state stand, and afterwards date a step back to before it, such as the exchange of a contract's program whose notice has to be over (§8.3). Nobody honest loses by it, since Chronolog's signed state says just that: nothing dated up to then is still to come.

## 5. Order, omission and the way out

A dispute shows that a state follows from *some* transactions its people signed, in *some* order. It cannot show that these were all, or the first.

* **What a quorum can still do:** leave a transaction out, delay it, order two conflicting ones as it likes, and give up its own signed state for another valid one made of other signed transactions.
* **So a payment away is as safe as the committee until a state holding it has stood at home.** After that nothing can replace it, since the next post has to start there. Two histories cannot both stand. For an amount one would not hand to the committee, wait for that.
* **Leaving someone's exit out** is answered by a **request**. Someone puts the signed away transaction on home (`request`, with all of it beside, so nobody can say they never saw it). Home's log takes that in only with the keys of all who signed it (Spec 11 §5), so a request can't name a signer who doesn't exist, and whoever has to show why it was refused always can. A post *made* `includeMs` or more after that can be asked about it, and must show that it is refused: the book, in the state that the post brings, says no to that transaction as of the state's own time. That the *rules* said no is no answer. That is so if the transaction was carried out, since a repeat is refused, and if it never was valid. So a poster never has to find where in history it happened. If the committee keeps leaving it out, none of its posts stand.
  * The committee must run the requests that are due against a state before signing it. Anyone can carry a request to the away log.
  * What counts is when the post was made at home, not a time the committee wrote. And a post's state may be at most `includeMs` old when it is posted.
* **For which transactions a request is a promise.** Only for those which nobody but their signers can make refusable: a payment or an exit from one's own account. If a transaction depends on something others can change, such as an order somebody else may take first, the committee can have it changed and then show truthfully that it is refused. So home takes a request only for what the book alone decides about, whenever it is entered: one with no time limits, that shows no row of another ledger, names no rules, tells them nothing, and takes nothing of an asset that somebody can freeze, which its id says (`watch:can_be_frozen`). Of the last the book would say yes and the rules no, so that *one* frozen person could close a vault for everybody. A vault that goes by a watch therefore takes no claims that can be frozen, and money that has to be stoppable is frozen at home ([13 §6.4](13-people.md)).
  * **Every request that home takes can be answered.** Either the transaction is carried out, or the book says no and home finds the same. So its shape is checked when it is made: its size, what each contract asked says that it uses, and the programs that the entry declares, which its hash covers. Else a poster could leave a program out and call the book's "no such program" a refusal.
  * **Home has every program that a request names,** or takes none. Otherwise nobody could show what became of it, and whoever asked would get the bond of each honest post and close the vault besides. The watch asks Chronolog's runner for a verdict on a step that uses no topic: of that any program there is says "none", without being run, and one that isn't there says nothing. Each costs a verdict (200,000 of fuel), at most eight, and whoever asks pays.
* **When no post stands any more**, for silence or for this, `stands` keeps the last tip, and anybody can close the vaults that go by it ([Spec 06 §2.2](06-COMPOSITION-AND-MINIMAL-CORE.md)). They pay by that state: every balance people hold in it, the exits in it, and deposits it had not let in. A post that stands meanwhile, with a state from after closing began, opens a vault again once that is shown.
* **How long a vault has to wait.** At least `includeMs + 2·(askMs + answerMs)` (`leastWait`), so that a state from after closing began can stand in time, even if all its steps are asked for first. Otherwise a living ledger could be closed. No program compares the two. Whoever opens a vault does, and whoever deposits.
* **Loss on the way out:** what happened away after the tip is undone. Claims that lie with contracts away cannot be taken out this way, but for those of an `account` ([06 §2.2](06-COMPOSITION-AND-MINIMAL-CORE.md)).

## 6. How each part of a vault works with posts

* **Opening.** The watch begins with its terms, the source among them, and a state to count from that everybody can work out, such as the ledger's first. Its `begin` runs once. Whoever deposits into a vault that goes by it checks the book, the first state and the times: it takes the founder's word for all of them.
* **Exits** are proven from the tip. The root says all that is in it, so it does not matter who signed the proof. An exit's row stays in the away state, so it is proven again from whatever tip there is.
* **Several posts at once** do not touch each other. Each has its own time and bond. The first to stand moves the tip. Others that went on from the old tip can no longer stand, and their posters take the bonds back.
* **A chain of posts.** A post may go on from the tip or from another post that is still there. It stands only when the tip came *from that very post*, by the transaction that made it. So whatever rests on a struck post falls with it, even if someone later posts the same state again and that one stands. The posts of a chain can all be made at once and then wait at the same time.
* **A post cannot rest on one that does not exist yet.** Otherwise it could wait out its time on an unknown state, which nobody can check, and stand as soon as that state does.
* **Other signers.** The watch's terms name a source of its own log (`source`, [Spec 06 §1](06-COMPOSITION-AND-MINIMAL-CORE.md)). It follows the steps by which the other log changes its signers, and stops at a stronger one unless it was set otherwise. A post is made under a state that this source vouches for at that moment.
* **Signers who lost their keys** can't sign a state for a new post. The way out is to close by the tip.
* **A late question** is refused: after `askMs` nothing can be asked.
* **Names.** Posts and questions are called by names that people choose. A question remembers the transaction that made its post, so another post under the same name is another post.

### 6.1 Who pays

A post puts up 2×`bond`, a question 2×`fee`, in the asset the terms name. `fee` can be far smaller: it pays for an answer, `bond` deters a lie.

| What happens | Post's 2×`bond` | Question's 2×`fee` |
|---|---|---|
| Answered in time | stays | `fee` to the poster, `fee` destroyed |
| Not answered, struck | `bond` to whoever asked, `bond` destroyed | back |
| The post stands, or is taken back | back | there is no open one |
| The post fell by another question | | back |

* **Half is destroyed,** so that nobody can play both sides for free: someone who asks their own false post, to be first with the strike, still loses `bond`.
* **Asking about a false step costs nothing,** since it cannot be answered, and brings `bond`. If several people asked, the one whose question strikes gets it, and the others get their own back. Every honest asker is ahead or even.
* **Asking for the data costs `fee`** when the poster does show it: that is the price of making someone publish.
* **Losing on purpose** gains nothing. A question ends only itself; everyone else's stand beside it.
* **A post with an open question can't be taken back.** Otherwise a liar who is caught would save the bond.
* **`bond` may be 0.** Then a dishonest poster can try for free, and the honest member has to ask each time.

### 6.2 A vault for money that somebody can freeze

An asset may name somebody who can freeze what others have of it ([Spec 13 §6](13-people.md)). If bonds and fees were paid in it, that person could stop everybody else from posting, asking and answering, and so let a false state of their own stand. So:

- A watch names its own asset for `bond` and `fee`, which need not be a vault's. Both are fixed numbers in it, and a client shows them before a deposit.
- A watch refuses to begin if anybody can freeze that asset, which its id says.
- Posting, asking, answering, striking and closing must all be payable without holding the asset that can be frozen. Otherwise its freezer is trusted with the whole vault, and a client has to say so.

What a freezer can still do is what the asset promises everybody: delay a payout to somebody whose account is frozen, and freeze the money after it has been paid. It cannot make a false state stand, or take what others hold.

## 7. Size and cost

**The bound.** On a checkable ledger a step may have a size of 512 KiB, its evidence and its input each. That is not measured but follows from the entry (§7.2). A larger one is refused by the away ledger's book itself (`bounds:exceeded`).

**What showing one costs.** Whoever is shown a step or a refusal has to run it. Chronolog's runner takes what the module may take at most out of the fuel of the ask that brings it, so an answer names some 250,000 units, and a home needs a `maxFuel` with room for that.

**A ledger that holds vaults cannot be checkable itself.** To run a step that rests on another verdict, somebody would need the evidence inside the evidence. The runner gives a judged program no verdicts, so in a checkable ledger there may be no vault that goes by a watch. One that goes by a committee can have only home on its other side, and once it went by some state and is closed it can't give back deposits, since that takes a row which isn't there, or a state on nobody's word: don't open one.

**An entry declares the modules it asks.** Chronolog lets an entry ask only programs that it names as its `content`, and orders it once they are there. Otherwise one entry about a module that nobody has would stop the log. So whoever shows a step declares the away ledger's book and the contracts that the step asks, and without that there is no verdict.

**What a step may be shown.** On a checkable ledger an entry can be shown rows of home that are a contract's state, and nothing else: those are what a watch at home can look up. The rules refuse all else before it is a step (`import:not_checkable`), so that no honest post has one that can't be shown. The watch checks the same by itself, since a dishonest quorum needn't ask its rules. Refused are:

- a part of any other ledger, of another domain of the same log (`self`, whatever that domain is called), or on nobody's word (`none`), also without rows;
- a part of home with no rows, with a row that isn't there or isn't a contract's, with a mark of who took a row (`taken`), or with a zero-knowledge proof (`zk`).

**What that costs.** On a checkable ledger nothing can go by a third ledger: no `claims` or vault for its money, and no `syncIdentity` of an agent whose identity is on a log of its own. §7.3 says how that could come back.

`conformance/work.test.ts` checks that no step takes more than it counts, and that each can be shown.

* **Keeping all replicas busy.** Each answer that makes home run something uses up a question, and someone who plays both sides loses `fee` for each. It counts like all else, for whoever enters it.
* **Asking more than home can answer.** Each answer has to be made within `answerMs`. Whoever has more different questions open at once than home takes in that time can have an honest post struck: they lose 2×`fee` for each that was answered, get the others back, and win `bond`. The vault loses nothing by it, but if it goes on, no state stands and the vault closes by its tip. So `fee` has to be more than nothing, and 2×`fee` for as many answers as home can take in `answerMs` far more than `bond`.
* **Data** has to fit in one transaction. Whoever posts a longer history splits it into a chain of posts.

### 7.1 What a step that is too large means

* A poster cannot show it, so a post with such a step falls when asked. An honest ledger never has one, since it refused it.
* A *request* for a transaction that is too large counts as refused. If it did not, someone could request one that no honest ledger can take, and every honest post would fall. One that is requested has at most 64 KiB, and the book's own refusal of one that is too large can be shown like any other: it needs nothing of the state.
* The same holds for every other reason, whatever its code. Evidence that leaves something out, is of another state or of another ledger shows nothing: the state's root binds the topics, and their roots bind the rows.
* The refusal can be shown like any other. Its witness has what was read until then.

### 7.2 The size of a step

**What it must not depend on.** Somebody asks at home for their exit, and the committee fills the tree around the rows it will touch. If the size were what the step really reads, the exit could be pushed over the bound. Every state would truthfully refuse it, and the money would be stuck.

**The rule.** So a step counts as what it could need at most, whatever others keep beside its rows, and that follows from two numbers that every entry has:

```text
evidence <= 9,300 for each topic the entry names, and the book's own + 80 for each unit of fuel that the book and the contracts may take
```

* **A topic:** 9,300 is the way to it among all topics, crowded at each of 256 levels, with its name, its root before and after, and the key of its own top.
* **A unit of fuel:** Chronolog's runner takes 125 instructions for each byte of evidence that a read or a write could need, on every ledger alike. So 10,000 instructions cover at most 80 bytes. A contract that reads much pays for it, and can't make a step that is cheap and yet too large to be shown.

Whether it fits is checked before anything of the state is looked at. It depends on nothing but the entry, **so nobody but its author decides whether a request fits.** The ledger keeps no count of rows of its own.

**Proved in Lean** (`StepSize.lean`, `Bounds.lean`), over the state tree that is there: evidence for so many topics and so many bytes of rows is at most that sum (`step_evidence_covers`), and what a checkable ledger accepts is within 512 KiB (`accepted_step_evidence_within_cap`). That the runner's price covers every byte of what a judge needs is Chronolog's, and tested there. `conformance/size-parity.test.ts` has Lean and Rust refuse each scenario at the same byte.

**What fits.** A plain payment names four topics and may take some 2,000 units, about 200 KB. Three times as much still fits. One that asks an account of several fits as well, one that asks many contracts doesn't: a checkable ledger is for payments, exits and a contract or two in an entry.

### 7.3 Rows of a third ledger, with their proof

*Designed, not built.* A third ledger's row could count again if home sees what Chronolog saw: that ledger's signatures, under a pin that home's own watch has.

1. **The pin is the watch's.** Its terms get `sources`: for each name, the log and domain, the signers it starts from (the hash of an authority step), how many of them it takes, and how old a state may be. They never change, like all its terms, and whoever deposits checks them. Neither the away ledger's settings nor the evidence can name or change one.
2. **The step names the proof.** `StepInput` holds for each such part the hash of its proof: the signed root, the steps by which the signers changed since the pin, and the way to each row. The proof itself lies in the evidence, and *Data* has to show it too, or a watcher can't tell whether the step holds.
3. **Chronolog checks it.** The watch asks a new word of the runner, with pin, part, proof and the step's `atMs`. It gives yes only if root, time and every row, also one that isn't there, follow from the proof. The ledger writes no signature check of its own. A missing or a malformed proof, and signers who changed by a stronger step, are no answer.
4. **The away rules allow just the same.** `Home` in their config gets the same pins, and an entry needs its proof within the size of a step (§7.2), where each ML-DSA-65 signature is 3.3 KB. Else honest posts could be struck. If the away ledger sets a source otherwise, its entries are refused.
5. **A part on nobody's word** needs only the ways to its rows under its root, since the contract compares the root itself.

What is then left is what §4 once claimed: whatever the third ledger's own signers could do anyway.

## 8. The money book: what a vault checks, and what may change without it

> **Decided by the owner on 2026-12-27, and built:** rules, book and contracts are programs of their own, and a watch goes by the book alone. *Not there yet:* a review by somebody else ([28 §3](28-WHAT-IS-LEFT-TO-BUILD.md)). It replaces a design in which a vault followed any change of all rules, with a reader module for each release, eight checks on every step and a conversion in pieces. Even that would have left out all money in contracts, and accounts of several devices or people are contracts.

### 8.1 Three layers

| Layer | What it does | How often it changes |
|---|---|---|
| **The rules,** on top | who may enter what, which programs are let in, freezing | whenever the ledger decides |
| **The book,** below them | balances, supplies, definitions, the marks of `once`. That nothing is made or lost, that everybody gets what was wanted for them, and that nothing leaves an account without its own word | hardly ever |
| **Contracts,** below the book | each a topic with its own program and state ([04 §6](04-PROGRAMS.md)) | not at all, unless the rules give somebody that right ([04 §6](04-PROGRAMS.md)) |

An entry goes down and up again once: rules, book, contracts, book, rules. All of it counts or none.

- **The rules can say no. They can move nothing.**
- **The book asks the contracts and hears them.** What a contract is told of a deal comes from the book. If it came from the rules, new rules could show a contract a payment that never was, and it would pay out for it.
- **The book believes two things only:** a signature of the entry, for what belongs to that key, and a message of a contract, for what is in that contract's own account.

### 8.2 What home runs

Home runs the book and the contracts that the entry asks, each from the witness, and nothing of the rules. A step holds if the book, with what the contracts said, arrives at the root that the claim names.

So these hold **whatever the rules are, and whoever wrote them:**

1. Exits, and what is left in balances and contracts, never come to more of the vault's claim than the deposits taken.
2. Whoever signed nothing, and gave no contract a say, has afterwards what they had before.
3. Whoever signed loses at most what they signed, and it reaches whom they named.
4. What was signed takes effect at most once.
5. What lies in a contract leaves it only by that contract's own program, and another program is in its place only after it stood announced in the state for the whole notice.

They are to be theorems about the book, with the rules as an unknown that may answer anything. §8.5 says which there are.

### 8.3 Attacks, and what stands against each

| Attack | What stands against it |
|---|---|
| New rules pay somebody else's money to a thief | They have no message for it |
| They tell a contract of a deal that isn't so | Contracts are asked by the book alone |
| They put another program into a contract, or write in its state | Each state has one author. Which program a topic has stands in the state, and so does one that is to take its place, with its time. Home takes a step for false if the exchange wasn't announced long enough. The notice for what is below the book has to be at least `leastNotice`, which is `2·(leastWait + patienceMs)`: see below |
| The committee carries out an entry that the rules refused | It harms nobody who didn't sign it. What the rules protect is the away ledger's own order, and home doesn't vouch for that |
| It leaves out that a contract was asked, or what it said | The entry names whom it asks, and the book does not go through without each answer |
| It brings one entry twice, or one meant for another ledger | The mark of `once`, and the log and domain in what was signed |
| **The members vote for another book,** or for rules that need no notice and then for another book | Home runs the book that the vault's terms name, by its hash, and takes no state under another. So the members have full control over their ledger, and none over money that lies in another log. Chronolog's runner holds the notice, so new rules can't shorten it for what is below them |
| They announce it and show nobody the state, or ask a price for it | An announcement counts at home only once the state it was made in was posted with its data, that of the contracts too, and no question about it is open. If the data is not shown, posts fall, and the vault closes by the last state that everybody could have |
| It dates an entry to its liking | As in §4: within the bounds of the step before and the state's own time |
| **New rules let nobody leave** | *An exit is asked for at home, and the book alone decides about it.* A post has to carry it out or show that the **book** refuses it. That the rules said no is no answer |
| A step is made too large to be shown | The size rule (§7.2) goes by the entry alone |
| It dates an exchange back, to before the state that stood | No step is dated before the time up to which the state ahead of it has everything (§4) |
| A program that a contract would never have let in is put below it | What a contract demands of those below it has to be checked where home sees it. A contract checks that itself, in its own program, which home runs too. Laws of Chronolog's for this: [17 §13](17-LAWS.md) |

**How long the notice has to be.** People need to see an announcement, ask for their exit, and if nothing stands close the vault, all before the exchange holds. Whoever signs over there can keep the announcement back behind a state from before it, and gain as much again with a post made just before the request is due. So people need the way out twice, and `patienceMs` each time: how long they wait while nothing stands. `askMs + includeMs`, which stood here before, is too short, and the model shows how everything is taken then (`BookAlone-soon`). *No program compares these,* as with `leastWait`: whoever opens a vault does, and whoever deposits. The notice stands in the book's config, which the watch pins. **The default of four days is enough for no watch whose questions take a day or more.**

**The model** is `formal/tla/BookAlone.tla`: rules that answer anything, signers who all work together against one person, data they keep back, and a program they exchange. What they can't do is rob her, keep her from leaving in time, be paid more than was theirs, or close the vault with a request that nobody can answer. Eight configurations each leave out one rule or shorten the notice, and each fails.

### 8.4 What follows

- **A change of the rules never reaches a vault.** No notice, no conversion, no reader, and nothing for anybody to do. `LedgerSession.propose` and `endorse` refuse only what exchanges the *book* or its config (`VAULT_WOULD_CLOSE`), unless the caller passes `closesVault`.
- **A change of the book** is rare, and a vault doesn't follow it by itself. The new book stands beside the old one, and people move over by an exit and a deposit whenever they like, or the vault's own terms name the new module after a notice of at least `leastNotice` (§8.3). The tables of a book are never converted under a vault.
- **"Take me out before the rules change"** is no longer needed for safety. Whoever wants it can still give a contract that right.
- **Money in contracts is under the same protection as all other,** as far as the contract's own program goes. A client no longer has to warn of it, but it still has to say when a contract is one that nobody has proved anything about.
- **What is left as a risk:** a fault in the book, or in a contract. The book is small, runs in Rust, is written once more in Lean from this page, and is where proofs are worth most.
- **A member put out of the log** by the voters can still ask for their exit at home, and another member can carry it.
- **Home keeps the book's module** as content of its log for as long as a watch names it ([12 §8](12-CHANGING-THE-PROGRAM.md)). If it did not, posts would fall when asked, and the vaults would close by their tips.

### 8.5 What is there

- **The book** is a module of its own (`crates/book`) at the topic `book`, and it knows nothing of the rules but the hash of what they are told. It checks by itself who signed, for which ledger and which time, and that it is new (`signed.rs`).
- **The rules** (`crates/rules`) hand it the signatures, what is announced for programs below it, and which freezes it is to look at. It believes none of that.
- **Proved in Lean** (`Book.lean`, `BookSound.lean`), where `strike` is all that home runs:

  | Of §8.2 | Theorem |
  |---|---|
  | Rules that say anything leave the book as it was or as it comes to by itself | `rules_only_refuse` |
  | Home comes to the book of the state after without anything of the rules | `by_the_book` |
  | 1 | `run_conservation` |
  | 2 | `untouched_balance`, `gives_by_leave` |
  | 3 | `Window.never_more_than_shown` |
  | 4 | `carried_out_once`, `once_until` |
  | 5 | `untouched_balance` for a contract that nobody asked, `balance_falls_by_leave` for one that was asked. That another program is in its place only after the notice is Chronolog's runner's, and in its models (`ProgramNotice`) |

- **The Rust that strikes a deal's takes** is proved to reckon as Lean does (`crates/book/strike`, [Spec 03 §6.2](03-RESOURCES-AND-AUTHORITY.md)).
- **What each layer costs,** and how large a payment is now, is in [COSTS.md](COSTS.md).

## 9. Privacy

* **Without a dispute,** home sees roots, times, the number of steps, exits, and requests someone chose to make. Nothing else.
* **A step's answer** shows that whole transaction: who signed, what moved, to whom. Its witness also shows the rows it touched and, for their neighbours in the tree, account ids and hashes of values. A balance is easy to guess from its hash. Account ids should therefore be random and different on each ledger.
* **Putting a member out** gives a private ledger a new state key for what is written once the group's next key is in use, and leaves its root as it is. Since the root then depends on that key, it is in use only after a quorum of those who sign roots has said that they hold it. Otherwise one member could start a key, give it to nobody, and stop the ledger. Each place keeps the key it was last written under. If everything were blinded anew instead, the root would change without a transaction. Home could not tell that from a false step without being shown the whole ledger, so removing one member would close the vault for everybody. A former member can still test guesses at what they already saw, and at nothing written since. *Built and proved in Chronolog (`private_verdict`).*
* **Who has an account.** With the state tree a neighbour is no longer an id but the hash of its key, and in a private ledger its value stands under a blind. That hides `marks` and contract state rows whose keys nobody can guess. It does not hide `balances`: the key is an asset inside `book/account/<id>`, so whoever is shown a step that opens an account, and knows both, can test whether a neighbour is that person's balance in that asset. The same goes for `definitions`, `supply` and `program` rows, which say less. No blind helps against it, since the place itself is the hash. Only ids that nobody outside knows do.
* **All steps** shows everything since the state the post starts from.
* **Who may cause that.** The terms may name a `gate`: a key or an account whose word every question needs. The members of a private ledger can share a key, for example derived from the one their log is encrypted with. A member who forces a disclosure could have published the same things themselves. The gate itself never changes, since a member who could replace it could lock out the honest one. If it is a shared key, somebody who left can still ask, at the price of the fees.
* With no gate, anyone with the fees can ask. That suits a public away ledger.

## 10. Who watches

A watcher needs the away tables at the tip, the steps since, a word for the gate if there is one, and the sum for a question. For each post it compares the root with its own at that time:

1. **The same:** nothing to do, whatever the claim says.
2. **Steps it does not have:** ask for the data.
3. **A step that does not follow:** ask about that one (`firstFalseStep` finds its number), and strike the post when its time is up.

Someone must do this at least once every `askMs`. The strike has no deadline, since an open question keeps the post from standing. Asking and striking can be done by different people. `History` (`packages/ledger-program/src/world.ts`) keeps the states and steps, makes claims, and makes the answers. A watcher who lacks nodes of its own is told so and does not take that for a false step.

**A host that does not read the ledger,** such as Namlu, can watch home for its users, which is where everything happens. A member's device leaves it the roots it has checked, and a signed question for the case that a post brings another one. The host then tells the member. What it cannot do blind is tell a false state from one the member's device has not seen yet. With the group's consent, a watcher that holds the ledger's key does the whole job.

## 11. What a vault then guarantees, and what it rests on

> **If someone watches, a vault pays out only what the away ledger's own money book produced:** exits and balances in states reachable from its first by steps that book accepts, and deposits that no such state had let in.

**What it rests on, plainly.** Whenever a post claims something false, one person must ask, within `askMs` after its time began, about a step of it that nobody can show. A post's time begins when it is made, and once more when all its steps are shown. If that fails once, for one false post, everything in the vault can be taken, just as from one that believes a committee. No proof and no bond replaces that person. A group that cannot name who it is has a signed vault with a delay.

Striking is no longer a duty with a deadline: an open question is enough to keep a post from standing for ever.

**Also assumed**

1. *Home works:* its replicas run the program as written, and its order becomes final. **Whoever decides home's finality can keep a question out,** and is trusted for that. An entry that arrives late with an earlier time still counts as long as home's cut is open, so `askMs` and `answerMs` must be far longer than home's slack and than people are offline.
2. Nobody finds a collision of SHA-256 or BLAKE3, and ML-DSA-65 signatures are not forged.
3. The depositors checked the first state, the book and the times.

**Not assumed:** anything of the away committee; that posters or other askers are honest; that home's committee signs only true states about deposits.

**Not guaranteed:** that a payment away is not dropped before a state with it stood (§5); and that posts are made. Without posts the vault closes by its tip.

**All of this is about one money book** (§8), which the rules around it can't touch.

### 11.1 Proved

About what a claim is (`Claims.lean`), for any book, and with two things of one hash as the only other way out:

| Theorem | Says |
|---|---|
| `true_end` | If each step of a claim can be shown, the book does come to its end, by steps dated from the claim's beginning on and not after its time |
| `false_claim` | A claim with a false end has a step that nobody can show |

About the Rust that decides (`dispute`, `proof/DisputeProof.lean`), for whatever happens to a post and its questions, in whatever order and at whatever times:

| Theorem | Says |
|---|---|
| `never_stands` | A post about which somebody asked something that can't be answered never stands |
| `time_to_ask` | Until `askMs` have gone by, anybody can still ask |
| `answer_or_strike` | An open question can be answered or can strike at each moment, and never both |
| `always_kept` | What was put up is there to the last coin, and the post counts its open questions rightly |

About the kernel (Lean's model, whatever programs there are): a contract's state changes only by its program's word ([Spec 03 §6](03-RESOURCES-AND-AUTHORITY.md)). About vaults: [Spec 06 §2.4](06-COMPOSITION-AND-MINIMAL-CORE.md).

**Not proved:**

* That the program around `dispute` reads and writes the right rows, and pays whom `shares` names. `watch.test.ts` tests it, and Lean's kernel comes to the same on each step.
* That the watch checks what is shown to it as §3 says, which `Claims.lean` states rule by rule. It is part of its program, and `judge-parity.test.ts` and `watch.test.ts` test it with real steps, each changed in one place.
* Anything about whoever watches.

### 11.2 When two things happen in one entry

There used to be a table of all pairs, since each object had a guard that judged alone and could rely on another by mistake. Two attacks came from that (rows 29 and 30 below). Now one program is asked once in an entry, with one wish. So two things about one watch can't happen in one entry at all, and the table is gone with what it was for. What is left is between contracts: a watch and a vault that reads it in the same entry are shown the state from before it, both.

## 12. Attacks considered, and who found them

*Design*: thought of when this was designed, 1–11 by the lead and 12–16 by the author. *Review*: found by the lead's review in the first version of the code; each has a test. *Audit*: found by the author's own search afterwards for the same kind of error, through the judge, the kernel's catches, and all pairs of the guards there were then.

| # | Attack | What stops it | Found by |
|---|---|---|---|
| 1 | Sign a root, withhold the steps | *Data* must be answered or the post falls. After it is, everyone has another whole round | Design |
| 2 | Invent a role, a config, a time | §4: rules by hash, and no roles in them; time bounded on both sides | Design |
| 3 | Leave out or reorder | Trusted until a state stood (§5). An omitted transaction can be forced by a request | Design |
| 4 | Another genesis, another kernel | Genesis root and rules are in the vault; a kernel home does not have shows nothing (§8) | Design |
| 5 | A step too large to check | The poster cannot show it and loses. Honest ledgers refuse such steps (§7) | Design |
| 6 | Dispute one's own false post and lose | Ends that question only. Others run beside it, and half of what was put up is destroyed (§6.1) | Design |
| 7 | Backdate a move, or arrive late | An answer is accepted only before its time is up and a strike only after, so no two moves race. The times are far above the slack | Design |
| 8 | Stall with cheap questions | A post's time does not depend on them, but for one more round after *Data* | Design |
| 9 | Crash or split home's replicas with a bad witness | "Not found", the same on every replica (§3) | Design |
| 10 | Use a state that later falls | Nothing is paid but from the tip. A chain falls with the post it rests on | Design |
| 11 | A false row of another ledger inside a step | Home looks up its own rows itself, and a step that was shown anything else doesn't hold (§7). Until January 2027 the watch passed over such parts, so that a dishonest quorum away could invent a third ledger's row and empty contracts | Design, Audit |
| 12 | Win the race for a post, so that no question gets in | There is nothing to win: entries about one watch come one after another, and none fails because another was first | Design |
| 13 | Post on a state nobody knows yet, and let the time run out first | The post it rests on must exist already | Design |
| 14 | Date a state just before a request was due, for ever | A request is due by the time the *post* was made at home, and a posted state is at most `includeMs` old | Design, Review |
| 15 | Kill an honest post by using it up with something else | A post goes only by standing, by a strike, or by its poster's word while no question is open | Design |
| 16 | Keep starting to close, so that no deposit gets in | A vault takes deposits until it is closed, and any later state that stood opens it again | Design |
| 17 | Sign that a step holds instead of showing it | Nothing that anybody signs is evidence. The watch runs what it is shown | Review |
| 18 | Answer *Omitted* with a witness that cannot be read | Only a refusal by the book itself, or by a contract it asked, is one | Review |
| 19 | Pass off a row home once had as one that says something else | Home looks at what stands there now, and vaults leave deposits as they are | Review |
| 20 | Sign a state long after its last step, so that later steps count as too early | The claim carries the clock of its steps | Review |
| 21 | Fill the leaves a step touches, so that home runs for a quarter of a minute | The bound counts bytes and not rows (§7) | Review |
| 22 | Have the log's authority give out roles that nobody expects | The book knows no roles | Review |
| 23 | Strike one's own false post first, and lose nothing | Half of the bond is destroyed | Review |
| 24 | Strike a post and let it go on as another | A post is a row, and a strike removes it | Audit |
| 25 | Make a watcher take its own missing nodes for a false step, so that it asks in vain | `firstFalseStep` tells the two apart | Audit |
| 26 | Hide a fault of the host behind "not in that state" | Chronolog checks the way to a row before the program runs, and a fault of the host is thrown on | Audit |
| 27 | Fill the tree around somebody's rows, so that their request is too large | A step counts as what it could take at most, so neighbours do not count (§7.2) | Audit |
| 28 | Have the voters change the rules, so that everyone's money can only leave by an old state | The vault notices nothing of the rules, and nobody changes the book unawares (§8.4) | Audit |
| 28a | Have the voters change the rules, so that they pay the vault out to them | Rules can say no and move nothing: home runs the book and the contracts, never the rules (§8.2) | Design |
| 29 | Post a false state, and use the post up, by showing its (false) steps or by striking it oneself, in the very transition in which the vault goes by it, long before its time | One wish in an entry, and one place that decides whether a post stands (`stands`). Before, two guards each relied on the other | Review |
| 30 | Count what is lost by one contract as one's own deposit into another | What is lost is destroyed and goes to nobody. A vault counts a deposit by what its program said it must get | Audit |
| 31 | Request a transaction so large that it can be asked for and its refusal can't be shown. No honest post could answer, so each would be struck, for its bond | A request has at most 64 KiB, and showing a refusal needs only it and a witness within the bound (§7.1) | Review |
| 32 | Ask more different questions than home can answer in `answerMs` | Only the price: §7 says what `fee` has to be | Review |
| 33 | Hand over to a committee of one's own: as an administrator of the other log, as a single member, or as half of the committee | The source follows only steps that the other log's own signers made, and stops at a stronger one (§6). Whom home goes by takes home's voters, not its owner alone | Review |
| 34 | Use a post's name again, so that a question about the old one strikes the new | A question remembers which transaction made its post | Design |
| 35 | Close a vault while the other ledger lives, since its next state can't stand in time | The vault waits at least `leastWait` (§5) | Design |
| 36 | Request what nobody can show the outcome of: an exit under a name already used, a use or a name that the runner can't read, a list too long for it. Every later post falls, and the vault closes for all | The watch hears each answer the runner gives, and takes only requests that the book can read and bound, and whose programs home has. `watch.test.ts` goes through 35 odd ones | Review |
| 37 | Answer a request with a refusal that came about because the answer left out a program | The programs are under the request's hash | Review |
| 38 | Have a state stand, then date an exchange of a program back to before it | `fromMs` is the time of the state before, not of its last step | Review |
| 39 | Ask for an exit of frozen claims, which the book lets go and the rules don't | Home takes no such request, and a vault with a watch no such claims | Review |
