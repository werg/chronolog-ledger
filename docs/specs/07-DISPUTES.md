# 07 — Disputes: a Vault That Need Not Trust the Other Ledger's Committee

**Status:** Built. What decides whether a post stands is proved about the Rust that runs (§11). **A vault that goes by a watch must not hold real money** before somebody outside this project has reviewed all this, and before the money book is a program of its own with the five sentences of §8.2 proved about it.
**Central question:** *A vault holds one ledger's money for use on another. How can it pay only what the other ledger's own rules produced, even if everyone who signs for that ledger lies?*

> **Owns** `LedgerRules`, `StepInput`, the steps tree, `Claim` and `Finding` (`crates/ledger/src/findings.rs`, `packages/core/src/findings.ts`), how a ledger runs another's rules (`judge.rs`, `size.rs`), and the contract `watch` with its base `dispute` (`crates/contracts`; `packages/kit/src/watch.ts`).

*Home* is the ledger that issues the money and holds the vault. *Away* is the ledger (an L2) where claims on it are used.

---

## 1. Whose word a vault takes

A vault ([Spec 06 §2](06-COMPOSITION-AND-MINIMAL-CORE.md)) goes by the word of the other ledger's signers (a source), or by that of a thing on its own ledger: a **watch**. That is the only difference between the two, so there is one kind of vault.

| | A committee | A watch |
|---|---|---|
| An exit is paid | as soon as a state holding it is signed | once a state holding it has *stood*: for `askMs` nobody asked about it, or everybody got an answer |
| A dishonest quorum away can | take everything in the vault | delay, reorder and leave out. It cannot take money its rules did not give it |
| What it rests on | honest signers | one person who looks at home at least once every `askMs`, and acts |
| What it shows at home | exits | exits, and each transaction someone asks about |

**Take a committee** when everyone who puts money in would also hand that sum to the signers: friends, a club, one firm's own ledgers. It pays within seconds, and nobody has to watch.

**Take a watch** in every other case, and when nobody can say who will be signing in a year.

What a vault goes by never changes, and a wallet says which it is before a deposit. Many vaults can go by one watch.

## 2. How it works

1. **Post.** Anyone may bring to home a state that the away committee signed, together with a *claim*: "these `count` steps, committed to by this tree, lead from that earlier state to this one". The post puts up a bond.
2. **Ask.** For `askMs` the post can be asked, against a smaller sum:
   * *Step `i`*: show that step `i` follows the rules.
   * *Data*: show all the steps.
   * *Omitted*: show what became of a request made at home long enough ago (§5).
3. **Answer.** Whoever can answers within `answerMs`. An answer is something home finds out itself by running the ledger's rules (§3), never somebody's word. It ends that question and no other.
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

## 3. Findings: what home establishes itself

A **finding** is a statement (Spec 03) that nobody signed. The kernel accepts a signed statement for its signatures. It accepts one without signers only if its type is `chronolog-ledger/finding/v1`, and then only if, on evidence the entry carries, it finds it true (`finding:not_found`). A statement of that type that somebody did sign is refused (`finding:mismatch`). A program sees a finding among the `statements`, with no signers.

| Finding | Says | Evidence |
|---|---|---|
| `Step {claim, index}` | step `index` of the claim follows its rules, from the state after the step before to the state the claim says comes after it | the two leaves and their paths, the step's input, a witness |
| `Data {claim}` | the transaction carries all the claim's steps | every step's input, and the state and clock after it |
| `Refused {rules, root, atMs, input}` | by those rules, that state refuses that transaction at that time | the transaction, a witness |
| `Carried {input}` | the transaction carries the one with that hash, which has no time limits and takes at most 512 KiB | the transaction |

This is the line between *what* is shown and *how*. The watch asks for the finding; the kernel decides what convinces it. A validity proof can later become other evidence for the same findings. The watch and the vaults would not change, nor the money in them.

* **The away ledger's own program judges.** `Step` and `Refused` hand the module that the claim's rules name, by its hash, the witness and the transaction, and it answers with an outcome and the roots after it ([11](11-BATCH-PROGRAMS.md), `judge`). Home doesn't need to know what the away ledger's transactions look like, but for the rows of home that they bring.
* **Last of all.** Findings are checked after everything else has accepted, so an entry refused for another reason costs no replica a run.
* **What a shown step rests on at home.** If the step brings a row of home's state, such as a deposit, home looks up whether that is so. The places it looks are among the topics of the transaction that brings the evidence, though it doesn't name them itself: they follow from the evidence, and so from the payload alone. Whoever orders transactions sees them there like all others.
* **No finding inside a finding.** A step whose own transaction rests on one cannot be shown. A checkable ledger refuses such transactions itself.
* **No answer is no finding, for either side.** A step that home could not run to its end shows nothing: neither that it holds, nor that its poster lied, nor that a transaction was refused ([Spec 12 §8](12-CHANGING-THE-PROGRAM.md)). What then counts is only who had to show something in time.
* **Default: not found.** Whatever is missing, malformed, too large or unknown shows nothing, on every replica alike: not that a step holds, and not that a transaction was refused either. Only the kernel's own refusal is a refusal. The witness is never looked up in a replica's own store, where some would have a node and others not. An error that is the host's own fault, and not the sender's, is thrown on and never taken for an answer.

### 3.1 Rules, steps, claims

`LedgerRules` is everything about the away ledger that decides what a transaction does there, apart from the transaction and the state:

```ts
interface LedgerRules {
  logId: Bytes32; domainId: string   // the ledger
  module: Bytes32                    // the content hash of its program
  config: Uint8Array                 // as its binding has it: most fuel, who may add programs, and home (Spec 05 §5)
}
```

A watch holds its hash, `SHA-256("chronolog-ledger/rules/v1" || CBOR(LedgerRules))`. The config of such a ledger has `checkable: { home }`, and a `maxFuel` of at most 200,000. The rules know no roles and nothing else of the log, so there is nothing more to say.

A **step** is an accepted transaction: its input (the transaction, the time that counted for it, and the entry of the log that brought it, §3.1.1), the root after it, and the *clock*: its time. Time never goes back from one step to the next. Refused transactions are not steps, since they change nothing. What a committee wrongly refused is a thing left out (§5).

The **steps tree** is a binary Merkle tree of the leaves `(hash of the input, root after, clock)`, padded with empty leaves to a power of two. A **claim** is `{ rules, from, fromMs, to, toMs, throughMs, count, steps }`; `fromMs` and `toMs` are the clocks at either end.

`Step` holds when all of this does:

* the rules given hash to `claim.rules`, and home has the module they name;
* leaf `index` is in the tree and `index < count`; the state and clock before it are leaf `index − 1`'s, or `claim.from` and `claim.fromMs` for the first;
* the input is dated no earlier than the clock before it and no later than `claim.throughMs`, and the leaf's clock is its date;
* the module accepts it there and arrives at the leaf's root. For the last step that is `claim.to`, and its clock `claim.toMs`.

If every step of a claim holds, `claim.to` is reachable from `claim.from` by the rules. So if it is not, some step does not hold, and asking about that one is asking what cannot be answered. That is the whole argument.

#### 3.1.1 A step shows its entry

A step says of its entry only what cannot be told from the rules and the transaction: the date its author gave it, the author's id, the topic, name and fuel limit of the command, the salts and digests that lead from the command and from the approval to the entry's root, and the signature with its place among those signed together (`ShownEntry`, `packages/core/src/findings.ts`).

**Nothing of it is taken at its word.** The kernel writes down what the entry must have said, hashes that in Chronolog's format (its `docs/ENTRY_FORMAT.md`), and asks whether the author's signature is on the result (`crates/ledger/src/entry.rs`). So these hold, or it is no step:

* The author signed an entry of this log and domain, with this date, and its first command brought this transaction.
* The author agreed to that command, and to no other in the entry.
* Its topic is one that the transaction runs in.

From this the kernel has the entry's id, by which the effects are named, and its author, whose signature on the entry is the one on the transaction (Spec 03 §2.1).

An entry under a pseudonym holds another, which its author signed. Programs go by the one inside, so that is the one a step shows, and the one around it is left out. `conformance/entry-seals.test.ts` checks all this against Chronolog's vectors.

The evidence beside a transaction is no part of a step. An entry that carried some has another input than the step says, so in a checkable ledger no transaction may bring any.

### 3.2 When the program changes

A claim is about the money book (§8) and names its module. The rules above the book are no part of a claim, so they can change in the middle of one. The book itself is hardly ever exchanged. §8.4 says what happens then.

## 4. What a quorum could lie about in a step's context

| Input | What binds it | What is left to a dishonest quorum |
|---|---|---|
| Who acts, and what they do | the signatures in the intent and the author's on the entry, checked by the run (§3.1.1) | nothing |
| Rules: program, fuel, who may add programs | the rules the watch holds | nothing |
| Roles | the rules know none | nothing |
| Statements, keys | their own signatures and hashes | nothing |
| A row of home's state, such as a deposit | home looks at its own state: that thing says exactly that there now. The certificate alone is not enough | nothing. Not even home's own quorum can invent a deposit |
| Anything else about home (a balance, a row that isn't there) | it counts as not so, since it changes, and home could not look it up later | nothing |
| Something of a third ledger | the votes of that ledger's signers, and the source that the away ledger set for it | whatever those signers could do anyway |
| Time | not before the step ahead of it, and not after the state's own time, which is not after home's | moving a transaction within those bounds: a row could be taken after its day, if a party to it helps. Who depends on time needs a margin of one posting interval |
| The entry: its id, its author and date | the author's signature on it (§3.1.1) | nothing. Whoever signs one transaction into two entries has two, of which the state takes one |
| Order | nothing | any order of transactions people signed (§5) |

**So a thing whose rows steps elsewhere rest on must leave them as they are.** A vault never changes or removes a deposit while the other ledger may still show a step that let it in; it removes one only when it is closed.

The clock counts the steps and not the state's own time, because a committee can sign a state long after its last step. Counting from there would shut out what people did meanwhile.

## 5. Order, omission and the way out

A dispute shows that a state follows from *some* transactions its people signed, in *some* order. It cannot show that these were all, or the first.

* **What a quorum can still do:** leave a transaction out, delay it, order two conflicting ones as it likes, and give up its own signed state for another valid one made of other signed transactions.
* **So a payment away is as safe as the committee until a state holding it has stood at home.** After that nothing can replace it, since the next post has to start there. Two histories cannot both stand. For an amount one would not hand to the committee, wait for that.
* **Leaving someone's exit out** is answered by a **request**. Someone puts the signed away transaction on home (`request`, with the finding `Carried`, so nobody can say they never saw it). Home's log takes that in only with the keys of all who signed it (Spec 11 §5), so a request can't name a signer who doesn't exist, and whoever has to show why it was refused always can. A post *made* `includeMs` or more after that can be asked about it, and must show `Refused`: the state it brings would refuse that transaction as of the state's own time. That is so if the transaction was carried out, since a repeat is refused, and if it never was valid. So a poster never has to find where in history it happened. If the committee keeps leaving it out, none of its posts stand.
  * The committee must run the requests that are due against a state before signing it. Anyone can carry a request to the away log.
  * What counts is when the post was made at home, not a time the committee wrote. And a post's state may be at most `includeMs` old when it is posted.
* **For which transactions a request is a promise.** Only for those which nobody but their signers can make refusable: a payment or an exit from one's own account. If a transaction depends on something others can change, such as an order somebody else may take first, the committee can have it changed and then show `Refused` truthfully. And it must have no time limits: `Carried` refuses one that has them, since waiting would make it void. The one gap in this promise is §7.2.
* **When no post stands any more**, for silence or for this, `stands` keeps the last tip, and anybody can close the vaults that go by it ([Spec 06 §2.2](06-COMPOSITION-AND-MINIMAL-CORE.md)). They pay by that state: every balance people hold in it, the exits in it, and deposits it had not let in. A post that stands meanwhile, with a state from after closing began, opens a vault again once that is shown.
* **How long a vault has to wait.** At least `includeMs + 2·(askMs + answerMs)` (`leastWait`), so that a state from after closing began can stand in time, even if all its steps are asked for first. Otherwise a living ledger could be closed. No program compares the two. Whoever opens a vault does, and whoever deposits.
* **Loss on the way out:** what happened away after the tip is undone. Claims that lie with things away cannot be taken out this way, but for those of an `account`.

## 6. How each part of a vault works with posts

* **Opening.** The watch begins with its terms, the source among them, and a state to count from that everybody can work out, such as the ledger's first. Its `begin` runs once. Whoever deposits into a vault that goes by it checks the rules, the first state and the times: it takes the founder's word for all of them.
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

**The bound.** On a checkable ledger a step may have a size of 512 KiB. Its size is counted by the rule of §7.2 and not measured. A larger one is refused (`bounds:not_checkable`), on the away ledger and in the run at home alike. It may count at most 200,000 fuel in all ([Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md)).

**What showing one costs.** Whoever is shown a step or a refusal has to run it, and home can't count a transaction whose form it need not know. So each costs 200,000 fuel, the most it can take, and Chronolog's runner takes the whole of it for a verdict (`judgeFuel`). A home needs a `maxFuel` with room for that and for the evidence itself.

**A ledger that holds vaults cannot be checkable itself.** To run a step that rests on a finding, somebody else would need the evidence inside the evidence. So a checkable ledger takes no evidence at all, and there are no vaults inside vaults: a checkable ledger may have a vault that goes by a committee, and none that goes by a watch.

**An entry declares the modules it asks.** Chronolog lets an entry ask only programs that it names as its `content`, and orders it once they are there. Otherwise one entry about a module that nobody has would stop the log. So whoever shows a step declares the away ledger's module (`modulesAsked`), and without that there is no verdict.

`conformance/work.test.ts` checks that no step takes more than it counts.

* **Keeping all replicas busy.** Each answer that makes home run something uses up a question, and someone who plays both sides loses `fee` for each. A finding may also be shown without any question. That is no new way to keep replicas busy: it counts like all else, and what a home asks for a fact covers both.
* **Asking more than home can answer.** Each answer has to be made within `answerMs`. Whoever has more different questions open at once than home takes in that time can have an honest post struck: they lose 2×`fee` for each that was answered, get the others back, and win `bond`. The vault loses nothing by it, but if it goes on, no state stands and the vault closes by its tip. So `fee` has to be more than nothing, and 2×`fee` for as many answers as home can take in `answerMs` far more than `bond`.
* **Data** has to fit in one transaction. Whoever posts a longer history splits it into a chain of posts.

### 7.1 What a step that is too large means

* A poster cannot show it, so a post with such a step falls when asked. An honest ledger never has one, since it refused it.
* A *request* for a transaction that is too large counts as refused. If it did not, someone could request one that no honest ledger can take, and every honest post would fall. One that is over the bound by the transaction and the rows it names cannot be requested at all (`Carried`): that much can be counted anywhere, without the away ledger's state.
* The same holds for every other reason, whatever its code. One that brings a row of home which is not so is refused by whoever knows home, so home decides that itself and needs no run. Evidence that leaves something out, is of another state or of another ledger shows nothing: the state's root binds the topics, and their roots bind the rows.
* The refusal can be shown like any other. Its witness has what was read until then, which is never more than the bound and one short value (at most 4,099 bytes). A home takes no longer one.

### 7.2 The size of a step

**What it must not depend on.** Somebody asks at home for their exit, and the committee fills the tree around the rows it will touch. If the size were what the step really reads, the exit could be pushed over the bound. Every state would truthfully refuse it, and the money would be stuck. A tree of bounded depth does not prevent that by itself: at the greatest depth 512 KiB hold about 58 rows.

**The rule.** So a step counts as what it could take at most, whatever others keep beside its rows (`crates/ledger/src/size.rs`):

```text
size = bytes of the transaction + for each topic: 9,300 + for each row: 9,030 + its value
```

* **A topic** is one that the transaction names (Spec 14 §3). 9,300 is the way to it among all topics, crowded at each of 256 levels, with its name, its root before and after, and the key of its own top.
* **A row** is one key of one table that the step reads or writes, counted once however often it is used. 9,030 is the way to it in its topic, just as crowded: 8,908 with what stands at its end (Chronolog's `docs/STATE_TREE.md` §8.7), and 122 for the key of its place, which a private ledger hands over with the step. A public ledger counts the same. A mark with a time takes one way more, since its table is a map of its own.
* **The value** is the greatest a row of that table can have (Spec 05 §1), also if there is none. A row of a thing's state counts 4,099 bytes, that with its program and its laws 66. Many of them others can change: a payment comes into an account, another entry changes a pool. Only a program counts what is there, since that is fixed by its name, and one that the transaction brings counts nothing, whether or not the ledger has it already: its bytes are counted once, in the transaction.

**Which rows.** Those the transaction names, in this order: the mark of its `once`; the rows of home that are looked up for it; definition and supply of each asset it makes, destroys or defines, and the mark of each unit it makes; the programs it brings; each row it takes from; the balance each take lands in, or the row it lays; and for each ask, which program the thing has, the rows it reads, the accounts it may pay, the rows it may lay, and the program. Of a take from a laid row, only that row says of what asset it is, so it is read for that.

*They count whether or not what they are for turns out valid,* a program also if its bytes are none. Otherwise one implementation would refuse the thing and another the size. No other order is needed: a sum that only grows is over the bound or not.

The rules can read no other row: one that was not counted is a fault, on every implementation, and never a silent read.

**When it is refused.** After each addition a sum over the bound is refused: first the transaction's own bytes and those it says it shows of other logs, with `bounds:exceeded`, since no state changes that; then, once its form is right, the topics, and then the rows in the order above, with `bounds:not_checkable`. The tree tells how long a long value is before its bytes are read. Only then come marks, signatures and all the rest. So a signature is never checked for a step that is too large.

**Counted twice.** Lean's kernel counts it by itself (`Size.lean`), written from this page. `conformance/size-parity.test.ts` takes each transaction of the shared scenarios, finds how much it may say that it shows until Rust refuses it, and Lean has to refuse it at the same byte.

**Proved in Lean:**

* what was accepted can be shown (`accepted_can_be_shown`);
* the size does not depend on any row the step does not touch, nor on what stands in one it does: only on how long the programs are that it asks and doesn't bring, and of what asset the laid rows are that it takes from (`size_rests_on`);
* neither changes while a step waits, whatever others do meanwhile (`size_stays`). **So nobody but its author decides whether a request fits.**
* the list of counted rows is whole (`outcome_rests_on`): if two states agree on them, the same transaction is refused in both at the same stage with the same code, or goes through in both with the same takes, answers and supplies. Whatever row the two agreed on, they agree on afterwards too (`commit_same`). **So whoever is shown those rows judges as the ledger did.** Rust stops besides at any row it reads or writes and didn't count, so a difference between it and this page is found where it matters.

**Tested** by filling up a tree (`conformance/work.test.ts`, `oracle/tests`), and still to be proved: the honest witness of a step, with its keys, is never larger than its size without the transaction.

Nobody can turn a missing row into a larger one while the transaction stays acceptable. For each row whose value is the one that is there:

| Row | While it is missing | Once it is there |
|---|---|---|
| The program of a thing it asks | refused (`ask:unknown_program`): the thing can't be there without it | fixed by its hash |
| A program the transaction brings | counts no value | counts no value |

**Long values.** A row of more than 4,096 bytes, such as a program, stands in the witness with its length and root only. Its bytes come beside the witness and are checked against both (Spec 11, `judge`). They are the value in the sum.

**What fits.** At 9,300 a topic and 9,030 a row with its value, a payment to one person counts two topics, two balances and the mark of its `once` with the way to it, about 64 KB beside its own bytes. Each further person adds a topic and a balance, about 18 KB. So some 25 people can be paid in one step (reckoned, not measured). An ask of an `account` that pays one person counts about 120 KB for its program and some 90 KB for its topics and rows (also reckoned), so in a checkable ledger one entry asks two or three things and not sixteen.

## 8. The money book: what a vault checks, and what may change without it

> How it gets built, with the forms and what comes before real money: [28 §3](28-WHAT-IS-LEFT-TO-BUILD.md).

> **Decided by the owner on 2026-12-27. The book itself is built (§8.5); that a vault goes by it alone is not, nor is it modelled or proved.** It replaces a design in which a vault followed any change of all rules, with a reader module for each release, eight checks on every step and a conversion in pieces. Even that would have left out all money in contracts, and accounts of several devices or people are contracts. *Today* a vault knows the away ledger by all its rules and closes when they change. `LedgerSession.propose` and `endorse` refuse such a change (`VAULT_WOULD_CLOSE`) unless the caller passes `closesVault`.

### 8.1 Three layers

| Layer | What it does | How often it changes |
|---|---|---|
| **The rules,** on top | who may enter what, which programs are let in, freezing | whenever the ledger decides |
| **The book,** below them | balances, rows that were laid, supplies, definitions, the marks of `once`. That nothing is made or lost, that everybody is paid what their rows say, and that nothing leaves without its owner's word | hardly ever |
| **Contracts,** below the book | each a topic with its own program and state ([04 §10](04-PROGRAMS.md)) | each by its own program's word |

An entry goes down and up again once: rules, book, contracts, book, rules. All of it counts or none.

- **The rules can say no. They can move nothing.**
- **The book asks the contracts and hears them.** What a contract is told of a deal comes from the book. If it came from the rules, new rules could show a contract a payment that never was, and it would pay out for it.
- **The book believes two things only:** a signature of the entry, for what belongs to that key, and a message of a contract, for what is in that contract's own account.

### 8.2 What home runs

Home runs the book and the contracts that the entry asks, each from the witness, and nothing of the rules. A step holds if the book, with what the contracts said, arrives at the root that the claim names.

So these hold **whatever the rules are, and whoever wrote them:**

1. Exits, and what is left in balances, rows and contracts, never come to more of the vault's claim than the deposits taken.
2. Whoever signed nothing, and gave no contract a say, has afterwards what they had before.
3. Whoever signed loses at most what they signed, and it reaches whom they named.
4. What was signed takes effect at most once.
5. What lies in a contract leaves it only by that contract's own program, and another program is in its place only after it stood announced in the state for the whole notice.

They are theorems about the book, with the rules as an unknown that may answer anything. That is the claim to be proved before any vault that goes by a watch is released.

### 8.3 Attacks, and what stands against each

| Attack | What stands against it |
|---|---|
| New rules pay somebody else's money to a thief | They have no message for it |
| They tell a contract of a deal that isn't so | Contracts are asked by the book alone |
| They put another program into a contract, or write in its state | Each state has one author. Which program a topic has stands in the state, and so does one that is to take its place, with its time. Home takes a step for false if the exchange wasn't announced long enough. The notice for what is below the book is at least `askMs` + `includeMs`, the time that an exit can take at worst |
| The committee carries out an entry that the rules refused | It harms nobody who didn't sign it. What the rules protect is the away ledger's own order, and home doesn't vouch for that |
| It leaves out that a contract was asked, or what it said | The entry names whom it asks, and the book does not go through without each answer |
| It brings one entry twice, or one meant for another ledger | The mark of `once`, and the log and domain in what was signed |
| **The members vote for another book,** or for rules that need no notice and then for another book | Home runs the book that the vault's terms name, by its hash, and takes no state under another. So the members have full control over their ledger, and none over money that lies in another log. Chronolog's runner holds the notice, so new rules can't shorten it for what is below them |
| They announce it and show nobody the state, or ask a price for it | An announcement counts at home only once the state it was made in was posted with its data, that of the contracts too, and no question about it is open. If the data is not shown, posts fall, and the vault closes by the last state that everybody could have |
| It dates an entry to its liking | As in §4: within the bounds of the step before and the state's own time |
| **New rules let nobody leave** | *An exit is asked for at home, and the book alone decides about it.* A post has to carry it out or show that the **book** refuses it. That the rules said no is no answer |
| A step is made too large to be shown | The size rule (§7.2) counts the book's rows and the contracts asked, by the entry alone |
| A program that a contract would never have let in is put below it | What a contract demands of those below it has to be checked where home sees it. **Open:** where the mark stands that a program was let in under a law ([17 §13](17-LAWS.md)) |

### 8.4 What follows

- **A change of the rules never reaches a vault.** No notice, no conversion, no reader, and nothing for anybody to do. `strandsVault`, `closesVault` and `VAULT_WOULD_CLOSE` then ask only whether the *book* is exchanged.
- **A change of the book** is rare, and a vault doesn't follow it by itself. The new book stands beside the old one, and people move over by an exit and a deposit whenever they like, or the vault's own terms name the new module after a notice of at least `askMs + includeMs`, four days by default. The tables of a book are never converted under a vault.
- **"Take me out before the rules change"** is no longer needed for safety. Whoever wants it can still give a contract that right.
- **Money in contracts is under the same protection as all other,** as far as the contract's own program goes. A client no longer has to warn of it, but it still has to say when a contract is one that nobody has proved anything about.
- **What is left as a risk:** a fault in the book, or in a contract. The book is small, runs in Rust, is written once more in Lean from this page, and is where proofs are worth most.
- **A member put out of the log** by the voters can still ask for their exit at home, and another member can carry it.
- **Home keeps the book's module** as content of its log for as long as a watch names it ([12 §8](12-CHANGING-THE-PROGRAM.md)). If it did not, posts would fall when asked, and the vaults would close by their tips.

### 8.5 In which order

1. *Inside today's kernel.* This needs nothing of Chronolog, and the outcomes stay the same on every scenario.
   - **Built:** the book is a crate (`crates/book`; the deal is `deal.rs`). It loads the rows, asks the contracts, strikes the deal and writes all of that down. The rules (`crates/ledger`) look on between its steps and can refuse. What they write themselves has to lie in their own tables (`beside`), and anything else is a fault by which nothing is decided.
   - **It knows nothing of the rules.** Of a transition it is told its own part alone (`types::Order`), and what the signers signed for the rules lies apart from that (`intent.rs`). Where a contract is asked, or goes over to another program or other laws, it calls a function that the rules hand in, which can only refuse. So every refusal keeps its place and its code.
   - **It checks by itself who signed, for which ledger and which time, and that it is new** (`signed.rs`). All it asks of others is whether a signature holds and what a contract answers (`Host`). What another ledger's program says of a step is asked by the rules (`Judges`). Contracts written in Rust rest on the book alone.
   - **Proved in Lean** (`Book.lean`, `BookSound.lean`), where `strike` is all that home runs, written out by itself:

     | Of §8.2 | Theorem |
     |---|---|
     | Home comes to the book of the state after without anything of the rules | `by_the_book` |
     | 1 | `run_conservation` |
     | 2 | `untouched_balance`, and for a row that somebody laid `Rows.untouched` |
     | 3 | `Window.never_more_than_shown` |
     | 4 | `carried_out_once`, `once_until` |
     | 5 | `untouched_balance` and `untouched_state` for a contract that nobody asked, `balance_falls_by_leave` and `state_by_its_word` for one that was asked. **The notice before another program is in its place isn't built** |

   - **What the rules add for a contract, and home doesn't see:** that its program was let in under its laws, and that the way out which its laws name answers only once its own program is convicted (`way_out_of_the_convicted`). For home, the way out may answer at any time. Whoever puts money into a contract under laws relies on that program too from the first day.
2. *To measure:* what an entry costs with two layers above a contract, and how large a shown step gets.
3. *With Chronolog's messages and gates:* rules, book and contracts become topics, and home judges the book's topic and those below it. The kernel's own ways to store, call and exchange contracts go.

## 9. Privacy

* **Without a dispute,** home sees roots, times, the number of steps, exits, and requests someone chose to make. Nothing else.
* **A step's answer** shows that whole transaction: who signed, what moved, to whom. Its witness also shows the rows it touched and, for their neighbours in the tree, account ids and hashes of values. A balance is easy to guess from its hash. Account ids should therefore be random and different on each ledger.
* **Putting a member out** gives a private ledger a new state key for what is written once the group's next key is in use, and leaves its root as it is. Since the root then depends on that key, it is in use only after a quorum of those who sign roots has said that they hold it. Otherwise one member could start a key, give it to nobody, and stop the ledger. Each place keeps the key it was last written under. If everything were blinded anew instead, the root would change without a transaction. Home could not tell that from a false step without being shown the whole ledger, so removing one member would close the vault for everybody. A former member can still test guesses at what they already saw, and at nothing written since. *Being built with the state tree, not there yet.*
* **Who has an account.** With the state tree a neighbour is no longer an id but the hash of its key, and in a private ledger its value stands under a blind. That hides receipts, requests and markers, whose keys nobody can guess. It does not hide `accounts`: the key is a principal and a resource, so whoever is shown a step that opens an account, and knows both, can test whether a neighbour is that person's account in that resource. The same goes for `definitions`, `supply` and `programs`, which say less. No blind helps against it, since the place itself is the hash. Only ids that nobody outside knows do.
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

> **If someone watches, a vault pays out only what the away ledger's own rules produced:** exits and balances in states reachable from its first by steps its program accepts, and deposits that no such state had let in.

**What it rests on, plainly.** Whenever a post claims something false, one person must ask, within `askMs` after its time began, about a step of it that nobody can show. A post's time begins when it is made, and once more when all its steps are shown. If that fails once, for one false post, everything in the vault can be taken, just as from one that believes a committee. No proof and no bond replaces that person. A group that cannot name who it is has a signed vault with a delay.

Striking is no longer a duty with a deadline: an open question is enough to keep a post from standing for ever.

**Also assumed**

1. *Home works:* its replicas run the program as written, and its order becomes final. **Whoever decides home's finality can keep a question out,** and is trusted for that. An entry that arrives late with an earlier time still counts as long as home's cut is open, so `askMs` and `answerMs` must be far longer than home's slack and than people are offline.
2. Nobody finds a collision of SHA-256 or BLAKE3, and ML-DSA-65 signatures are not forged.
3. The depositors checked the first state, the rules and the times.

**Not assumed:** anything of the away committee; that posters or other askers are honest; that home's committee signs only true states about deposits.

**Not guaranteed:** that a payment away is not dropped before a state with it stood (§5); and that posts are made. Without posts the vault closes by its tip.

**All of this is about one set of rules,** today that of the whole away ledger and later that of its money book (§8), which the rules around it can't touch.

### 11.1 Proved

About the Rust that decides (`dispute`, `proof/DisputeProof.lean`), for whatever happens to a post and its questions, in whatever order and at whatever times:

| Theorem | Says |
|---|---|
| `never_stands` | A post about which somebody asked something that can't be answered never stands |
| `time_to_ask` | Until `askMs` have gone by, anybody can still ask |
| `answer_or_strike` | An open question can be answered or can strike at each moment, and never both |
| `always_kept` | What was put up is there to the last coin, and the post counts its open questions rightly |

About the kernel (Lean's model, whatever programs there are): a finding was signed by nobody and rests on evidence, and a thing's state changes only by its program's word ([Spec 03 §6](03-RESOURCES-AND-AUTHORITY.md)). About vaults: [Spec 06 §2.4](06-COMPOSITION-AND-MINIMAL-CORE.md).

**Not proved:**

* **That a claim with a false end has a step nobody can show.** The reason is short (§3.1): if every step holds, the end can be reached. The theorem of December about it (`false_claim`) was about the old steps, and has to be stated anew for these. Until then `never_stands` says it of a question that can't be answered, and takes for given that there is one.
* That the program around `dispute` reads and writes the right rows, and pays whom `shares` names. `watch.test.ts` tests it, and Lean's kernel comes to the same on each step.
* Whether a finding holds. Lean's kernel takes that as given (`Findings.holds`). What each needs is compared between the Rust rules in the log's sandbox and on their own (`judge-parity.test.ts`).
* Anything about whoever watches.

### 11.2 When two things happen in one entry

There used to be a table of all pairs, since each object had a guard that judged alone and could rely on another by mistake. Two attacks came from that (rows 29 and 30 below). Now one program is asked once in an entry, with one wish. So two things about one watch can't happen in one entry at all, and the table is gone with what it was for. What is left is between things: a watch and a vault that reads it in the same entry are shown the state from before it, both.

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
| 11 | A false row of another ledger inside a step | Home checks its own rows itself; other ledgers are trusted as the away rules say (§4) | Design |
| 12 | Win the race for a post, so that no question gets in | There is nothing to win: entries about one watch come one after another, and none fails because another was first | Design |
| 13 | Post on a state nobody knows yet, and let the time run out first | The post it rests on must exist already | Design |
| 14 | Date a state just before a request was due, for ever | A request is due by the time the *post* was made at home, and a posted state is at most `includeMs` old | Design, Review |
| 15 | Kill an honest post by using it up with something else | A post goes only by standing, by a strike, or by its poster's word while no question is open | Design |
| 16 | Keep starting to close, so that no deposit gets in | A vault takes deposits until it is closed, and any later state that stood opens it again | Design |
| 17 | Sign a finding instead of having it found | The kernel refuses a finding with signers, and the watch looks for that too | Review |
| 18 | Answer *Omitted* with a witness that cannot be read | Only a refusal by the rules themselves is one | Review |
| 19 | Pass off a row home once had as one that says something else | Home looks at what stands there now, and vaults leave deposits as they are | Review |
| 20 | Sign a state long after its last step, so that later steps count as too early | The claim carries the clock of its steps | Review |
| 21 | Fill the leaves a step touches, so that home runs for a quarter of a minute | The bound counts bytes and not rows (§7) | Review |
| 22 | Have the log's authority give out roles that the rules do not name | The rules know no roles | Review |
| 23 | Strike one's own false post first, and lose nothing | Half of the bond is destroyed | Review |
| 24 | Strike a post and let it go on as another | A post is a row, and a strike removes it | Audit |
| 25 | Make a watcher take its own missing nodes for a false step, so that it asks in vain | `firstFalseStep` tells the two apart | Audit |
| 26 | Hide a fault of the host behind "not in that state" | Chronolog checks the way to a row before the program runs, and a fault of the host is thrown on | Audit |
| 27 | Fill the tree around somebody's rows, so that their request is too large | A step counts as what it could take at most, so neighbours do not count (§7.2) | Audit |
| 28 | Have the voters change the rules, so that everyone's money can only leave by an old state | Nobody proposes or agrees unawares (§8). With the money book the vault goes on instead (§8.4) | Audit |
| 28a | Have the voters change the rules, so that they pay the vault out to them | Rules can say no and move nothing: home runs the book and the contracts, never the rules (§8.2). **Open until built.** Today the vault closes | Design |
| 29 | Post a false state, and use the post up, by showing its (false) steps or by striking it oneself, in the very transition in which the vault goes by it, long before its time | One wish in an entry, and one place that decides whether a post stands (`stands`). Before, two guards each relied on the other | Review |
| 30 | Count what is lost by one contract as one's own deposit into another | What is lost is destroyed and goes to nobody. A vault counts a deposit by what its program said it must get | Audit |
| 31 | Request a transaction so large that `Carried` can bring it, and `Refused`, which needs the rules beside it, cannot. No honest post could answer, so each would be struck, for its bond | A request takes no more than a transaction of the ledger may (§7.1) | Review |
| 32 | Ask more different questions than home can answer in `answerMs` | Only the price: §7 says what `fee` has to be | Review |
| 33 | Hand over to a committee of one's own: as an administrator of the other log, as a single member, or as half of the committee | The source follows only steps that the other log's own signers made, and stops at a stronger one (§6). Whom home goes by takes home's voters, not its owner alone | Review |
| 34 | Use a post's name again, so that a question about the old one strikes the new | A question remembers which transaction made its post | Design |
| 35 | Close a vault while the other ledger lives, since its next state can't stand in time | The vault waits at least `leastWait` (§5) | Design |
