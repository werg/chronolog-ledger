# 07 — Disputes: a Vault That Need Not Trust the Other Ledger's Committee

**Status:** Built and proved. **A checked vault must not hold real money** before two things: a review by someone outside this project, and the rule of §7.2 on the size of a step, which is written and not built.
**Central question:** *A vault holds one ledger's money for use on another. How can it pay only what the other ledger's own rules produced, even if everyone who signs for that ledger lies?*
**Companion specs:** [04](04-EXECUTABLE-TRANSITION-SEMANTICS.md) (the kernel) · [05 §3](05-AUTHENTICATED-STATE-AND-WITNESSES.md) (witnesses) · [06 §1.4](06-COMPOSITION-AND-MINIMAL-CORE.md) (imports and vaults)

> **Ownership:** this document owns `LedgerRules`, `StepInput`, the steps tree, `Claim`, `Finding` (`packages/core/src/findings.ts`), how a ledger runs another's rules (`judge.ts`, `history.ts` in `packages/ledger-program`), and three modules of the kit: `checked.ts` (the checked vault), `posts.ts` (posts and questions) and `notes.ts` (requests and tickets).

*Home* is the ledger that issues the money and holds the vault. *Away* is the ledger (an L2) where claims on it are used.

> **Will change with [Spec 13](13-people.md)** (persons and their devices, a transaction's new form, its price, freezing by asset): its §16 lists what in this page. That is written in here when the Rust rules, which are made for it, replace the TypeScript ones.

---

## 1. Which vault to choose

| | Signed vault (`vault`, Spec 06 §1.4) | Checked vault (`checkedVault`) |
|---|---|---|
| An exit is paid | as soon as a state holding it is signed | once a state holding it has *stood*: nobody showed it false for `finalMs`, five days by default |
| A dishonest quorum away can | take everything in the vault | delay, reorder and leave out. It cannot take money its rules did not give it |
| What it rests on | honest signers | one person who looks at home at least once every `askMs`, three days by default, and acts |
| What it shows at home | exits | exits, and each transaction someone asks about |

**Take the signed vault** when everyone who puts money in would also hand that sum to the signers: friends, a club, one firm's own ledgers. It pays within seconds, and nobody has to watch.

**Take the checked vault** in every other case, and when nobody can say who will be signing in a year.

**Either works only between ledgers with a named committee of at most 58 members, not yet with a ledger run by all its members ([Spec 10](10-MEMBER-CONSENSUS.md)).**

The two are different programs, so an object's guard says which kind it is, and that never changes. `readVault` reads the one and `readCheckedVault` the other. A wallet must say which it is before a deposit.

## 2. How it works

1. **Post.** Anyone may bring to home a state that the away committee signed, together with a *claim*: "these `count` steps, committed to by this tree, lead from that earlier state to this one". The post puts up a bond.
2. **Ask.** For `askMs` the post can be asked, against a smaller bond:
   * *Step `i`*: show that step `i` follows the rules.
   * *Data*: show all the steps.
   * *Omitted*: show what became of a request made at home long enough ago (§5).
3. **Answer.** Whoever can answers within `answerMs`. An answer is something home finds out itself by running the ledger's kernel (§3), never somebody's word. It ends that question and no other.
4. **Strike.** If a question goes unanswered, anyone may strike the post with it. The post is gone, and whoever asked gets their bond back and part of the post's.
5. **Stand.** A post that nobody struck stands `finalMs` after its time began, if it starts from the state that stood last. The vault looks at that time itself, and the post lets no vault go by it before, so neither relies on the other. That state is then the vault's *tip*. Exits and the way out go by the tip alone.

```mermaid
stateDiagram-v2
    [*] --> Posted: post (bond)
    Posted --> Posted: all steps shown, its time begins again
    Posted --> Struck: a question unanswered for answerMs
    Posted --> Stood: finalMs passed, and it starts from the tip
    Struck --> [*]
    Stood --> [*]: the vault's new tip
```

**Times.** A guard refuses to open a vault unless `askMs` and `answerMs` are at least an hour, `askMs + 2·answerMs ≤ finalMs` and `2·finalMs ≤ closeMs`. By default (`CHECKED_TIMES`) there are three days to ask, one to answer, and a post stands after five.

**After *Data*.** Showing all the steps begins the post's time again, once: from then on everyone has the whole `askMs` to ask about what they now see, and the post stands `finalMs` after the showing. Someone who was refused the steps may only learn of them then. With the defaults a post that is asked for its steps on the last day and shows them on the last day stands after nine days (3 + 1 + 5), not five.

**Why there is no bisection.** Bisection finds one bad step among many without showing the others. It needs both sides to know the same input. Here the committee chooses the input, so someone the steps were hidden from cannot say which half is wrong. Someone who does know the steps needs no search: the tree holds the state after every step, so they compare it with their own and name the first that differs. A dispute takes one round when the steps are known, and two when they had to be asked for.

**Why the poster shows, and not the asker.** The burden is on whoever wants money out. Steps too large to check, a program nobody knows, missing data, a malformed proof and silence all come to the same thing: no answer, so the post falls. The asker needs no proof, only the number of a step.

**Why the committee does not sign the steps.** The claim is the poster's, and binds only the poster's bond. The attestation keeps its form (`ExecutionSignable`), and a false claim about a true state costs its poster a bond and does not brand the state. A false state has no true claim, so every post of it can be struck.

**Why nothing waits for a dispute.** A question only reads the post. So nobody can win a race for the post's version, however many questions they ask, and nobody keeps a question out by asking others. A post's time runs whatever is asked, but for the one round after *Data*.

## 3. Findings: what home establishes itself

A **finding** is a statement (Spec 03) that nobody signed. The kernel accepts a signed statement for its signatures. It accepts one without signers only if its type is `chronolog-ledger/finding/v1`, and then only if, on evidence the transaction carries, it finds it true. A statement of that type that somebody did sign is refused. A predicate sees a finding in `ctxStatements` with no signers, and asks for that too.

| Finding | Says | Evidence |
|---|---|---|
| `Signed {log, domain, committee, root, throughMs}` | more than two thirds of that committee signed that state | attestation, certificate, committee |
| `Step {claim, index}` | step `index` of the claim follows its rules, from the state after the step before to the state the claim says comes after it | the two leaves and their paths, the step's input, a witness |
| `Data {claim}` | the transaction carries all the claim's steps | every step's input, and the state and clock after it |
| `Refused {rules, root, atMs, input}` | by those rules, that state refuses that transaction at that time | the transaction, a witness |
| `Carried {input}` | the transaction carries the one with that hash, which has no time limits and takes at most 512 KiB | the transaction |

This is the line between *what* is shown and *how*. The vault asks for the finding; the kernel decides what convinces it. A validity proof can later become other evidence for the same findings. `posts.ts` and the vault would not change, nor the money in it. The steps tree does not depend on the state tree's format, and `witness-tables.ts` is the one place that knows that format.

* **One kernel.** `Step` and `Refused` run `executeTransition`, the function that runs home's own transactions, over tables that hold only the witness's nodes (`runByRules`). The away ledger runs its own transactions through the same function, so the two cannot differ.
* **Last of all.** Findings are checked after every predicate has accepted, so a transaction refused for another reason costs no replica a run.
* **What a shown step rests on at home.** If the step imports an object of home, such as a deposit, home looks up whether that is so. The places it looks are among the topics of the transaction that brings the evidence, though it doesn't name them itself: they follow from the evidence, and so from the payload alone. Whoever orders transactions sees them there like all others.
* **No finding inside a finding.** A step whose own transaction rests on one cannot be shown. A checkable ledger refuses such transactions itself.
* **No answer is no finding, for either side.** A step that home could not run to its end shows nothing: neither that it holds, nor that its poster lied, nor that a transaction was refused ([Spec 12 §8](12-CHANGING-THE-PROGRAM.md)). What then counts is only who had to show something in time.
* **Default: not found.** Whatever is missing, malformed, too large or unknown shows nothing, on every replica alike: not that a step holds, and not that a transaction was refused either. Only the kernel's own refusal is a refusal. The witness is never looked up in a replica's own store, where some would have a node and others not. An error that is the host's own fault, and not the sender's, is thrown on and never taken for an answer.

### 3.1 Rules, steps, claims

`LedgerRules` is everything about the away ledger that decides what a transaction does there, apart from the transaction and the state:

```ts
interface LedgerRules {
  kernel: 'chronolog-ledger/kernel/v1'   // changes with any change of what the kernel accepts or writes
  logId; domainId; crl                   // the ledger, and its interpreter's hash
  authorityCutMs; maxFuel; programs; revokedPrincipals; sources   // as its binding signs them
  holders: { principalId, role }[]       // who has which role, by name
  home: { logId; domainId }              // the ledger with the vault
}
```

A vault holds its hash. The binding of such a ledger has `checkable: { holders, home }`. Roles are then what this list says and not what the log's authority answers, so a binding that has both `checkable` and `roles` is refused. So is one whose `maxFuel` is above 4,000,000.

A **step** is an accepted transaction: its input (intent, keys, statements, imports, time, fact id, and the request its effects are named by), the root after it, and the *clock*: the latest time any step had by then. Refused transactions are not steps, since they change nothing. What a committee wrongly refused is a thing left out (§5).

The **steps tree** is a binary Merkle tree of the leaves `(hash of the input, root after, clock)`, padded with empty leaves to a power of two. A **claim** is `{ rules, from, fromMs, to, toMs, throughMs, count, steps }`; `fromMs` and `toMs` are the clocks at either end.

`Step` holds when all of this does:

* the rules given hash to `claim.rules`, home's kernel is the one they name, and so is its interpreter;
* leaf `index` is in the tree and `index < count`; the state and clock before it are leaf `index − 1`'s, or `claim.from` and `claim.fromMs` for the first;
* the input is dated no later than `claim.throughMs` and at most an hour before the clock, and the leaf's clock is the later of the two;
* the kernel accepts it there and arrives at the leaf's root. For the last step that is `claim.to`, and its clock `claim.toMs`.

If every step of a claim holds, `claim.to` is reachable from `claim.from` by the rules. So if it is not, some step does not hold, and asking about that one is asking what cannot be answered. That is the whole argument.

### 3.2 When the program changes

> **Not built.** The host can convert a topic in pieces (`adopt`). The leaves, the judging of them and a vault that follows are still to be written.

A change of the program ([Spec 12](12-CHANGING-THE-PROGRAM.md)) changes the rules, and a claim has one set of rules. So a claim ends where a change takes effect, and the next one begins there, under the new rules. A claim up to the last root under the old rules can be made before the change and after it. What the vault does then is in §8.

**If the new program reads the tables as they are** (`same`), nothing comes between the two claims. The root before is the root it starts from. Only if it brings another reader, the facts are compared first (§8.2).

**If it converts them** (`converts`), the first leaves of the new claim are the conversion. It goes topic by topic, sorted by name, and each topic in pieces. A piece is a step like any other: it is shown, asked about and struck in the same way.

| A piece | What it holds |
|---|---|
| Goes in | the two modules and their configs, the topic's name, its root before the change, its new root so far, the place to go on from, the steps left |
| Comes out | the topic's new root so far, and the next place, or that the topic is done |

* **Its size is bounded.** A piece takes a fixed number of rows, however large the topic is. So it can be shown at home, where a whole topic could not.
* **Each piece starts where the one before it ended.** The leaf carries the place, the steps left and both roots of the topic, so nobody can leave out rows or begin in the middle. The number of steps left falls with each piece and is at most 2^20.
* **No topic can be left out.** After the last topic, the leaves go along the tree over all topics, old and new side by side, again in pieces of a fixed size. Each topic there needs its finished conversion, and the last piece gives the new root over them all.
* **No transaction comes between them.** All pieces have the time at which the change takes effect, and the first transaction under the new rules follows the last piece.
* **They need no signature of their own.** What they do follows from the two programs and the state.
* **Whether the change took effect is the authority's word.** If the conversion fails, the old program goes on, and with it the old claim. Home does not judge that. It goes by what the away ledger's authority says about which program is in force from when, in an export that also says that the authority is closed up to there.

## 4. What a quorum could lie about in a step's context

| Input | What binds it | What is left to a dishonest quorum |
|---|---|---|
| Who acts, and what they do | the signatures in the intent, checked by the re-run. Until a step's input shows the seal of its entry, the author's signature on that does not count in a checkable ledger (Spec 03 §2.1), so none of them is missing here | nothing |
| Roles | `holders`, in the rules the vault holds | nothing. An invented administrator is not on the list |
| Config: cut, fuel, programs, revocations, sources | the rules | nothing |
| Statements, keys | their own signatures and hashes | nothing |
| An object at home, such as a deposit | home looks at its own state: the object is there now and says the same, or a marker says that version was used up here and has the hash of what it said. The certificate alone is not enough | nothing. Not even home's own quorum can invent a deposit |
| Anything else about home (a balance, an unused import) | a checkable ledger refuses to import it from its home (`import:not_checkable`), since home could not look it up later | nothing |
| Something imported from a third ledger | that ledger's certificate, as the away ledger's own rules have it | whatever that third committee could do anyway |
| Time | after an hour before the clock, and not after the state's own time, which is not after home's | moving a transaction within those bounds: an expired hold could still be captured, or one released early, if a party to it helps. Contracts that depend on time need a margin of one posting interval |
| Fact id, author, command id (effect ids) | nothing | anything. They name effects and the marker of who consumed what; no rule reads them |
| Order | nothing | any order of transactions people signed (§5) |

**The hour goes with the Rust rules.** There a step is never dated before the one ahead of it, since the time at which entries count never goes back in the order they run. The clock is then the last step's own time.

The clock counts the steps and not the state's own time, because a committee can sign a state long after its last step. Counting from there would shut out what people did meanwhile.

## 5. Order, omission and the way out

A dispute shows that a state follows from *some* transactions its people signed, in *some* order. It cannot show that these were all, or the first.

* **What a quorum can still do:** leave a transaction out, delay it, order two conflicting ones as it likes, and give up its own signed state for another valid one made of other signed transactions.
* **So a payment away is as safe as the committee until a state holding it has stood at home.** After that nothing can replace it, since the next post has to start there. Two histories cannot both stand. For an amount one would not hand to the committee, wait for that.
* **Leaving someone's exit out** is answered by a **request**. Someone puts the signed away transaction on home (`request`, with the finding `Carried`, so nobody can say they never saw it). A post *made* `includeMs` or more after that can be asked about it, and must show `Refused`: the state it brings would refuse that transaction as of the state's own time. That is so if the transaction was carried out, since a repeat is refused, and if it never was valid. So a poster never has to find where in history it happened. If the committee keeps leaving it out, none of its posts stand.
  * The committee must run the requests that are due against a state before signing it. Anyone can carry a request to the away log.
  * With a price on its entries ([Spec 13 §9](13-people.md)) the away ledger takes only transactions that end at a named time, so `Carried` cannot ask for none. A request then has to be good for at least `includeMs + 2·closeMs` from when it is made: long enough that some post must answer it, or that the vault closes for want of one. A shorter one is refused, since waiting could make it void and the promise with it.
  * What counts is when the post was made at home, not a time the committee wrote. And a post's state may be at most `includeMs` old when it is posted.
* **For which transactions a request is a promise.** Only for those which nobody but their signers can make refusable: a payment or an exit from one's own account or object. If a transaction depends on something others can change, such as an order somebody else may take first, the committee can have it changed and then show `Refused` truthfully. And it must have no time limits: `Carried` refuses one that has them, since waiting would make it void. The one gap in this promise is §7.2.
* **When no post stands any more**, for silence or for this, the tip grows old. Once it is `closeMs` old, whoever has a claim in it, or made a deposit, can start closing. After `closeMs` more the vault is closed for good and pays by the tip: every balance people hold in it, the exits in it, and deposits it had not minted. If a post stands meanwhile whose state is from after closing began, the vault is open again.
* **Loss on the way out:** what happened away after the tip is undone. Claims held by contracts away cannot be taken out this way.
* **Selling an exit.** An exit may name a *ticket* at home instead of a person. The vault pays whoever holds the ticket then, so its holder can sell it and need not wait (`sellTicket`: ticket against payment, in one transition). The buyer checks the steps up to the exit; nothing is left to trust then.

## 6. How each part of a vault works with posts

* **Opening.** Neither ledger has to be new. On the away ledger a *peer* says which home ledger is meant and whom it believes (`openPeer`, or an object in the genesis). It names no vault, and any number of vaults can go by it. At home the vault is opened (`openCheckedVault`). The claim follows from both: its rule names the vault and the peer by their ids, and the claim's id covers its rule. Last, the vault's founder tells the vault that id, and the root from which the away ledger's steps are counted (`begin`), once and for good. Before that it takes no deposits. Whoever deposits first works out the claim from the vault and the peer, compares it with the one the vault names (`matches`), and checks the root: the vault takes the founder's word for both.
* **Exits** are proven from the tip. The root says all that is in it, so it does not matter who signed the proof. An exit message stays in the away state, so it is proven again from whatever tip there is.
* **Several posts at once** do not touch each other. Each has its own time and bond. The first to stand moves the tip. Others that started from the old tip can no longer stand, and their posters take the bonds back.
* **A chain of posts.** A post may start from the tip or from another post that is still there. It stands only when the vault's tip came *from that very post*, by its object id. So whatever rests on a struck post falls with it, even if someone later posts the same state again and that one stands. The posts of a chain can all be made at once and then wait at the same time.
* **A post cannot rest on one that does not exist yet.** Otherwise it could wait out its time on an unknown state, which nobody can check, and stand as soon as that state does.
* **Handovers.** The committee the vault knows signs who follows, as for a signed vault: more than two thirds of its weight, for this vault, once ([Spec 06 §1.4](06-COMPOSITION-AND-MINIMAL-CORE.md)). Anyone carries it (`followCheckedHandover`). No state has to stand for it, and the tip stays as it is. A post names the committee and the number of handovers the vault knew when it was made, and stands only if these are still the vault's. So leaked keys of an old committee take nothing here, and posts under way at a handover have to be made again with a signature of the new one.
* **A committee that has lost its keys** can neither hand over nor sign a state for a new post. The way out is to close by the tip, the last state that stood, once it is `closeMs` old. Nobody can hand over in its place.
* **Deposits** are taken only while the vault is open, up to its limit. One that the final tip had not minted goes back, against a proof that it was never used there.
* **A late question** is refused: after `askMs` nothing can be asked. `finalMs` leaves a full `answerMs` for the strike after the last answer was due.

### 6.1 Who pays

A post puts up 2×`bond`, a question 2×`fee`, in the vault's asset. `fee` can be far smaller: it pays for an answer, `bond` deters a lie.

| What happens | Post's 2×`bond` | Question's 2×`fee` |
|---|---|---|
| Answered in time | stays | `fee` to the poster, `fee` into the vault |
| Not answered, struck | `bond` to whoever asked, `bond` into the vault | back |
| The post stands, or no longer can | back | back, if it was never answered |

* **Half goes into the vault, to nobody,** so that nobody can play both sides for free: someone who asks their own false post, to be first with the strike, still loses `bond`.
* **Asking about a false step costs nothing,** since it cannot be answered, and brings `bond`. If several people asked, the one whose question strikes gets it, and the others get their own bonds back. Every honest asker is ahead or even.
* **Asking for the data costs `fee`s** when the poster does show it: that is the price of making someone publish.
* **Losing on purpose** gains nothing. A question ends only itself; everyone else's stand beside it.
* **`bond` may be 0.** Then a dishonest poster can try for free, and the honest member has to ask each time.

### 6.2 A vault for money that somebody can freeze

*Design, together with the freezer of [Spec 13 §12](13-people.md). Neither is built.* An asset may name somebody who can freeze an account. If bonds and fees were paid in it, that person could stop everybody else from posting, asking and answering, and so let a false state of their own stand. So:

- A vault names a second asset, its **`stake`**, for `bond` and `fee`. Both are fixed numbers in it, and a client shows them before a deposit.
- Opening a vault is refused if anybody can freeze its `stake`. Whether anybody can is written in the asset's own id, so the contract sees it without looking anything up. If nobody can freeze the vault's own asset, `stake` may be that one.
- Posting, asking, answering, striking and closing must all be payable without holding the asset that can be frozen. Otherwise its freezer is trusted with the whole vault, and a client has to say so.

What a freezer can still do is what the asset promises everybody: delay a payout to somebody whose account is frozen, and freeze the money after it has been paid. It cannot make a false state stand, or take what others hold.

## 7. Size and cost

**The bound.** On a checkable ledger a step may have a size of 512 KiB (`CHECKABLE_BYTES`). Its size is counted by the rule of §7.2 and not measured. A larger one is refused (`bounds:not_checkable`), on the away ledger and in the re-run at home alike. It may count at most 4,000,000 fuel in all (`CHECKABLE_FUEL`; [Spec 03 §2.2](03-RESOURCES-AND-AUTHORITY.md) says what counts).

> **Not built yet.** The kernels still add up the tree nodes a step really reads, in the old tree. The table below was measured with that. The rule of §7.2 comes with the state tree and replaces it.

**What showing one costs.** Whoever is shown a step or a refusal has to run it, so it costs what the transaction in it counts, by its own word. A home therefore needs a `maxFuel` with room for that and for the evidence itself: the default is 10,000,000.

**A ledger that holds vaults cannot be checkable itself.** To run a step that rests on a finding, somebody else would need the evidence inside the evidence. So no finding stands in a re-run, and a checkable ledger refuses every transition that rests on one (`finding:not_found`). There are no vaults inside vaults: a checkable ledger may have a signed bridge to a third one, and no checked one.

**Measured** through the real reducer in Chronolog's QuickJS sandbox, on a machine with a load of about 20 (`conformance/dispute-cost.test.ts`):

| Step | Evidence | Away | Home |
|---|---:|---:|---:|
| A payment | 8.4 KB | 0.29 s | 0.07 s |
| As many payments into full leaves as the bound allows (10) | 511 KB | 3.3 s | 3.7 s |
| A contract that uses 2,295,445 statement fuel | 16 KB | 1.5 s | 0.6 s |
| Home's committee handed over there, by the most members there may be, 58, who all sign | 386 KB | 8.9 s | 3.1 s |
| The same, requested, and refused for one signature too few | 386 KB | | 4.3 s |
| A state signed by 58 | 307 KB | | 0.9 s |

The last three were measured later, at a load of about 30, and the contract again at 45, when the prices of its steps had changed.

* **Fuel.** 4,000,000 steps of predicates come to about 330,000 of a fact's. That fits twice into the least any fact has (1,000,000, on a Tendriller page), so home's own contracts have room beside it; the test asserts it.
* **Keeping all replicas busy.** Calculated from the table: at 3.7 s an answer, an hour takes some 970 of them and half a gigabyte of evidence. Each answer uses up a question, and someone who plays both sides leaves `fee` in the vault for each, so an hour costs 970 `fee`s. A finding may also be shown without any question. That is no new way to keep replicas busy: a fact that uses up its fuel in a contract takes them seconds too, and what a home asks for a fact covers both.
* **Asking more than home can answer.** Each answer has to be made within `answerMs`, and home takes some 23,000 of the largest in a day. Whoever has that many different questions open at once can have an honest post struck: they lose 2×`fee` for each that was answered, get the others back, and win `bond`. The vault loses nothing by it, but if it goes on, no state stands and the vault closes by its tip. One transition can answer up to 16 questions if they ask for the same, so they must be different: as many large requests at home, some 12 GB, or large steps away. So `fee` has to be more than nothing, and 23,000×2×`fee` far more than `bond`.
* **Data** has to fit in one transaction. Whoever posts a longer history splits it into a chain of posts.

### 7.1 What a step that is too large means

* A poster cannot show it, so a post with such a step falls when asked. An honest ledger never has one, since it refused it.
* A *request* for a transaction that is too large counts as refused. If it did not, someone could request one that no honest ledger can take, and every honest post would fall. One that is over the bound by the transaction and the rows it names cannot be requested at all (`carried`): that much can be counted anywhere, without the away ledger's state.
* The same holds for every other reason, whatever its code. A transaction that does not name a topic it needs (`topic:not_named`) is refused everywhere. One that brings a row of home which is not so is refused by whoever knows home, so home decides that itself and needs no run. Evidence that leaves something out, is of another state or of another ledger shows nothing: the state's root binds the topics, their roots bind the rows, and the program compares the topics it is shown with those the transaction names.
* The refusal can be shown like any other. Its witness has what was read until then, which is never more than the bound and one short value (at most 4,099 bytes). A home takes no longer one.

### 7.2 The size of a step

**What it must not depend on.** Somebody asks at home for their exit, and the committee fills the tree around the rows it will touch. If the size were what the step really reads, the exit could be pushed over the bound. Every state would truthfully refuse it, and the money would be stuck. A tree of bounded depth does not prevent that by itself: a step may touch more than 1,000 rows, and at the greatest depth 512 KiB hold about 58.

**The rule.** So a step counts as what it could take at most, whatever others keep beside its rows:

```text
size = bytes of the transaction + C + for each row: 9,030 + its value
```

* **A row** is one key of one table that the step reads or writes, counted once however often it is used.
* **9,030** is the most one row can take beside its value: 8,908 for a path of 256 levels with what stands at its end (Chronolog's `docs/STATE_TREE.md` §8.7), and 122 for the key of its place, which a private ledger hands over with the step (§8.8 there: a path of two steps, of at most 12 and 65 bytes, and one secret). A public ledger counts the same.
* **C** is the same for every step: the way to the twelve tables, whose names nobody can add to, with their keys. In a private ledger the first step that touches a table after a member was put out needs two keys for it, the one before and the one since, and `C` has room for both in every step. It is fixed with the layout of the tables (Spec 05).
* **The value** of an object or a program is the one that is there, with nothing for one that is missing. A program the transaction brings itself is the exception: its row counts no value, whether or not the ledger has it already. Its bytes are counted once, in the transaction; the rules take them from there, and the tree does not open a value that is only overwritten. In every other table it is the greatest a row of that table can have, also if there is none. Those rows are small, and many of them others can change: a payment comes into an account, somebody else mints, or uses a capability with the same ancestor. An intention counts nothing, since its key is new with every fact.

**Which rows.** Those the transaction names, and those that follow from the objects it names.

*The rows of the first kind follow from the transaction's form alone.* They count whether or not what they are for turns out valid: an import counts also with a target that cannot use it, and a program also if its bytes are none. Otherwise one implementation would refuse the target and another the size. Two imports are two rows, also if they lead to the same key, since the key needs a valid target. Programs are told apart by the hash of their bytes. *This needs two vectors near the bound: an import with a target that cannot use it, and a program that is none.*

1. its receipt and its request; its objects, and the markers of the versions it consumes or refers to; its accounts; the definition of each resource in its outputs, withdrawals, mints and burns (a resource that only a capability names does not count: the rules look for those among the definitions the transaction brings); what it defines, publishes, mints, and uses of imports; supply for each resource it mints, burns or defines (a definition alone writes an empty supply); the grant of each capability it issues or revokes;
2. for each object, input or reference: the definition of each resource in it, the program that guards it, and the grants of its capability and of all its ancestors; for each *input* with a guard, one row in `intentions`; for each capability revoked, the grants of its ancestors;
3. the programs that guard its outputs, and the policy program of each resource it mints, burns or defines. For a resource that is only passed on, the definition is read and its program is not.

The rules can read no other row: one that was not counted is a fault, on every implementation, and never a silent read.

**When it is refused.** Everybody has to refuse at the same point, with the same code, and before it costs much:

1. the transaction alone, by its bytes;
2. its form and the limits on its parts (`bounds:exceeded`, `intent:malformed_inputs`, and so on), without looking at any row;
3. all rows of the first kind, with the greatest values, before anything is read;
4. the inputs and then the references, in the order of the transaction. Each adds its value and then the rows of the second kind that follow from it; then the revocations, in order;
5. the definitions, which name the programs that decide over their resources, and then the programs, each in the order in which it was counted.

After each addition a sum over the bound is refused. The tree tells how long a long value is before its bytes are read. Only then come receipts, signatures, versions and all the rest. So a signature is never checked for a step that is too large.

**An object counts at the value that is there,** which may be of another version than the one the transaction names. Somebody else can use a shared or guarded object first and leave a larger one, up to about 14 KB. The step is then refused as too large and not as out of date. It is refused either way, and since size comes before version, everybody gives the same code. *This needs a vector.*

**What follows.** To be proved in Lean, over the sum alone and over the tree:

* the honest witness of a step, with its keys, is never larger than its size without the transaction;
* the size does not depend on any row the step does not touch;
* if two states agree on the rows that are counted, the step has the same outcome in both. This finds any row the list above forgets;
* for a transaction that could be accepted, the size is the same in every state. **So nobody but its author decides whether a request fits.**

The last one holds only if nobody can turn a missing row into a larger one while the transaction stays acceptable. For each row whose value is the one that is there:

| Row | While it is missing | Once it is there |
|---|---|---|
| An input or a reference | refused (`object:not_found`) | fixed by its version; with another version, refused |
| A new object | counts nothing | refused (`object:already_exists`). Its id comes from the transaction, so nobody else can bring that about (Spec 03 §1.2) |
| A program that guards an input or a reference, or decides over a resource the ledger has that is minted or burned | cannot be: it was there before them, and no program is ever removed | fixed by its hash |
| A program that guards an output, or decides over a resource the transaction defines, and that it does not bring | refused (`predicate:unknown_program`) | fixed by its hash |
| A program the transaction brings | counts no value | counts no value. Publishing it again is not refused, so without the exception others could make the transaction larger by publishing the same program first. *This needs a vector* |

Which rows follow from an object is fixed too: its resources, its guard and the ancestors of its capability (at most 8, from its issue on) belong to its version, and a definition never changes. A revoked capability keeps its ancestors.

**Long values.** A row of more than 4,096 bytes, such as a program or a full object, stands in the witness with its length and root only. Its bytes come beside the witness and are checked against both (Spec 11, `judge`). They are the value in the sum.

**What fits.** Counted at 8,908 a row and without `C`, from the rows and values real steps had in the tests of the kit; none of these comes near the bound by 122 more a row:

| Step | Rows | Size |
|---|---:|---:|
| The bound | | 524,288 |
| Home's committee handed over away, all 58 sign | 5 | 400,142 |
| The way out of a silent ledger | 12 | 166,915 |
| An order filled in part | 15 | 144,017 |
| A claim on the vault, with an import | 9 | 140,677 |
| An exit by burning a claim | 9 | 121,554 |
| A payment | 6 | 59,876 |

The rows are those the steps really wrote and read, intentions among them. The batches below have no guarded input, so they write none. An input with a guard is three rows: its object, its marker and its intention.

None of the 428 accepted transactions in the suites of the kit's contracts is over the bound, nor any of 458 steps in those of the vaults. Large batches are what comes near it. The kernels still make lookups that go with this rule (Spec 03 §1.2): a payment looks for an object it never makes, and a new object looks for a marker it cannot have. Calculated at 9,030 a row, for one currency paid from one account:

| In one step | Fit with today's lookups | Fit without them | Size of the most without them |
|---|---:|---:|---:|
| Payments to new people | 17 | 32, the most there may be | about 330 KB |
| New objects | 26 | 32, the most there may be | about 330 KB |
| New units | about 45 | about 45 | about 510 KB |

**Before real money.** Until this rule is built, tested and proved, and until somebody outside this project has reviewed all this, a checked vault must not hold real money.

## 8. Versions, and changes of the rules

A vault names the kernel, the interpreter and the config it was opened for. `contractHash`, which a committee signs, is not consulted: it says what the signers ran, and here it only matters what the steps do.

* **When the away ledger changes its rules, its vaults go on under the new ones** (§8.1). *Not built: today they can only close, and the three points below describe that.* A ledger's voters, or its owner where there are none, can bind its program anew with another config or kernel. The ledger goes on, but none of its later steps can be shown at home, so no later state stands. People leave by the last one that did, and what they did since is lost.
  * **Rule for every interface:** whoever proposes such a change, and everyone asked to agree to it, is told beforehand that vaults know this ledger by the rules it changes, and that a vault will only close. `LedgerSession.propose` and `endorse` refuse it (`VAULT_WOULD_CLOSE`) unless the caller passes `closesVault`, whatever else the proposal contains. A page that shows proposals asks `strandsVault`.
  * They go by `checkable` in the config, not by whether a vault exists: the away ledger cannot see that. So a vault opened between the proposal and the last endorsement is covered. A change proposed before the ledger was checkable names the binding it replaces, and is refused once another has taken its place.
  * To change rules in good order: open a vault for a new ledger with the new rules, have people move over by an exit and a deposit, and only then stop the old one.
* **A member put out of the log** by the voters can still ask for their exit at home, and another member can carry it.
* **Home upgrading** is the more delicate case. A home whose kernel differs can no longer show old steps, and an honest poster would lose. So a change of what the kernel accepts or writes needs a new kernel name, and a home has to keep the old kernel for as long as vaults name it. If one did not, posts would fall when asked, and the vaults would close by their tips. No false state could stand.
* **Planned:** the module a vault names becomes content of home's log, so that home need not keep old kernels itself, and a change of rules is announced a set time before ([12-CHANGING-THE-PROGRAM.md](12-CHANGING-THE-PROGRAM.md) §8).

### 8.1 A vault follows the away ledger

> **Design, by reasoning. Not built, not modelled and not proved.** Today every vault closes.

**A vault follows every change of the rules that was known long enough before.** Nobody has to do anything, and nobody loses their place because a system they use was upgraded. Whoever wants to be careful says so for themselves (below). There is one kind of vault.

* **How it learns of a change:** anybody carries it an export of the away ledger's authority. It says which rules hold from when, when that change was completed, and that the authority is closed up to there. The vault then takes the next claim under the new rules.
* **What the old rules must still settle.** The vault goes over only from a state that has stood and whose time, `throughMs`, is that of the change or later, still under the old rules. So the post of that state was made after the change, and can be asked about every request made up to `includeMs` before it (§5). A committee that dates its last state early, to get past the requests, does not get the vault across.
* **A committee that is silent gets nothing.** Without such a post the vault does not go over. Its tip grows old, and it closes under the old rules.

**How long a change has to be known.** The vault's terms name the least notice. It is at least `askMs + includeMs`, four days by default. Whoever looks once every `askMs`, as somebody has to anyway (§11), then sees the change in time to ask for their exit. The exit need not be paid before the change. It is enough that it was asked for. A ledger's own waiting time is 14 days by default ([Spec 12 §4](12-CHANGING-THE-PROGRAM.md)), so its vaults follow. If it is shorter than the vault's least notice, whoever opens the vault is told so then, and not when the first change comes.

**A change with too little notice** never reaches the vault. Posts of states up to the change still stand, so exits made before it are paid. After that no post can stand, and the tip grows old. Once it is `closeMs` old, whoever has a claim in it can start closing, and after `closeMs` more the vault pays by the tip.

**"Take me out before the rules change."** Somebody can say this when they deposit or at any time later, and take it back.

* *It is an allowance held by an object.* The person gives the object leave to spend their claim on this vault. The object's contract lets anybody use it, for one thing only: an exit of the whole balance to the person's own account at home, while a change is waiting.
* So it also works while the person is away. Whoever triggers it can only send the money to its owner. If the committee leaves it out, anybody puts it on home as a request. That has to happen `includeMs` before the change.
* It needs no new kind of thing. **One fact is missing:** a contract cannot see today that a change is waiting, and from when it counts. That becomes part of what a step is run with. Home knows it from the authority's export, so a committee cannot deny it.
* It covers a balance in the person's account. What they have put into a contract leaves only as that contract allows.

**What home holds to, whatever the new rules say**

| Held | How | State |
|---|---|---|
| No more is paid out than came in | A vault pays from its own account | Built |
| No payout before its state has stood, and the vault's terms, times and bonds stay | They are the vault's, and no rules of the away ledger touch them | Built |
| No claim arises without a deposit | Home compares the facts before and after each step it is shown | To be built |
| A person's balance falls only with their signature, or by an allowance they gave | The same | To be built |
| A change of the rules changes no balance, person or device | The facts before and after are compared, in pieces | To be built |

The last three are home's own check (§8.2). A step that fails it cannot be shown, its post falls, and the vault closes by the last state that stood.

**What is left as a risk,** and what a client says before a deposit:

* *Money inside contracts.* It moves as the contract says, and new rules can run a contract differently. Home cannot tell a wrong payment from a right one there. Two thirds of the away ledger could take what lies in contracts, up to all of it. **Whoever deposits is told this in the client,** in these words: "Money you put into contracts there is not protected by" and the name of the home ledger.
* *Until the last three rows are built, that goes for everything in the vault.* **So no vault follows before they are, and no checked vault is released before that.**
* *New rules may stop people from paying or leaving.* Then their requests are refused truthfully. Whoever asked before the change is out.
* *A mistake in the new rules* harms those who stayed.

**No limit on how much may leave after a change.** It would give time, but there is nothing to do with the time: steps that follow the new rules cannot be struck. And it would hold up the people who leave as much as a thief, just when many want to.

**An urgent repair waits like any other change.** The committee can stop at once by taking no more transactions, and nothing is paid at home before a state has stood for `finalMs`. What it cannot do is leave out a thief's transaction that is on home as a request: then no post stands, and the vault closes by the last state from before the theft. A ledger that wants to repair faster sets a shorter waiting time from the start, down to the vault's least notice.

**Open: a change that is proved to be harmless.** If it is proved that the new rules keep what the vault rests on, money in contracts included, nobody needs time to leave, and the notice could be shorter. That depends on which foundation contracts get. The authority's export has room for such a proof, and nothing more is there yet.

### 8.2 Home's own check

> **To be built and proved, before any checked vault is released.** By reasoning so far.

After home has run a shown step with the away ledger's rules, it compares the **facts** before and after, by code of its own. The rules cannot switch that off. It runs for every step and not only after a change, and whoever watches a vault runs the same code.

**Facts are fixed, bytes are not.** Each set of rules brings a small module of its own, the *reader*, so that a release can still change how anything is laid out. It has two functions, and home trusts neither:

- `read(topic, key, row)`: the facts in this one row.
- `place(name)`: the topic and the key at which a fact stands.

Both see nothing else, are deterministic and have a fixed limit. If one fails or gives nonsense, the step cannot be shown. **Home takes a fact only from the row that `place` names for it.** So no fact can stand twice, and what is missing can be shown to be missing. A reader may lie about what its rules mean by a row. It gains nothing by that: whatever it calls a balance can still only fall with its owner's signature, and only what it calls a balance is ever paid at home.

| Fact | Name | What it says | If it is missing |
|---|---|---|---|
| Balance | person or contract, asset | amount | 0 |
| Object | id | holder, assets and amounts in it | there is none |
| Person | id | the last step, devices, proofs, helpers with weights, threshold, waiting time, what waits, lists to go back to | one device, the first key |
| Device | person, main key | the hash of its card, the last running number; or that it was removed | the first key: all rights, number 0. Any other: it is none |
| Permission | id | who gave it, asset, what is left, holder, until when | there is none |
| Carried out | account, id of the intention | that it was | it was not |
| Deposit taken | id of the message | that it was | it was not |
| Exit | id of the message | vault, amount, to whom | there is none |

What a fact says when it is missing is never listed as a fact.

**What a step has to satisfy.** *K* is the vault's claim on the away ledger. Home works out **from the signed body, or from the deposit, whose balance falls and whose rises, and by how much.** The rows the step changed must show exactly that. "Signed" goes by the devices in the state before. What a person has is their balance and the objects they hold, taken together.

| | Rule | The attack it is against |
|---|---|---|
| 1 | Each person's *K*, and each contract's, falls and rises by just what the body or the deposit says, plus the fee, from whom it may be taken (below) to where fees go. Nobody else's changes | Somebody signs "100 to Bob", and new rules credit the thief. Also units out of nothing, balances in a table the reader does not name, and coins held as objects moved without a signature |
| 2 | What falls was signed by a device of that person that may pay, or taken by a permission they gave, by no more than it has left | Money taken without its owner |
| 3 | A deposit taken is one that home holds, of that amount, credited to whom it names. The fact that it was taken was not there, and never goes | An invented deposit, one used twice, or one credited to somebody else |
| 4 | An exit arises only from a body or a permission's use that names it, with its amount and to whom. It never changes or goes | Another payee put into an exit, at once or while it waits to be paid |
| 5 | A body counts only for the log, the domain and the rules it was signed for, or later ones if it allows that, and not after its last minute. The device's number moves up to that of the entry, or the intention was not yet carried out and now is. That mark goes only once the last minute named in its id is past | A true payment carried out elsewhere, again, or long after |
| 6 | A person or a device changes only by an act that [Spec 13](13-people.md) §4 allows, and just as it says. That includes a step whose wait is over | A device of the committee's put in, which then signs the exit |
| 7 | A permission arises only from a body its giver signed, and says what that says. What is left of it never grows, and falls by what it is used for | A permission nobody gave |
| 8 | The step's time is not before that of the step ahead of it, and not after the time of the post at home | A thief's waiting change that is "due" at once |

* **If a body is refused, nothing changes** but the fee and the mark that it was tried. The rules may refuse what they like. They cannot carry out half of it.
* **Rule 8 is checked by home already** for the state as a whole: its time is not after the post's, and no step is after the state's (§4). It stands here since rules 5 and 6 rest on it, and home must check it for each step itself, whatever the rules say.
* **Home reads what was signed itself.** Signed bytes mean what they meant under the rules they were signed for, never what later rules make of them. Home knows two forms: the plain payment and the general one. A release of home can add another, and the away ledger can use it from then on. Otherwise new rules could take a signature under something else for a payment.
* **Fees: from whom, how much, and how often.**
  - *From whom.* If the body is carried out, from the payer it names, who has signed it too, and otherwise from its sender. If it is refused, always from its sender ([Spec 13 §8.4](13-people.md)). From nobody else, also not from somebody whose permission it would have used.
  - *How much.* No more than the ceiling. For a plain payment ([Spec 14 §3](14-TOPICS.md)) that stands in the vault's terms, and the general form names its own. A ledger without a ceiling cannot be followed.
  - *How often.* Once for each number. A step may take a fee only if it also moves the number of the sender's device up to that of the entry. A refusal that moves no number is free. Otherwise new rules could "refuse" one signed body again and again, each time for the fee, until the account is empty.
* **Permissions:** home looks at amount, asset, who and until when. It does not know the contract that holds one.
* **Contracts decide only *whether*.** The body names every output, so a contract can let it through or refuse it, and nothing goes elsewhere. New rules could still let through what a contract would refuse. That is the risk in §8.1.
* **Not covered:** a device's daily limit. New rules could let a stolen phone pay more in a day than its owner allowed, up to everything it may pay from.

**When the rules change,** the facts must be the same before and after. That is shown even if the tables stay as they are (`same`), unless the reader is the same module, by its hash. Otherwise the old bytes under a new reader would say something else. There are two passes, each in pieces of bounded size along the keys of one state that no longer changes, each piece starting where the one before it ended (§3.2):

1. *Along the old state.* For each fact in a row, the new state holds the same fact in the row that the new `place` names. The facts are counted.
2. *Along the new state.* The facts are only counted, by the same rule.

Both passes name the same two finished roots, the old one and the new one.

**The two numbers must be equal.** Every old fact is in the new state, no fact is counted twice since each has one name and one row, and there are as many new ones as old ones. So they are the same facts, and none was added. The second pass opens nothing in the old state. A piece carries the number so far, as it carries the place to go on from.

* No fact is spread over several rows. A reader sees one row, so it could not say such a fact.
* A row under a name that `place` does not give for it holds no fact, in either pass.
* A row that only a client reads, or a contract's data, is no fact. The conversion may do with it what it likes, and that is the risk of §8.1.

**A proof for all rows at once** can take the place of both passes later, for rules that bring one.

**To be proved,** for *any* rules and *any* reader, also ones that somebody made up to steal: if every step and every change from a state that stood to a later one passes this check, then

1. exits and all that is left in balances and objects never come to more of *K* than the deposits taken;
2. whoever signed nothing, gave no permission, and whose list of keys has no step in between, has at least as much of *K* in the later state as in the earlier one, and the same devices;
3. whoever signed loses at most what they signed, with the fee, and it reaches whom they named;
4. each signed body took effect at most once;
5. two passes with equal numbers mean the same facts.

**The marks of what was carried out** lie in two halves by time, and the older one is emptied with one write ([Spec 14 §3](14-TOPICS.md)). Then a step does not show each mark that goes. So each half is a fact of its own, with the last minute of all marks in it, and it may be emptied only once that is past. A mark cannot be put into a half whose last minute is before its own. *To be tested:* something carried out just before a change of the rules is not carried out again after it.

## 9. Privacy

* **Without a dispute,** home sees roots, times, the number of steps, exits, and requests someone chose to make. Nothing else.
* **A step's answer** shows that whole transaction: who signed, what moved, to whom. Its witness also shows the rows it touched and, for their neighbours in the tree, account ids and hashes of values. A balance is easy to guess from its hash. Account ids should therefore be random and different on each ledger.
* **Putting a member out** gives a private ledger a new state key for what is written once the group's next key is in use, and leaves its root as it is. Since the root then depends on that key, it is in use only after a quorum of those who sign roots has said that they hold it. Otherwise one member could start a key, give it to nobody, and stop the ledger. Each place keeps the key it was last written under. If everything were blinded anew instead, the root would change without a transaction. Home could not tell that from a false step without being shown the whole ledger, so removing one member would close the vault for everybody. A former member can still test guesses at what they already saw, and at nothing written since. *Being built with the state tree, not there yet.*
* **Who has an account.** With the state tree a neighbour is no longer an id but the hash of its key, and in a private ledger its value stands under a blind. That hides receipts, requests and markers, whose keys nobody can guess. It does not hide `accounts`: the key is a principal and a resource, so whoever is shown a step that opens an account, and knows both, can test whether a neighbour is that person's account in that resource. The same goes for `definitions`, `supply` and `programs`, which say less. No blind helps against it, since the place itself is the hash. Only ids that nobody outside knows do.
* **All steps** shows everything since the state the post starts from.
* **Who may cause that.** A vault's terms may name a `gate`: a key that must sign every question. The members of a private ledger share it, for example derived from the key their log is encrypted with. A member who forces a disclosure could have published the same things themselves. The gate never changes, since a member who could replace it could lock out the honest one; so somebody who left can still ask, at the price of the fees.
* With no gate, anyone with the fees can ask. That suits a public away ledger.

## 10. Who watches

A watcher needs the away tables at the tip, the steps since, the gate key if there is one, and the fees for a question. For each post it compares the root with its own at that time:

1. **The same:** nothing to do, whatever the claim says.
2. **Steps it does not have:** ask for the data.
3. **A step that does not follow:** ask about that one (`firstFalseStep` finds its number), and strike the post when its time is up.

Someone must do this at least once every `askMs`, and come back after `answerMs`. Asking and striking can be done by different people. `History` (`packages/ledger-program/src/history.ts`) keeps the states and steps, makes claims, and makes the answers. A watcher who lacks nodes of its own is told so and does not take that for a false step.

**A host that does not read the ledger,** such as Namlu, can watch home for its users, which is where everything happens. A member's device leaves it the roots it has checked, and a signed question for the case that a post brings another one. The host then tells the member. What it cannot do blind is tell a false state from one the member's device has not seen yet. With the group's consent, a watcher that holds the ledger's key does the whole job.

## 11. What a vault then guarantees, and what it rests on

> **If someone watches, a vault pays out only what the away ledger's own rules produced:** exits and balances in states reachable from its genesis by steps the kernel accepts, and deposits that no such state had minted.

**What the vault rests on, plainly.** Whenever a post claims something false, one person must ask, within `askMs` after its time began, about a step of it that nobody can show, and somebody must strike the post with that question before `finalMs` is over. A post's time begins when it is made, and once more when all its steps are shown. If that fails once, for one false post, everything in the vault can be taken, just as from a signed vault. No proof and no bond replaces that person. A group that cannot name who it is has a signed vault with a delay.

In Lean this assumption is `Watched`, and it is about time alone: when a post is used up whose time has run for `finalMs`, and for some step of its claim nobody has evidence, then someone used up a question about such a step *before those `finalMs` were over*, and not by taking it back. It says nothing of what a vault does. That no vault goes by a post earlier is proved, not assumed (`stood_in_time`).

What is not in Lean is the way from there to a habit: that whoever looks at least once every `askMs`, asks at once and strikes after `answerMs`, keeps that promise. It follows from `askMs + 2·answerMs ≤ finalMs` and from the guards letting such a question and such a strike through, which is tested.

**Also assumed**

1. *Home works:* its replicas run the program as written, and its order becomes final. **Whoever decides home's finality can keep a question or a strike out,** and is trusted for that. A move that arrives late with an earlier time still counts as long as home's cut is open, so `askMs` and `answerMs` must be far longer than home's slack (ten minutes) and than people are offline. The author of a post, a question or a request writes its time, and the contract takes one within ten minutes of home's. So a deadline that starts from there can be up to ten minutes earlier or later than people think.
2. Nobody finds a collision of SHA-256, and ML-DSA-65 signatures are not forged.
3. The depositors checked the genesis and the rules.

**Not assumed:** anything of the away committee; that posters or other askers are honest; that home's committee signs only true states about deposits.

**Not guaranteed:** that a payment away is not dropped before a state with it stood (§5); that an exit can always be forced, until the rule of §7.2 is built; and that posts are made. Without posts the vault closes by its tip.

**All of this is about one set of rules.** For a vault that follows a change (§8.1), the theorems below hold up to the last state under the old rules. After it they hold for the new rules, and only as far as those deserve it. To be proved for following: a vault goes over only from a state that has stood, whose time is not before the change; a request made `includeMs` before the change was carried out or refused by the old rules; and home's own check holds in every state a vault pays by.

### 11.1 Proved

About the very programs the kit ships (`Checked.lean`; `conformance/golden-vectors.test.ts` compares the bytes), and the kernel as Lean has it:

| Theorem | Says |
|---|---|
| `claim_true`, `false_claim` (`Disputes.lean`) | If somebody has evidence for every step of a claim, the rules lead where it says. If they do not, there is a step nobody has evidence for |
| `refused_by_rules` | What `Refused` finds, the rules refuse, or the transaction is too large, or takes from home what home cannot look up |
| `found_itself` | A finding a predicate sees was found by this ledger, on evidence, and signed by nobody |
| `so_was_held` | An object of its own that a ledger lets pass, one of its states held |
| `vault_waits` (`CheckedProofs.lean`) | By the vault's guard alone: its tip changes only as its founder begins, or by a post for this vault, on its terms, whose time has run for `finalMs` |
| `post_waits` | By the post's guard alone: if any vault goes by a post where it is used up, its time has run for `finalMs`, and it is gone, neither struck nor shown |
| `stood_in_time` | The same over every history that began as it should |
| `stood_true` | A vault's tip follows by its rules from the state its founder began with |
| `pays_by_the_rules` | Every payout is of a row in such a state |
| `omitted_refused` | A question about a request that was answered in time was answered by a state that refuses it |

**They assume** `Watched`; that this ledger runs its rules and looks for findings itself, and the programs under the kit's references are the kit's (`Fair`); that the hash has no collision among what is hashed in checking the evidence somebody has (`Judge.Apart`); that home starts with no posts, no tips and nothing used up (`Begins`); and that fresh ids do not collide.

**What somebody has.** Every hash has collisions, since it makes 32 bytes of inputs of any length. So a theorem that assumed there are none would say nothing about any ledger. What is meant is that nobody finds one. In Lean a judge comes with a set of evidence, `known`, and both "can be shown" and the assumption about the hash speak of that set alone. The theorems hold for every such set, so it may be all the evidence anybody ever came up with, after seeing the claims and everything before.

**Not proved:**

* That the guard lets a strike through when it should. `checked.test.ts` tests it.
* Whether a finding holds. Lean's kernel takes that as given (`Findings.holds` in `Kernel.lean`), and its oracle says that none does. So in the comparisons with Lean no finding ever stands. What each finding needs is compared between the TypeScript kernel and Rust alone, in `judge-parity.test.ts`, and for one large one in `work.test.ts`.
* That `judge.ts` does what Lean's `Judge` does. The kernel and the guards are compared step by step with Lean, the judge was only written after it by hand: the oracle has no witnesses.
* Anything about the claim's policy on the away ledger, or about a watcher.

**That the theorems say what matters** was tried by putting errors back that a review had found in the code, one at a time. Each time a theorem no longer holds, and there is a counterexample. For the first three it is proved in Lean, for the last the kernel accepts it:

| Error put back | What fails | Shown instead |
|---|---|---|
| A finding that somebody signed passes for one the ledger made | `found_itself`, and with it all three main theorems | With a signature on it, no evidence is asked for |
| A witness that cannot be read counts as a refusal | `refused_by_rules`, and with it `omitted_refused` and the others | With garbage for a witness, any transaction counts as refused |
| An object home has used up may be shown as saying something else | `so_was_held`, and with it the main theorems | Any object at a used-up version passes |
| The vault does not look at a post's time | `vault_waits`, and with it `stood_true` and `pays_by_the_rules` | See the next row; the post's guard alone still refuses |
| The post does not look whether a vault goes by it | `post_waits`, and with it `stood_in_time` | See the next row; the vault's guard alone still refuses |
| Neither does, as in the reviewed version | all of these | Both attacks of row 29 are accepted, and the vault then pays by the false state |

The fourth error had passed all proofs. `Watched` then said that a question was used up "before a vault goes by the post", without a time. That is true of no person, who can only promise to look every so often, and it hid that a vault could go by a post at once. An assumption about people has to be something a person can do.

### 11.2 When two things happen in one transition

A guard judges one input or output, but a transition may hold many. Where a guard leaves something to another one, or counts what that one counts too, a transition that does both can pass although each is refused alone. So this was gone through for every pair of branches of all guards here.

| Together | May it be? | Who sees to it |
|---|---|---|
| A vault goes by a post, and the post is struck or shown | No | Both guards, each by itself (row 29) |
| A vault goes by a post, and questions about it are taken back | Yes: the post's time is up, and each question says who is paid | The question's guard, by its own times |
| A vault goes by a post, and its poster takes it back | It is the same thing: the bond returns once, to the poster | The post's guard |
| Two posts, one vault | No: a vault has one successor and one tip | The kernel, and the vault's guard |
| One post, two vaults | No: the post names its vault | The vault's guard |
| Two vaults, each with a post of its own | Yes | Neither sees the other's |
| A vault begins or starts closing, and goes by a post | No: each allows only its own change | The vault's guard |
| A vault is handed over, and anything else happens to it: it goes by a post, begins, starts closing, pays, or takes a deposit | No: with a handover among the statements the guard allows that change alone, and a payout or deposit reads the vault, which the handover uses up | The vault's guard, and the kernel |
| A vault is handed over, and a post about it is struck, shown, asked about or taken back | Yes: they do not touch each other. A post for the old committee can no longer stand, and its poster takes the bond back when its time is up | Each guard, for its own |
| Two vaults are handed over | No: all statements must say the same handover, and that names one vault | The vault's guard |
| A handover, and a statement about something else | No, for the same reason | The vault's guard |
| A signed vault is handed over while it closes | Yes, and it is one step: the state the handover names counts as shown. It cannot also be shown another one | The vault's guard |
| Two answers, or an answer and a strike, for different posts | Yes: every payment names the one input it settles | The kernel's allocation |
| A question is answered, and the post it asks about is struck or gone by | No: an answer reads the post, the others use it up, and no object can be both | The kernel |
| A post is shown, and another question about it is overdue | No: an overdue question allows no post after it | The question's guard |
| A post is shown, and a question about its data is taken back | No: the asker cannot take it back so early | The question's guard |
| A payout or a deposit, and any change of the vault | No: both read the vault, a change uses it up, and no object can be both | The kernel |
| A payout, and anything done with a post or question | No: a payout has no input but the ticket or the deposit it pays | The payout's guard |
| Two payouts | No: one account gives, for one row | The payout's guard |
| A payout and a deposit into the same vault | No: a deposit asks that the account gives nothing | The deposit's guard |
| Two deposits | No: a transition has one message, as much as was paid in | The deposit's guard |
| A deposit, and money another guard has paid into the vault: half a bond, a fee, a hold, an escrow | No | The deposit's guard: nothing here may settle anything (row 30) |
| A ticket is sold and paid | Yes: whoever held it before is paid and must sign, and the ticket goes on to the buyer for later exits | The payout's guard, and the ticket's |
| An exit under the guard of the signed vault, and one of the checked vault, for one burn | Yes. A vault reads only its own kind, and the claim's policy mints for one vault alone. So only someone who pays into a second vault that names the same claim can lose, and their deposit would never have been minted anyway | Whoever deposits compares the vault with the genesis (`matchesFrom`, assumption 3 of §11) |

**A search beside the table.** `checked-meeting.test.ts` lets three vaults, true and false posts, questions, tickets, deposits and handovers meet, at nine times from the first hour until a vault is closed, one of them just after a handover. It tries every move alone, every payment to somebody else, every pair of moves that touch anything in common, and one in ten of the others: some 7,900 transitions. Then it draws three or four moves at once at random, for a second at each time, or for as long as `MEETING_MS` says, from `MEETING_SEED`. What was accepted is judged by rules of its own and not by the guards': a tip changes only by a post whose time is up; whom a vault believes changes only by three of the four members it believed, for it, in turn, and nothing else about it changes then; money that is nobody's stays; a vault pays by its tip, what is owed, to whom it is owed; nothing is used up without a reason. In the reviewed version it finds rows 29 and 30 within the first two of the nine. It found nothing else. Run for longer, 52,356 transitions of three or four moves from three seeds, of which 382 were accepted, showed nothing wrong; in the reviewed version 11,397 of them showed both rows again, in eight combinations, each of them a pair the search knew already with a third move beside it. So such a search sees holes of this kind, but few of its draws are accepted at all. It is no proof.

`bridge-meeting.test.ts` does the same for the signed vault: two of them that close, open again, are handed over by three members, by half and by others, pay, take deposits, and are owed money by a hold. There every pair is tried, and the test names all that may happen in one transition: any one change of a vault, and beside it at most that somebody releases a hold, which pays into a vault and asks for nothing.

## 12. Attacks considered, and who found them

*Design*: thought of when this was designed, 1–11 by the lead and 12–16 by the author. *Review*: found by the lead's review in the first version of the code; each has a test. *Audit*: found by the author's own search afterwards for the same kind of error, through the judge, the kernel's catches, all guards and all pairs of them (§11.2).

| # | Attack | What stops it | Found by |
|---|---|---|---|
| 1 | Sign a root, withhold the steps | *Data* must be answered or the post falls. After it is, everyone has another whole round | Design |
| 2 | Invent a role, a config, a time | §4: rules by hash, holders by name, time bounded on both sides | Design |
| 3 | Leave out or reorder | Trusted until a state stood (§5). An omitted transaction can be forced by a request | Design |
| 4 | Another genesis, another kernel | Genesis root and rules are in the vault; a kernel home does not have shows nothing (§8) | Design |
| 5 | A step too large to check | The poster cannot show it and loses. Honest ledgers refuse such steps (§7) | Design |
| 6 | Dispute one's own false post and lose | Ends that question only. Others run beside it, and half the bond is lost (§6.1) | Design |
| 7 | Backdate a move, or arrive late | An answer is accepted only before its time is up and a strike only after, so no two moves race. The windows are far above the slack | Design |
| 8 | Stall with cheap questions | A post's time does not depend on them, but for one more round after *Data* | Design |
| 9 | Crash or split home's replicas with a bad witness | "Not found", the same on every replica (§3) | Design |
| 10 | Use a state that later falls | Nothing is paid but from the tip. A chain falls with the post it rests on | Design |
| 11 | A false import inside a step | Home checks its own objects itself; other ledgers are trusted as the away rules say (§4) | Design |
| 12 | Win the race for a post's version, so that no question gets in | Questions only read the post | Design |
| 13 | Post on a state nobody knows yet, and let the time run out first | The post it rests on must exist already | Design |
| 14 | Date a state just before a request was due, for ever | A request is due by the time the *post* was made at home, and a posted state is at most `includeMs` old | Design, Review |
| 15 | Kill an honest post by using it up with something else | A post is used up only by standing in that vault, by a strike, by showing its data, or by its poster after its time | Design |
| 16 | Keep starting to close, so that no deposit gets in | Closing needs a tip that is `closeMs` old | Design |
| 17 | Sign a finding instead of having it found | The kernel and the guards refuse a finding with signers | Review |
| 18 | Answer *Omitted* with a witness that cannot be read | Only the kernel's own refusal is one | Review |
| 19 | Pass off a used-up home object as one that said something else | Markers keep the hash of what was used up | Review |
| 20 | Sign a state long after its last step, so that later steps count as too early | The claim carries the clock of its steps | Review |
| 21 | Fill the leaves a step touches, so that home runs for a quarter of a minute | The bound counts bytes and not rows (§7) | Review |
| 22 | Have the log's authority give out roles that the rules do not name | A binding with both `checkable` and `roles` is refused | Review |
| 23 | Strike one's own false post first, and lose nothing | Half of the bond goes into the vault | Review |
| 24 | Strike a post and let it go on as another | The guard of the post itself forbids a successor, too | Audit |
| 25 | Make a watcher take its own missing nodes for a false step, so that it asks in vain | `firstFalseStep` tells the two apart | Audit |
| 26 | Hide a fault of the host behind "not in that state" | An import's proof is refused only for an error of its own decoding; others are thrown on | Audit |
| 27 | Fill the tree around somebody's rows, so that their request is too large | **Open until built:** a step counts as what it could take at most, so neighbours do not count (§7.2) | Audit |
| 28 | Have the voters change the rules, so that everyone's money can only leave by an old state | Nobody proposes or agrees unawares (§8). With §8.1 the vault goes on instead | Audit |
| 28a | Have the voters change the rules, so that they pay the vault out to them | Home's own check of balances, persons and devices, the notice, and the way out for whoever asks for it. **Open until built,** and money inside contracts stays at risk (§8.1) | Design |
| 29 | Post a false state, and use the post up, by showing its (false) steps or by striking it oneself, in the very transition in which the vault goes by it, long before its time | The vault looks at the post's time itself, and a post that is struck or shown lets no vault go by it. Before, each guard relied on the other | Review |
| 30 | Count the half of a bond or fee that goes to nobody as one's own deposit, and so lose nothing by rows 6 and 23 | A deposit is refused if anything paid in the transition settles something else. The signed vault had the same gap for whatever another contract owed it | Audit |
| 31 | Request a transaction so large that `Carried` can bring it, and `Refused`, which needs the rules beside it, cannot. No honest post could answer, so each would be struck, for its bond | A request takes no more than a transaction of the ledger may (§7.1) | Review |
| 32 | Ask more different questions than home can answer in `answerMs` | Only the price: §7 says what `fee` has to be | Review |
| 33 | Hand a vault over to a committee of one's own: as an administrator of the other log or a former holder of that role, as a single member, or as half of the committee | Only more than two thirds of the weight of the committee the vault believes can, for this vault, once (§6). Before, one holder of a role could announce it | Review |
