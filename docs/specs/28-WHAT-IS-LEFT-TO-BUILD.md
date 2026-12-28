# What is left to build

Status: design of 27 December 2026, asked for by the owner. **Nothing on this page is built** unless a line says so. Steps 1 to 3 of §10 are, and have moved to the specs that own them. It was written from the code of both repositories.

This page has one design for everything that the other specs still leave open, in the order in which it gets built. **It is meant to become empty.** What is built moves into the spec that owns it, in the same commit, and goes from here. Where this page and another one differ about something unbuilt, this one holds. §12 lists where it decides something anew.

> **Owns,** until they are built: the share of a person (§5); the rows of `hidden` (§6); the controller of an account (§13).

## 1. In short

| | Today | Then | § |
|---|---|---|---|
| **Rules, book, contracts** | *built:* three layers of topics, each with its own program and state | | 2 |
| **Vaults** | judge the book and the contracts alone (*built*). A request can still be stopped by the away ledger's rules | nothing that the rules say reaches them, modelled and proved | 3 |
| **Laws** | Chronolog's, for whole programs (*built*) | each belongs to a power, goes down the tree, and is proved or tested | 4 |
| **What somebody may write** | nothing holds anybody back but the right to write | a share for each person, that gets smaller when it is busy | 5 |
| **Hidden payments** | a design with open ends | a contract, `hidden`, below the book like any other | 6 |
| **Persons known only by a name** | a design | Chronolog's people. A name in a ledger is a person like any other | 7 |
| **Accounts** | a key can only sign, so an allowance locks money | an account has a controller: its key, or a program at the same id | 13 |
| **The rest** | in twelve specs | §8, each with where it goes | 8 |

**Three rules for all of it**

1. *Nothing old stays beside the new.* Each step names what it deletes and is done once none of these names is left in the code, the tests and the specs.
2. *What isn't about money is built in Chronolog,* for every program (§9).
3. *A problem with the design changes the design.* No exception, no flag.

## 2. Rules, book and contracts are topics

*Built.* Where it stands now:

| | |
|---|---|
| The tree of topics | [05 §1](05-AUTHENTICATED-STATE-AND-WITNESSES.md) |
| The entry, what is signed, the order of the checks, prices, where each earlier form went | [03 §2](03-RESOURCES-AND-AUTHORITY.md) |
| What a contract is asked and answers, how it is written, its parts, why its program stays | [04](04-PROGRAMS.md) |
| The messages of each layer | [11 §2](11-BATCH-PROGRAMS.md) |
| How large a step is | [07 §7.2](07-DISPUTES.md) |
| What is proved | [03 §6](03-RESOURCES-AND-AUTHORITY.md), [07 §8.5](07-DISPUTES.md) |

**What came out otherwise than it was planned:**

- *What isn't told isn't written.* Rules that are told nothing get null and not an empty record, and an entry names the book's program and needs only while two books are announced. A plain payment is no larger than before because of it.
- *What the book tells the contracts is at most 960 KiB,* not 1 MiB, since the runner's own words lie beside it. The largest entry that the form allows is tested against it.
- *All of the book's own checks that can fail come before a contract's work is taken for good.* It settles what is its own before the rules hear of it.
- *A module starts with 320 KiB of memory* (`crates/door`). Clearing Rust's usual 1 MiB took longer than most entries reckon.
- *The laws on parts of a contract* aren't there yet (§4.2, part 2). Until then the fund counts by itself what its checkers signed. That goes with step 6.

**The bar was:** a plain payment no larger than before, and at most a fifth more time. It is a byte smaller and faster ([COSTS.md](COSTS.md)).

## 3. A vault checks the money book alone

### 3.1 What it goes by

*Built:* [07 §3](07-DISPUTES.md). A step is what the book did with one input. Home judges it with Chronolog's `judge` for one layer, and the root is that of `book` with all below it.

### 3.2 An exit that home was asked for

An exit can be asked for at home. A post then has to carry it out, or show that the **book**, or a contract that it asks, says no. That the rules said no is no answer.

*Not built.* **The stock rules have to let it through, whatever they would say otherwise.** If they didn't, no honest post could exist, and *one* frozen person could close a vault for everybody by asking. A ledger that others check names its home in its config, and its rules refuse nothing that is shown to stand there as a request.

- **A freeze away doesn't hold up an exit.** Whoever has to be able to stop money that has its home elsewhere freezes it there: the exit is then paid into a frozen account. This changes [13 §6.4](13-people.md).
- **The share of §5 must not hold it up either.** Any member can enter it, and `includeMs` is at least three windows.
- *If the rules refuse it all the same,* the vault closes by the last state that stood, and people are paid by that.

### 3.3 When something changes

| Changes | The vault |
|---|---|
| The rules, their config, who governs or orders | notices nothing |
| A contract's program | goes on, if the change stood in the state for the whole notice. Else that step is false |
| The book | doesn't follow. By default it closes by the last state under the old one, which has to have been posted with its data and no open question. Its terms may name the next module, after a notice of at least `askMs + includeMs` |

*Built,* but for terms that name the next book: `strandsVault`, `closesVault` and `VAULT_WOULD_CLOSE` ask only whether the book changes, and no claim names the rules.

### 3.4 Before real money

1. **A model,** `formal/tla/BookAlone.tla`: rules that answer anything, signers who all lie, a book that is exchanged with and without a notice, data that isn't shown, exits that are asked for. What must hold: nobody is paid twice; whoever asks in time is paid or shown the book's no; the vault never pays more than it took in. Each rule of this section has a configuration that leaves it out and has to fail.
2. **`false_claim`, stated anew** for these steps: a claim with a false end has a step that nobody can show ([07 §11](07-DISPUTES.md)).
3. **Two attacks from the outside, as tests:** the members vote for rules that pay the vault to them, and for a book that does.
4. A review by somebody else. That is for the owner to arrange.

## 4. Laws go down the tree

The design is [17 §13](17-LAWS.md). This section says how it is cut and what it replaces. **All of it is Chronolog's,** for apps and contracts alike.

### 4.1 The rows

```text
law     hash of { checker, asks: [before, after], shell: null | Id, of: "answer" | "whole" }       Chronolog's `Law`, the one name for it
shown   { program, law } → { by: proof | claims | lemma, from: null | Id, atMs, convicted: null | atMs }
kind    { place, who, atMost, laws: [law], tested: bool, sends: [command], below: [place] }
```

- *`program`* is everything that decides what it does: module, export, imports, interpreter and config.
- *`of: "whole"`* is a law about more than one answer. It can't be tested, only proved.
- *A row's laws never change.* Another law is another row.

### 4.2 Four parts, each of use by itself

| | What | Replaces |
|---|---|---|
| **1. Shown.** *Built* | One way to let code in: *run the checker here, or take so many claims of so many people*. Claims are counted at the entry's place, for good. A hash is said first and shown later, so that nobody copies. `L + 1` can convict | `admission.rs`, the letting in of `release.ts`, `laws.ts` of the kit |
| **2. Kinds** | A topic says what it takes below itself, and under which laws. The runner compares rows when something begins or is exchanged, and never at an ordinary write | the ledger's `programs: open \| genesis`, the fund's shell |
| **3. Tested** | Where `tested` is yes, the topic above runs the law on each answer and takes a no as a refusal. The entry pays | – |
| **4. TypeScript** | LemmaScript writes a program out for Lean, and the statement comes from the law and never from comments in the file | Dafny (§8) |

- **A way out** belongs to the thing that needs one, is named when it begins, and stands in its row. It answers once the program is convicted. A contract that asks its parts needs none ([04 §6.1](04-PROGRAMS.md)).
- **A program that rests on a law** names the power, and the power can't drop that law while it does. It counts only what began since the law was there.
- **Part 4** needs `Uint8Array` in LemmaScript's Lean output, as an array of bytes whose reads are shown to be within it. The way from Lean's text to terms that the small checkers read takes all of Lean, so it is a pinned derivation that claims vouch for. The first program is the fund's strategy, in TypeScript beside the one in Rattle.

### 4.3 To be proved and measured

- *In TLA+ or Lean:* a program keeps every law that it began under and every one that holds for all from a day on, whatever was set or taken away in which order; and what a proof rests on holds of every child, or the child answers by its way out.
- *Measured:* one law and sixteen, at letting in and at each step, proved and tested.

## 5. A share for each person

**One limit on the right to write, for every app, in place of fees.** Built in Chronolog, and it replaces what is there for guests: `perKey`, `perAccount`, `perDomain`, the newcomer's limit, `allowance.rs`, and the count of 256 entries that came to nothing. The ledger has no part of it.

### 5.1 The rule

Time is cut into windows. What an entry counts follows from its bytes: all the fuel that it names, used or not, and its size.

```text
share: { windowMs, room, most, least, others, hidden, bytesPerUnit }

asked(p, n)    all that person p asked for in window n, also what was refused
filled(c, n)   the sum over all p of min(asked(p, n), c)
cap(n)         most                                             if filled(most, n − 2) ≤ room
               the largest step c with filled(c, n − 2) ≤ room   otherwise, and never below `least`

an entry of p in window n counts if what p had taken in n before it, with this one, is at most cap(n)
```

- **While there is room, only `most` holds.** When it is busy, the heaviest users are held first, and whoever asks for little notices nothing.
- **Whoever asks without end counts as one full share.** So nobody makes others' shares smaller by asking for more, and what was refused can be counted without harm.
- **It goes by the window before the last,** which nothing changes any more: a window is at least as long as an entry may come late. So a late one never changes what became of another in a later window.
- **`least` is never taken from anybody.** It has to be enough for a payment and for an exit (§3.2). Otherwise a crowd could keep people's money in.
- **An entry past the cap isn't lost.** It waits on its device and goes out again in the next window, as a guest's does today.

### 5.2 What is kept

| Row | Holds | Written by |
|---|---|---|
| `use/<person>` | the window, what was asked, what was taken | whoever writes. It is their own |
| `step/<window>/<k>`, 64 of them | how many people came into this step and left it, and with how much. Four numbers that only grow | whoever's sum gets into another step. Only adds, so nobody waits for anybody |

The 64 steps are fixed whole numbers, each some 19% above the one before. `filled` at a step is exact from these rows, without looking at any person. **The runner works out the cap once for each window** and keeps it. It can be made again from the state at any time, so it is no state itself.

### 5.3 Who is a person

- **The account that the log knows,** over all its devices. The entry's own author is charged, never somebody named in it.
- **A key without an account** shares one share with all like it, `others` times as large as one person's. Strangers can crowd out strangers, and never a member. That is why anybody can be let in at all.
- **A name (§7)** is a person once it has shown its proof for the season.
- **A hidden payment has no author.** All of them together have the share `hidden`. How many somebody can make is bound by numbers of which each person has only so many a day (§6.4).

### 5.4 What it doesn't do

- A sudden crowd is held only two windows later. `most` has to be low enough for so long.
- Somebody with many accounts has many shares. What stands against it is who lets people in.
- *`room` is a number that the governors set,* by what the slowest device that votes can do. The benchmark says it for a device.

### 5.5 To be shown before it is built in

- **A model,** `Share.tla`: a late entry in window *n* changes nothing in *n* + 1; nobody's share falls because one other asks for more; whoever stays below `least` is never refused.
- **A simulation** of a quiet ledger, a crowd that comes at once, and one that asks without end: what is taken in, and how much the cap swings from window to window.
- **Measured:** an entry's cost with it and without.

### 5.6 A reward, if a group wants one

A contract `lot`: whoever likes pays into a pot, and once in each period it goes to one of those who were there. The number that draws is the one that already draws voters (Chronolog's `member-draw.ts`), shown with the list of who was present. It costs one entry a period. It is only roughly fair, and that is wanted: exact pay for work done would cost more than the work.

The same number settles equal bids in an auction ([17 §12](17-LAWS.md)). So drawing is one base in plain Rust, whose law is proved: everybody present has the same chance, up to the remainder.

## 6. Hidden payments are a contract

What people do and see is [13 §3 and §4](13-people.md): money is made ready beforehand with a proof, and paying is a signature. **What is new: it is no part of the kernel.** `hidden` is a thing below the book.

### 6.1 Why a contract

- **The bound on a broken proof comes for free.** What lies in `hidden` is its balance in the book, for each asset. No more can come out than went in, whatever its program answers, since that holds of every contract.
- *Nothing in the book or the rules knows of coins.* A ledger that wants none has none, and one that wants a better form later opens another beside it, and people move over.
- *It is on by default:* the stock genesis begins it. As long as §6.6 isn't met, no genesis does.

### 6.2 Its state

| Row | Holds |
|---|---|
| `seat/<person>` | the digest of the secret that changes, or empty; that of the one that stays, written once; the hidden limit; its number in the list |
| `seats`, `coins` | two lists with a root each, 64 and 32 bytes a place |
| `new/<id>` | a coin or seat that isn't in its list yet |
| `roots/<n>` | the last roots of both lists, each with its time |
| `mark/<id>` | a coin that was spent. For good |
| `ready/<day>/<id>`, `pass/<day>/<id>` | used today. Gone after the day |
| `purse/<key>` | what was made ready: values, passes, the way back |

- **Anybody can `gather`:** that entry puts what is `new` into the lists, by id, up to so many at once, and writes the new roots. Making a coin is an add, so payments don't wait for each other. *This replaces the list that was to be worked out at each batch or closing,* which no program can do for itself. It works in every order.
- **A proof rests on one of the kept roots,** 5 minutes old at the most. That bounds how long a stolen phone can still make purses.
- **What comes in** is an ordinary payment to `hidden` with a sealed name beside it, and what goes out an ordinary answer. An asset that can be frozen is refused; its id says so.

### 6.3 Who checks a proof

**Combining many proofs into one is off.** It was tried: checking one payment inside a proof takes some 7,000 hash steps, and even for eight payments it would take minutes and tens of gigabytes (Chronolog's `PROOFS_BY_DESIGN.md` §10.6). [13 §4](13-people.md) still counted on it.

**A proof is let in like a program (§4.2, part 1):** a device checks it itself, or takes the word of the group that was drawn for it. The contract is told "this statement was shown", as it is told rows of another log. The proof stays until nothing that rests on it can be disputed any more, and a wrong one convicts everybody who vouched for it.

- *The group is drawn among those who say that they check,* and is as large as it has to be for that pool and not for all members.
- *A ledger that others check offers no hidden payments at first.* Home would have to check a proof of about 0.3 MB inside a step. Whether that fits is measured later.

### 6.4 How often, without knowing who

Two marks bind it, and neither says whose it is. *Built: neither.*

- **Paying** opens the purse's pass for the day, H(own, day, *j*), with *j* below the person's hidden number. Taken twice, it is refused.
- **Making ready** shows H(own, "ready", day, *k*), with *k* below the same number. *New here.* The circuit had 243 of 256 steps, and this takes one mark and one comparison. Without it somebody could turn their own coins over all day, and each time others would check a proof.

With *A* accounts somebody can make 2 · *A* · number of these a day and no more. All hidden acts share the share `hidden` (§5.3). If it is full, the next window takes them.

### 6.5 What else is dropped

- **The ledger's fee in the proof.** There are no fees.
- **Confidential rows** ([26 §2](26-CONFIDENTIAL-MARKETS-AND-SOLVERS.md)): a second way to hide amounts, with an envelope, a proof and marks of its own. *What is lost:* an amount that nobody sees in a row with terms, whose owner everybody sees. A contract sees money once it has come out.
- **Private messages between logs** ([27, part B](27-FLAT-SEALED-ENTRIES.md)), with its own envelope, keystream and five hashes. Whoever wants to cross unseen pays out of `hidden` to a key used once, crosses by the bridge, and has the claim paid to a sealed name on the other side. *What stays visible:* that somebody crossed, when, and how much. So amounts should be round.

**One hidden thing is left: the coin.**

### 6.6 Before any ledger offers it

1. The seat in two halves, with its number in every mark, and all forgeries tried again (`PROOFS_BY_DESIGN.md` §10.7, steps 1 to 3).
2. The purse with the mark of §6.4, and again.
3. Vectors for the new uses of BLAKE3 in Rust, JavaScript and Lean.
4. The base of the contract proved: a coin is spent once, a purse once, a pass once; `back` and the rest go to whoever made it ready, by what the proof says.
5. A removed device, all devices lost, a phone in somebody else's hand: each tried from beginning to end.
6. Times on real phones.
7. **A review from outside,** of the circuit and of what it hides. Until then it is offered nowhere and nothing is called private.

## 7. Persons known only by a name

The design is Chronolog's `PROOFS_BY_DESIGN.md` §10, and nearly all of it is Chronolog's to build: the list of the admitted that is closed once a week, the proof "my mark in this place is M", one row for each mark, the season of four weeks, the box for the secrets.

**The ledger needs only this,** and has no table for names:

| | |
|---|---|
| A name pays, holds and signs | it is a key like any other. Built |
| **Its money never rests.** Taken off the list it loses its vote, its place among those who validate and its own share, and never its money | Without a share it counts among the keys without an account (§5.3). *That answers [13 §5](13-people.md): how somebody who was taken off still gets an entry in.* Strangers may crowd it for a while, and nobody can shut it out |
| One device key that all devices of the person can work out | no account of several, so nobody sees how many devices there are |
| Several names of one human | pay each other in coins only. The kit warns otherwise |
| Before the first payment to a name | the app says that whoever loses all devices and the code loses the money too |

*One name for each person and place, unless the place says otherwise.* With more, a vote or a share can join two of them.

**Condition:** the search for links (§10.7, step 13 there) finds nothing, and the review from outside is done.

## 8. The rest, spec by spec

*Where: **L** here, **C** in Chronolog, **T** in Tendriller, **–** not built and taken off the list.*

| Spec | Open | What becomes of it | |
|---|---|---|---|
| [00 §5.1](00-CHRONOLOG-REFACTORS.md) | Replacing a lost voting key by its account | a condition on the person's row: any device asks, any other can stop it, then it holds | C |
| | Vector instructions for contracts | let in those that give the same bits everywhere, if a contract needs them | C |
| | Votes by tag on ordinary pages | only if measured to matter | C |
| [00 §6](00-CHRONOLOG-REFACTORS.md) | Which parts of the domain's record may change once it holds value | all, by the rules' process and its notice. What people rely on is said by that process ([04 §6](04-PROGRAMS.md)) | L |
| | A market for fees, rollups, one public main net | off. The first is answered by §5, and nobody asked for the others | – |
| [03 §6.2](03-RESOURCES-AND-AUTHORITY.md) | The Rust rules aren't proved | how the book strikes a deal is ([03 §6.2](03-RESOURCES-AND-AUTHORITY.md)). The rest stays compared | L |
| [04 §7](04-PROGRAMS.md) | Checkers of a result drawn from all who are there | the same letting in as §4.2, part 1, over a drawn group. `ResultChecker` and its fixed list go | C, L |
| | Shells around the bases aren't proved | they got smaller with step 3. What is left is tested | L |
| [06 §2.5](06-COMPOSITION-AND-MINIMAL-CORE.md) | When the other log changes its signers by a step | built with that step (row 10 §11), by the rules that are there and modelled (`ClaimWaits`) | L |
| [09](09-LEAST-WORK.md) | One sequence for authority and payments; each payment run once; signatures dropped after a time; proofs of a batch | Chronolog can order the rules like any domain since 0.11.0, and a ledger with a committee uses that. Then a payment is run once it is ordered, with its amount held before. Dropping signatures after that. A proof of a batch waits for a prover of such steps | C, L |
| [10 §6](10-MEMBER-CONSENSUS.md) | A root for readers outside, by a sample | built once a ledger with hundreds of members wants a vault | C |
| | A home for an account | not before it is measured how often entries go over two groups | – |
| | Growing past 10,000 | the same: when somebody is near it | – |
| [10 §8, §9](10-MEMBER-CONSENSUS.md) | Lists of what the next batch must have; entries ordered while sealed | off for members. For a committee the design stays, and is built if somebody runs one that isn't trusted | – |
| [10 §11](10-MEMBER-CONSENSUS.md) | The step when too many are gone | **has a gap,** so first a model that closes it: something final under the old list may be missing from the first closing | C |
| [10 §12](10-MEMBER-CONSENSUS.md) | A liar who tells only some that it is there, in sessions; the period's list and the groups in Lean | the test, and the two theorems beside `Places.lean` | C |
| [12 §5, §10](12-CHANGING-THE-PROGRAM.md) | Proofs that a conversion keeps the ledger; a ledger that goes through three versions | a book is never converted under a vault (§3.3). For the others: amounts can only move (Chronolog holds that), and a test with versions A, B and C from every kind of start | L |
| [13 §1](13-people.md) | Members of an account who follow a role of a log | `shown` rows of the role, no older than *T*, counted once each | L |
| [14 §9](14-TOPICS.md) | Two entries that share nothing can change places; adds too; `spend` and `fixed` are true | theorems about the book in Lean. For contracts `spend` is a law like others (§4) | L |
| [15 §6](15-ONE-WAY-FOR-EACH-THING.md) | `record.ts`, `voters.ts` | move to Chronolog with all that runs a log together: `notice`, `profiles`, `quorum`, `committee`, `wake`, `history`, and their models. The ledger keeps the two presets' names | C |
| | Whether a vault's root can be that of a vote | yes, as soon as votes name the branch's root (C2) | C |
| [17 §7](17-LAWS.md), [21 §3](21-ON-LOG-PLATFORM.md) | Building and checking on the log | `lean` and `rustc` as commands of the log's Unix, each step claimed. First the checker, then the compiler | C |
| [17 §12](17-LAWS.md) | Nobody rests on each other in a circle, sideways | the same check that Chronolog has for who sends to whom, over a second set of arrows | C |
| [18 §4](18-END-TO-END.md) | A release names its build and files; `tendril verify`; receipts with all inputs | by the list in [18 §6](18-END-TO-END.md) | C, T |
| [18 §4](18-END-TO-END.md), [21 §4](21-ON-LOG-PLATFORM.md) | The list of what is proved | worked out by the reader's device: theorems that both checkers took, axioms, and what is trust and why | C |
| [19 §7](19-PROVABLE-UI.md), [21 §5](21-ON-LOG-PLATFORM.md) | A deal over two ledgers as one act on the screen | two transactions, each with a row that lets its owner out after a time. The app shows one act and both ways it can end, and that is what is proved | L |
| | The rest of `reviewIntent` over its own TypeScript | with §4.2, part 4 | L |
| [23](23-VERIFIED-COMPUTE.md) | Vendors' attestation of hardware | needs their certificates and hardware. Not without a user of it | – |
| [25 §5](25-ZK-AUTO-RESEARCH.md) | A proof that has others in it | off. An example, and several checked proofs do the same | – |
| [26 §4](26-CONFIDENTIAL-MARKETS-AND-SOLVERS.md) | Several solvers for one job | off, until somebody asks: whoever wants it splits the job | – |
| [27 §2.2](27-FLAT-SEALED-ENTRIES.md) | Sealed offers in one step | needs a key that the members hold in parts, which nobody has for ML-KEM. The two steps stay | – |
| [NATIVE](../NATIVE.md) 1 | A page calls `setUp` | the genesis declares the ledger, which a log can since 0.12.0 | T |
| 2 | 14 calls of its own for a page | live queries over named rows, in the page's own tables. Each program names its rows itself, contracts too | C, T |
| 5 | A seat in a browser | Chronolog's module, with frames through the page's connection | C, T |
| 6 | Two lists, who orders and who governs | one vote an account, a set in Chronolog's rules | C |
| Tools | Dafny | its three files get their laws in Lean with §4.2, part 4, and it goes. Left are Lean, TLA+ and Rattle | L |

**What a person has to do, and no program can:** the reviews from outside (vaults, hidden payments); who runs a relay that hides addresses; a lawyer on payments nobody can see; an amount from which on an app advises against a name.

## 9. What Chronolog has to have

*Built:* logs that begin with programs below programs (C1), a hash for a topic and all below it (C2), evidence that is paid (C3), queries of a program below by its topic (C7), longer names (C8), and laws that are shown of a program (the first part of C5).

| | What | For | There |
|---|---|---|---|
| **C5** | `kind`, and laws that are tested, as in §4 | §4, §6.3 | no |
| **C6** | The share for each person | §5 | no |
| **C9** | People: names, seats in two halves, one vote an account | §6, §7 | no |

## 10. The order

Each step lands on main whole, with its specs, proofs and tests, and with what it replaces gone.

| | Step | Waits for | Done when |
|---|---|---|---|
| **1–3** | *Built:* what Chronolog lacked for it, laws part 1, rules, book and contracts | – | – |
| **4** | **Vaults** (§3) | – | the model, the five theorems, `false_claim`; a vault goes on through a change of the rules on two real logs |
| **5** | **The share** (§5) | 0.11.0 | the model and the simulation; the old limits are gone. *Side by side with 1 to 4.* |
| **6** | Laws, parts 2 and 3; the fund on them, which then no longer counts its checkers itself | – | a strategy that nobody proved runs tested, one that is proved runs without |
| **7** | Running a log together moves up; one vote an account | 1 | the ledger has no `voters.ts`, `record.ts`, `notice.ts` |
| **8** | TypeScript in Lean (§4.2, part 4) | 2 | the fund's strategy in TypeScript is let in by its proof; Dafny is gone |
| **9** | Seats and names in Chronolog; `hidden` | 3, 5, and 2 for proofs | §6.6 but for the review. Stays off |
| **10** | The rest of §8 that is marked L, C or T | as it says there | each by its line |
| **11** | **Controllers** (§13) | – | an allowance from an empty account, and Namlu's payment tests pass. *Side by side with 4 to 6, and Namlu needs it.* |

*Why in this order:* 5 is needed before strangers are let into any ledger. 9 comes last, since it can't be used before a review anyway.

## 11. Attacks this design was held against

By its author, by reasoning. Each gets a test or a place in a model with its step.

| Attack | What stands against it |
|---|---|
| Rules hand the book a false signature, or a change of the watch's program | It checks signatures itself. A change stands announced for the notice, and vaults see it |
| Rules leave out an entry that somebody needs to get out | §3.2 |
| Somebody frozen asks for an exit to close the vault | the rules let it through, so an honest post can carry it |
| A contract reads so much that nobody can show the step | it pays 125 instructions for each byte that could be needed (tested, `work.test.ts`) |
| Somebody claims too few topics in `uses` to slip past an order | the program is held to it and says no |
| A contract that begins finds rows of an earlier one | a name is never given twice |
| A part answers as if it were the contract | it speaks only to the one above it, and the runner says who spoke |
| The evidence in `brings` is exchanged on the way | its hash was signed |
| Many ask without end to press everybody's share down | each counts as one full share, and `least` stays |
| Somebody dates entries back into a window with room | it is that window's cap that holds for them, and theirs is counted there. No later cap moves |
| Many make purses all day | the mark for making ready |
| A gatherer leaves coins out | anybody else gathers them, and a list only grows |
| The group that checked a proof lied | nothing comes out beyond what went in; the proof stays, and convicts them |

## 12. What is decided here, for the owner to look at

Only the second is built. Each can still go the other way.

1. **A freeze on the other ledger doesn't hold up an exit** (§3.2). *The other way:* freezing moves into the book. Then vaults see it, and the book is larger and has a power over people's money in it.
2. **No pool can be given another program,** not even by whoever its owner named ([04 §6](04-PROGRAMS.md)). It follows from what you decided about contracts on 27 December. *The other way:* the ledger's rules hand such a right down.
3. **Confidential rows and private messages between logs go,** and hidden coins do their work (§6.5).
4. **No combining of proofs** (§6.3). So a member who checks hidden payments fetches gigabytes a day, as computed, and phones don't check.
5. **Strangers together have one share** (§5.3).
6. **Off the list:** a market for fees, rollups, a public main net, several solvers for a job, proofs within proofs (§8).

## 13. An account has a controller

*Not built.* Asked for by the owner on 28 December 2026. It changes the money book ([03](03-RESOURCES-AND-AUTHORITY.md)), the account program ([04](04-PROGRAMS.md)) and set-aside rows ([17 §2](17-LAWS.md)).

### 13.1 What is wrong

There are two kinds of owner. A key can only sign. A thing has a program, which can keep "20 a day, 15 used today". So:

- **A key can give permission only by moving money.** An allowance out of a key's account is a row laid for the spender: a fixed total, gone from the balance until the owner takes it back. There is no "20 a day" without a total, and no allowance from an empty account. Namlu's allowances broke on exactly this on 25 December 2026.
- **Becoming a thing means moving house.** A thing's id comes from the deal that began it (`thingId`). Nobody can pay it before, and whoever had a key's account gets another id.
- **Rows carry what is permission and not reservation.** `purse` and `standingPurse` are permissions written as locked money.

### 13.2 The rule

**An account is called by its id, and its controller says whose word is the account's.** Money lies with the id, which never changes.

| The account | Its word is |
|---|---|
| has no program (every key's account at first) | its key's signature. Nothing is stored, and no program runs |
| has a program, and the key keeps its word | the key's signature, or the program's answer |
| has a program, and the key gave up its word | the program's answer. The key's signature is one of the things the program may count |

Sets of keys, devices, recovery and rights are the program's business, as they are for any thing today.

- **For an allowance** the key keeps its word. The owner pays as before, at the same price, and the program only adds what others may do.
- **For several devices, a group, or recovery from a stolen key** the key gives up its word.

The book never asks which program it is. A wallet offers the ledger's `account`, whose limits are proved (`never_more_than_the_total`, `never_more_at_once`, `never_more_in_a_period`).

### 13.3 Beginning a program at a key's id

An ask may begin a program at the id of one of the deal's signers, under `book/thing/<that id>`. Only the key can: without its signature it is `intent:no_say`. A key's id and a `thingId` are hashes over different strings, so neither can be taken for the other. `Ask.thing` then says one of three things: a new thing, the thing that is there, or "begin one here".

**The key's word.** The book keeps one row for an account that got its program this way: whether the key's signature still counts. It begins as yes. A contract's answer may set it (`key: bool | null`, null to leave it), and only for such an account; in any other answer it is `ask:beyond`.

In `account` it is a field of the rules, `AccountRules.key`. So it changes as the rules do, and needs no action of its own: at the beginning by the key itself, later by `change`, or by `propose` and `finish` after the rules' wait, with the helpers as today. Rules that give up the key's word must be rules that somebody can still satisfy, as all rules must. Taking the word back is the same change the other way.

**What a person approves.** A program at your own id can do with your account whatever you can. So the review (`reviewIntent`, and a wallet's screen) shows it first and by itself, before anything else in the entry:

- *The ledger's `account`,* by its hash: "lets others spend within limits" with the rights, or "your key no longer counts" with who counts instead.
- *Any other program:* a concern that a wallet refuses on. Nobody is shown a hash and asked to agree.

A program is not replaced, as for any thing ([04 §6](04-PROGRAMS.md)). Its rules change within it.

### 13.4 What the book has to get right

- **One function says whether an account spoke**, and every check goes through it: takes (`row:not_signed`), balances named and `once.at` (`intent:no_say`), who defines an asset, who makes some of it, who freezes.
- **One lookup more.** A take on a signer's word reads whether that account's key still has its word. The take opens that topic anyway. Fuel and the size of a step's evidence are to be measured.
- **What was set aside stays set aside.** A row's conditions bind whoever controls the account. "The owner can always leave" is then said of the account: whoever controls it can.
- **A vault** already judges the book and the contracts alone ([§3](#3-a-vault-checks-the-money-book-alone)), and a controller is a contract.

### 13.5 What a right has to be able to do

A right in `account` gives money away but cannot set it aside: a take under a right that lays a row is refused. So an agent with an allowance can pay for a booking and not reserve one.

A right's terms get `holds: U64 | null`, the most days that a hold under it may last; null allows none. A take under such a right may lay one row: `by` and `only` the payee, `bound`, `until` at most `holds` days from today, no price, form, lanes or limit per period. The right's `to`, total, per payment and per period apply to it as to a payment, when it is laid. What comes back does not give the limit back. The payee takes all or part of it, or hands it back, by their own word; after `until` the owner takes it.

### 13.6 What goes from set-aside

A condition stays on rows if **somebody else relies on it and no program is needed for that**: who takes, at what price, to whom, from and until when, whether the owner waits, and the form of what is paid.

| Goes | Where its ability goes |
|---|---|
| `purse`, `standingPurse` (builders) | a right in the account: the same limits, and no money locked. Who wants the money reserved uses `setAside` or a hold |
| `lanes` (in the book) | it lays one take as several rows. A builder lays several takes |
| `standing` (in the book) | a permission: a right's `period`. A guaranteed draw from reserved money: a contract, as `vesting` is |

Neither `lanes` nor `standing` is used by an example or by Namlu. Before `lanes` goes, the fuel of several takes is compared with one laned take.

### 13.7 What it costs

A payment that the owner signs costs what it does, and one lookup. A payment under a right runs the account program: by the price table of [03 §2.2](03-RESOURCES-AND-AUTHORITY.md) roughly 1.6 times a plain one. Not measured. Payments under one account's rights go one after another, since they count in one state.

### 13.8 To be proved

In Lean about the book, beside the crate:

1. Where no account has a program, every deal comes out as before.
2. Only a key begins a program at its own id.
3. Once a key gave up its word, its signature alone moves nothing out of its account, and defines, makes and freezes nothing in its name.
4. The theorems about rows hold whoever speaks for the account.

### 13.9 The order, and what it changes for apps

1. The controller: book, rules where they name signers, Lean, kit, wallet.
2. Holds under a right.
3. `lanes`, `standing` and the two builders go.
4. Namlu:
   - Every account keeps its id. The first allowance is one entry: the key begins `account` at its own id, with itself as the only member, its word kept, and the right. Later ones are an `act`.
   - A page or an agent pays by a take under its right. Stopping ends the right, and nothing returns, since nothing left.
   - Who spends what, and how much is left, is read from the account's state (`right/<id>`), no longer from rows. The follower copies it.
   - The approval window reviews the two cases of §13.3 and knows `account` by its hash.
   - The stays app reserves by a hold under the agent's right (§13.5), and by `hold` where the guest pays for themselves.
   - `purseTerms`, `spendingRight` and the two branches of `allowPlan` go.

*To be checked before step 1:* that Chronolog's runner can begin a program at an id that the book chooses, as it does for a `thingId`. If it can't, that is built there.

### 13.10 For the owner to look at

1. **A key's other roles stay the key's.** Where a contract counts a signature, as a member or a voter, it still counts that of a key which gave up its word over its own money. Recovery saves the money, not those places.
2. **No other program for an account.** Who wants one moves the money to a new account. *The other way:* an account that holds only its owner's money may replace its program.
3. **The key keeps its word unless it is given up.** A stolen key then spends all, as today.

### 13.11 Left out: a guard for each asset

Looked at on 28 December 2026, in place of freezing ([13 §6](13-people.md)): an asset names a program that may refuse moves of it, and freezing is one such program. Allow-lists and limits on transfers would then need nothing new in the core. Not taken up:

- **It would hold up exits.** Freezing is the rules', which a vault doesn't check, so a freeze holds up no exit (§12). A guard that the book has to ask is seen by the vault, and an issuer could shut it.
- **Every move would run it.** Whoever pays, takes an offer or trades in a pool would have to ask the guard and pay for it, out of the 16 asks of an entry.
- **A broken guard holds everybody's money.** No program is replaced, so a guard that always says no, or fails, leaves no way out. A freeze is a row that the freezer can release, and nothing runs that could fail.
- **Nobody needs more than freezing yet.**

Freezing is also less woven in than it looks: it is mostly the rules', which only say no. The book knows who the freezer is and whether it agreed, and an asset's id says whether there is one.

