# What is left to build

Status: design of 27 December 2026 (updated 31 December 2026), asked for by the owner. **Nothing on this page is built** unless a line says so. Steps 1 to 3 of §10 and steps 1 to 5 of §13 are built and have moved to the specs that own them. It was written from the code of both repositories.

This page has one design for everything that the other specs still leave open, in the order in which it gets built. **It is meant to become empty.** What is built moves into the spec that owns it, in the same commit, and goes from here. Where this page and another one differ about something unbuilt, this one holds. §12 lists where it decides something anew.

> **Owns,** until they are built: the share of a person (§5); the rows of `hidden` (§6); remaining Namlu migration & C10/C11 follow-ups (§13).

## 1. In short

| | Today | Then | § |
|---|---|---|---|
| **Rules, book, contracts** | *built:* three layers of topics, each with its own program and state | | 2 |
| **Vaults** | judge the book and the contracts alone (*built*). A request can still be stopped by the away ledger's rules | nothing that the rules say reaches them, modelled and proved | 3 |
| **Laws** | Chronolog's, for whole programs (*built*) | each belongs to a power, goes down the tree, and is proved or tested | 4 |
| **What somebody may write** | nothing holds anybody back but the right to write | a share for each person, that gets smaller when it is busy | 5 |
| **Hidden payments** | a design with open ends | a contract, `hidden`, below the book like any other | 6 |
| **Persons known only by a name** | a design | Chronolog's people. A name in a ledger is a person like any other | 7 |
| **Accounts** | *built:* ledger and Namlu both pay via `account.wasm`, `terms.wasm`, and `reviewIntent` | | 13 |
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
- *The laws on parts of a contract* are now built in Chronolog (§4.2, parts 2 & 3: `begins.laws`, `begins.tested`, `state.law_shown`) and exercised in `examples/fund` (`letTradeUnder`, `authorityLaw`) alongside statement-based checkers.
- *Topic reclamation (`over: true`)*: when a child topic is empty and ends its lifecycle (e.g. a fully spent `terms` account), `state.end_topic()` reclaims its runner row completely.

**The bar was:** a plain payment no larger than before, and at most a fifth more time. It is a byte smaller and faster ([COSTS.md](COSTS.md)).

## 3. A vault checks the money book alone

### 3.1 What it goes by

*Built:* [07 §3](07-DISPUTES.md). A step is what the book did with one input. Home judges it with Chronolog's `judge` for one layer, and the root is that of `book` with all below it.

### 3.2 An exit that home was asked for

An exit can be asked for at home. A post then has to carry it out, or show that the **book**, or a contract that it asks, says no. That the rules said no is no answer.

*Built,* and more simply than it stood here: **home takes no request that the stock rules could refuse** ([07 §5](07-DISPUTES.md)). Else no honest post could exist, and *one* frozen person could close a vault for everybody by asking. The only such thing was a freeze, and an asset's id says whether there can be one. So the rules need no exception for what stands at home as a request, and no way to look it up.

- **A freeze away doesn't hold up an exit,** since a vault that goes by a watch takes no claims that can be frozen. Whoever has to be able to stop money that has its home elsewhere freezes it there: the exit is then paid into a frozen account ([13 §6.4](13-people.md)).
- **What the book takes the rules can carry.** A ledger that names a home has rules with room for all that its book lets through (`RulesConfig::of`).
- **Home has the programs that a request names,** so that what became of it can be shown.
- **The share of §5 must not hold it up either.** Any member can enter it, and `includeMs` is at least three windows.
- *If the rules refuse it all the same,* the vault closes by the last state that stood, and people are paid by that.

### 3.3 When something changes

| Changes | The vault |
|---|---|
| The rules, their config, who governs or orders | notices nothing |
| A contract's program | goes on, if the change stood in the state for the whole notice. Else that step is false |
| The book | doesn't follow. By default it closes by the last state under the old one, which has to have been posted with its data and no open question. Its terms may name the next module, after a notice of at least `leastNotice` ([07 §8.3](07-DISPUTES.md)) |

*Built,* but for terms that name the next book: `strandsVault`, `closesVault` and `VAULT_WOULD_CLOSE` ask only whether the book changes, and no claim names the rules.

### 3.4 Before real money

1. *Built:* **a model,** `formal/tla/BookAlone.tla` ([07 §8.3](07-DISPUTES.md)). It showed that the notice has to be longer than was said. An exchange of the book itself isn't in it: a vault takes no state under another book, which the tests show.
2. *Built:* **`false_claim`** for these steps ([07 §11.1](07-DISPUTES.md)).
3. *Built:* **two attacks from the outside, as tests:** the members vote for rules that pay the vault to them, and for a book that does (`watch.test.ts`).
4. *Left:* a review by somebody else. That is for the owner to arrange.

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
| **2. Kinds.** *Built* | A parent program declares `laws` on child topics (`begins.laws` / `next.laws`, `state.law_shown`). Chronolog's runner enforces them on every `enter` and `change` (and automatically blocks convicted programs with `program:unshown`) | the ledger's `programs: open \| genesis`, the fund's shell |
| **3. Tested.** *Built* | A parent program attaches runtime `'answer'` checker modules (`begins.tested` / `next.tested`). Chronolog runs each checker on the child's answer (refusing with `program:law_failed` on false) and skips any whose `law` is already `shown` at zero fuel | – |
| **4. TypeScript** | LemmaScript writes a program out for Lean, and the statement comes from the law and never from comments in the file | Dafny (§8) |

- **A way out** belongs to the contract that needs one, is named when it begins, and stands in its row. It answers once the program is convicted. A contract that asks its parts needs none ([04 §6.1](04-PROGRAMS.md)).
- **A program that rests on a law** names the power, and the power can't drop that law while it does. It counts only what began since the law was there.
- **Part 4** needs `Uint8Array` in LemmaScript's Lean output, as an array of bytes whose reads are shown to be within it. The way from Lean's text to terms that the small checkers read takes all of Lean, so it is a pinned derivation that claims vouch for. The first program is the fund's strategy, in TypeScript beside the one in Rattle.

### 4.3 To be proved and measured

- *In TLA+ or Lean:* a program keeps every law that it began under and every one that holds for all from a day on, whatever was set or taken away in which order; and what a proof rests on holds of every child, or the child answers by its way out.
- *Measured:* one law and sixteen, at letting in and at each step, proved and tested.

### 4.4 Who begins what, and which program does the job

Asked for by the owner on 28 December 2026, after step 5 of §13: parents should be able to say who begins what below them and how, and `account` and the vault shouldn't be singled out. Planned, not built.

- **Today** an introduced topic of Chronolog says who may introduce below it (`owner` or `writers`), a batch program can refuse an ask that begins below it by its own code (`admit`), and `bind` takes laws for the topic itself. Nothing says for what is below who begins it and what its program keeps. That is the kinds of part 2 (§4.2), and they are the way to say it.
- **Beginning what already stands is done, not refused,** where the program is the same. An account's id is the hash of what it begins with, so a second beginning can only be the same one. Today anybody who knows a key can begin its account first, and a payment that was signed before is refused (`program:begun`). Chronolog's runner takes the ask, and the contract's side skips `begin` where something stands.
- **A cap instead of an assumption.** *Built:* an ask names the most that its program may give (`maxGives`, and `pays` for where to), populated automatically by `packages/kit` (`acting`/`capsOf`) and `formal/pay/Person.lean` (`capOf`), and the book holds every program to it (`Review.ask_gives_bounded_step`, `Window.ask_gives_bounded_run`, `Window.took_bounded_by_maxGives`, and `Pay.from_press_to_ledger_capped` are proved in Lean without trusting `account.wasm`). Independently, `crates/contracts/rights` proves `account`'s wish-dispatch core over the Aeneas-translated Rust. `packages/kit/src/review.ts` (backed by Dafny-verified `review-core.ts` and `sums.ts`) and `packages/page/src/approval.ts` show pinned laws (`LawDescription`) and the `maxGives` ceilings, and refuse without them. Before it asks, the window holds what it shows against the deal once more (`packages/kit/src/review-gate.ts`). What else an arbitrary program may do in its own state, such as who can act on the account later, the window still cannot read and warns accordingly.
- **Vaults.** A vault is a contract like any other and somebody can write another one, but the one of the library can't be extended: it takes no program that has a say, and it reads who speaks for an account only in the form of the one `account` program that it was begun with. To be designed: a program that the founder names and the vault asks, which can refuse a deposit or a way out and never add; and a row that any account program writes to say who speaks for it, which the vault reads instead.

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

What people do and see is [13 §3 and §4](13-people.md): money is made ready beforehand with a proof, and paying is a signature. **What is new: it is no part of the kernel.** `hidden` is a contract below the book.

### 6.1 Why a contract

- **The bound on a broken proof comes for free.** What lies in `hidden` is its balance in the book, for each asset. No more can come out than went in, whatever its program answers, since that holds of every contract.
- *Nothing in the book or the rules knows of coins.* A ledger that wants none has none, and one that wants a better form later opens another beside it, and people move over.
- *It is on by default:* the kit knows the id of the stock one ([03 §1.2](03-RESOURCES-AND-AUTHORITY.md)), and whoever needs it first begins it. As long as §6.6 isn't met, the kit offers none.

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
| [18 §4](18-END-TO-END.md) | A release names its build and files; `tendril verify`; receipts with all inputs | *built* across Tendriller (`platform-manifest.json`, `/verify/`, `tendril verify`), Chronolog (`DeriveKeyMemo` context), and Chronolog-OS (`run-record.ts`) | – |
| [18 §4](18-END-TO-END.md), [21 §4](21-ON-LOG-PLATFORM.md) | The list of what is proved | *built* for the approval window (`packages/page/src/attestation.ts`). Left: on a page with a proved app, with the guard that works without shortcuts | – |
| [19 §7](19-PROVABLE-UI.md), [21 §5](21-ON-LOG-PLATFORM.md) | A deal over two ledgers as one act on the screen | *built:* `formal/pay/CrossLedger.lean` + `ofCrossLedger` (`packages/page/src/app.ts`) with `always_can_reclaim` | – |
| | The rest of `reviewIntent` over its own TypeScript | *built* via LemmaScript+Dafny (`packages/kit/src/review-core.ts` + `sums.ts`); migrating from Dafny to LemmaScript's Lean backend remains under §4.2, part 4 | L |
| [23](23-VERIFIED-COMPUTE.md) | Vendors' attestation of hardware | needs their certificates and hardware. Not without a user of it | – |
| [25 §5](25-ZK-AUTO-RESEARCH.md) | A proof that has others in it | off. An example, and several checked proofs do the same | – |
| [26 §4](26-CONFIDENTIAL-MARKETS-AND-SOLVERS.md) | Several solvers for one job | off, until somebody asks: whoever wants it splits the job | – |
| [27 §2.2](27-FLAT-SEALED-ENTRIES.md) | Sealed offers in one step | needs a key that the members hold in parts, which nobody has for ML-KEM. The two steps stay | – |
| [29](29-CHRONOLOG-AGENTS.md) | Sovereign agents (graduation, separated guardian/beneficiary/reviewer/caretaker/waker roles, payee-locked idempotent orders, timelocked amendments, cross-log identity anchor sync, retirement & wind-down) | **built** in `crates/contracts/agent` + `crates/contracts/runway` and `crates/contracts/powers` (proved over the Rust) + `packages/kit/src/agent.ts` (`inspectAgentGovernance`, `sovereign-agent.test.ts`, Stage 5B demo). External host BIOS portability and legal personhood remain outside the ledger | – |
| [NATIVE](../NATIVE.md) 1 | A page calls `setUp` | the genesis declares the ledger, which a log can since 0.12.0 | T |
| 2 | 18 calls of its own for a page | live queries over named rows, in the page's own tables. Each program names its rows itself, contracts too | C, T |
| 5 | A seat in a browser | frames through the page's connection and browser-safe seat store (Chronolog removed its unreleased `browser-seat` prototype in 0.20.0) | C, T |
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
| **C10** | A beginning says `spends` | §13.10 | no |
| **C11** | A program below that is over can go with its row | §13.10 | no |

## 10. The order

Each step lands on main whole, with its specs, proofs and tests, and with what it replaces gone.

| | Step | Waits for | Done when |
|---|---|---|---|
| **1–3** | *Built:* what Chronolog lacked for it, laws part 1, rules, book and contracts | – | – |
| **4** | **Vaults** (§3) | – | *Built:* the model, the theorems, `false_claim`. *Left:* a vault goes on through a change of the rules on two real logs |
| **5** | **The share** (§5) | 0.11.0 | the model and the simulation; the old limits are gone. *Side by side with 1 to 4.* |
| **6** | Laws, parts 2 and 3; the fund on them, which then no longer counts its checkers itself | – | a strategy that nobody proved runs tested, one that is proved runs without |
| **7** | Running a log together moves up; one vote an account | 1 | the ledger has no `voters.ts`, `record.ts`, `notice.ts` |
| **8** | TypeScript in Lean (§4.2, part 4) | 2 | the fund's strategy in TypeScript is let in by its proof; Dafny is gone |
| **9** | Seats and names in Chronolog; `hidden` | 3, 5, and 2 for proofs | §6.6 but for the review. Stays off |
| **10** | The rest of §8 that is marked L, C or T | as it says there | each by its line |
| **11** | **Accounts, words and deals** (§13: steps 1–5 built; remaining: Namlu migration) | – | §13.16. *Steps 1–5 are built* (closing the hole and fixing the book that vaults will be modelled and proved over); step 7 (Namlu) remains |

*Why in this order:* 11 comes next, as said there. 5 is needed before strangers are let into any ledger. 9 comes last, since it can't be used before a review anyway.

## 11. Attacks this design was held against

By its author, by reasoning. Each gets a test or a place in a model with its step.

| Attack | What stands against it |
|---|---|
| Rules hand the book a false signature, or a change of the watch's program | It checks signatures itself. A change stands announced for the notice, and vaults see it |
| Rules leave out an entry that somebody needs to get out | §3.2 |
| Somebody frozen asks for an exit to close the vault | home takes no request for what can be frozen, and a vault with a watch has no such claims |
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

The first two are built. Each can still go the other way.

1. **A freeze on the other ledger doesn't hold up an exit** (§3.2): a vault that goes by a watch takes no claims that can be frozen there. *What it costs:* whoever wants such claims goes by a source, and so believes its signers. *The other way:* freezing moves into the book. Then vaults see it, and the book is larger and has a power over people's money in it.
2. **No pool can be given another program,** not even by whoever its owner named ([04 §6](04-PROGRAMS.md)). It follows from the stock rules, which give nobody the right. *The other way:* the members have their rules hand it down.
3. **Confidential rows and private messages between logs go,** and hidden coins do their work (§6.5).
4. **No combining of proofs** (§6.3). So a member who checks hidden payments fetches gigabytes a day, as computed, and phones don't check.
5. **Strangers together have one share** (§5.3).
6. **What §13 decides,** in §13.12.
7. **Off the list:** a market for fees, rollups, a public main net, several solvers for a job, proofs within proofs (§8).

## 13. Accounts, words and deals

*Steps 1 to 5 of §13.16 are built:* the book knows accounts and their words alone, and what was a row with terms is a program of the library, `terms`. What they say is in [03 §1 and §2](03-RESOURCES-AND-AUTHORITY.md), [04 §2 to §5 and §7](04-PROGRAMS.md), [05 §4](05-AUTHENTICATED-STATE-AND-WITNESSES.md) and [17 §2](17-LAWS.md). Asked for by the owner on 28 December 2026: whether setting money aside is cruft or something people should be able to script, whether plain keys need a special case, whether all money should lie under code, and what else belongs in a library. This is the second design of that day. The first let a program begin at a key's id and kept rows with terms in the book (§13.13 says why it went). Nothing is converted and no old name stays.

### 13.1 What was wrong

A payout could be made to count as a payment; conditions on money were fixed words in the core that nobody could extend; a contract's id was known only once its first entry was; a contract couldn't rest on another one's word, and was told what lay in its account. Steps 1 to 4 closed all of these. *Left:* a key can only sign. So whoever has their money under a key gives permission only by locking money, and Namlu's allowances fail on that.

### 13.2 The whole of it

| | What it is | What it is called by |
|---|---|---|
| **Asset** | a kind of thing somebody can have | the hash of all that is said of it |
| **Account** | where so much of each asset lies, and what was carried out once | the hash of who speaks for it first: a key, or a program with its first words |
| **Word** | what is said for one account in one deal: what it gives, what somebody must get, what must be left | – |
| **Deal** | words that all count, or none | the hash of its bytes |

> **Money moves only by the word of the account it lies in. A key says it by signing, a program by answering. The book puts the words of a deal together, and they count if everybody gets what was asked for them.**

A **program** is Chronolog's: a function with a state of its own. A **law** is Chronolog's too: a sentence that was shown of a program. The core has nothing else. All that people do with money follows:

| | is |
|---|---|
| A plain key | an account whose word is one signature. The core checks signatures anyway, so this is no second mechanism, only the one program that is built in |
| A person, a couple, a board, an office | an account under the program `account` |
| **Something set aside, a hold, an offer, a pledge, a bid, a standing order** | **an account under the program `terms`,** which says what a row's terms said |
| An allowance, a mandate, leave to make some of an asset | a right in an `account`: may take, reserves nothing |
| A right with a script | a right whose holder is an account under a program of one's own |
| Making and destroying | a give from the supply, by the issuer's word, and one back to it |
| A collection | an asset for each unit. As now |
| A freeze | the rules' no to a word that gives from one account in one asset. As now, and simpler |
| A pool, a vault, hidden money | accounts under their programs |
| "Nobody can do more than this with it" | a law of the program that the account's id names (§13.9) |

**So the answers.** *Should all money lie under code?* Yes, and it does: the id says which. *Does a key need a special case?* It is the program that every device already runs. *Is setting aside cruft?* In the book it is. It becomes the first program of the library, and anybody can write another.

### 13.3 What the core promises whatever code says

1. **Nothing is made or lost.** Only the issuer's word makes some of an asset, and never past its `maxSupply`.
2. **Nothing leaves an account but by its own word.** For a key's: its signature under this very deal. For a program's: an answer of the program that its id names.
3. **Everybody gets what was asked for them, and no payment counts for two things.** What a word calls *owed* comes on top (§13.6).
4. **What was signed takes effect once at the most.**
5. **An id can't lie.** Whoever has the first words of an account knows by which program it began and with what, before it begins and without asking anybody.
6. **More money never stops a deal.** Whatever goes through still does after somebody has paid in more, and does the same.
7. **All or nothing,** and what an entry can touch and cost follows from its bytes.

These are the axioms, and home checks just these ([07 §8.2](07-DISPUTES.md)). Everything else that somebody relies on is a promise of a program, and so a matter for a law.

### 13.4 Ids, 13.5 The formats and 13.6 How a deal is struck

*Built,* and said in [03 §1.2, §2.1 to §2.3](03-RESOURCES-AND-AUTHORITY.md) and [04 §2 to §4](04-PROGRAMS.md): `accountId`, `First`, paying an account before it begins; `Deal`, `Give`, `Want`, `Ask`, `Word`; the order of the checks and their codes.

### 13.7 Resting on another's word

A program can't hear what another one answers, and must not. So it says **"I say this, if these agree"**, and the book looks once all have answered.

- Whom it relies on stands **earlier in `asks`.** So no two can each rest on the other. Without that, an account that A may use alone and one that B may use alone, each a member of the other, would open each other with nobody there.
- **It works for any program.** Wherever a contract names somebody (a member, a holder of a right, a taker, a founder, a canceller) that can be a key or any account, and `q.speaks` is the only way to ask.
- *What a program that agrees `to` somebody has looked at:* the input of that ask, which it is shown. One that says it without looking gives away only what is its own to give.

**This is what makes a right scriptable.** A right in Ana's account has a limit that `account` counts and proves. Its holder is an account under Ana's own small program: "only on weekdays, only shops on this list, and only if my daughter signs too". The program is shown the whole deal and agrees, or not. It can never allow more than the right does, whatever it answers. *So a script only narrows,* and needs no proof for Ana to be safe within her limit.

### 13.8 The library

#### `terms`: something set aside

*Built,* and said in [17 §2](17-LAWS.md), with what gets worse by it: a freeze doesn't follow what was set aside, an offer costs an answer by a program, and crowds go to 16 accounts where a row had 64 lanes.

#### `account`

What changes in it, and nothing else does:

- A member, a helper or a holder is a key, any account, or whoever shows a unit of an asset. All by `q.speaks`.
- A right's terms get two fields.
  - **`buys: bool`** says whether what is taken may count as a price. If not, every give is owed. The four rights of an escrow have no. An agent's allowance has yes.
  - **`holds: null | { program: Id; ms: U64 }`.** A give may then also go to an account that begins in the same entry under that program, `terms`, if its first words say: owner this account, the same sum, takers and `to` just one payee, the right's `to` where it names one, no price, no period, no `fromMs` ahead, `until` at most `ms` from now, and it is the only give there. The payee is so sure of it, and what is given there isn't owed, since it is taken in for them. The limits count when it is laid, and what comes back doesn't give them back. *Built.*
- `act` gives what the members say, with `owed` as they say it.

**The kit's accounts of people are `account`,** with one member at first. So a second device, helpers, an allowance or a new key change nothing for anybody else, and nobody ever has to move house. A key's own account is there for whoever wants the cheapest payment: a machine, a key used once.

### 13.9 What laws add, and why they didn't do it already

The owner asked why laws don't give provable control of what others can do with something shared. Three pieces were missing, and each is here:

| | Missing | Now |
|---|---|---|
| 1 | A law speaks of a program, and nobody could tell from a resource's name which program it is | **id → program → law.** The id fixes the program it began with. So "this account keeps that law" is known from the id, the `First` and one row that says what was shown of the program |
| 2 | What a stranger did there wasn't code but a permission in fixed words | the holder of a right is any program (§13.7) |
| 3 | A program couldn't rest on another's word | `relies` |

So whatever is shared stands on four floors, and each needs only the one below:

```text
the core        nothing lost, only by its own word, everybody gets what is asked for them        whatever code says
the program     what its law says: a share is never worth less, never more than the limit        whoever uses it, with whatever
the right       so much, to them, until then                                                     whatever its holder answers
the script      anybody's code, which can only say no                                            needs no proof
```

*A pool that takes code in* which does more than say no, such as a strategy that names a price, keeps it as a part below itself, under a law of that place ([17 §13](17-LAWS.md), §4 here). Nothing of that changes.

### 13.10 What Chronolog has and what it lacks

*Read in its code on 28 December 2026.*

- **There:** the program above names the topic in which one begins, whatever the name (`begins` in `batch-program.ts`). So `state/<accountId>` works as it is. A program below may say `spend` of its own topic. Nobody but the runner reads which program a topic has, so the book can't look that up, and this design never needs to.
- **C10, small.** The runner counts a beginning as `write` and drops `spends` (`withAsks` and `both`, `batch-below.ts`). Nothing is ever added to the topic of a program that hasn't begun, so it should say `spends`. Without it, members who agree topic by topic call a new hold final only once its time is closed.
- **C11, small.** A program below that has ended keeps its row for good. That is right where a name must not come again. But each hold would leave some hundred bytes for ever. *Wanted:* a program can say in its outcome that it is over (`over: true`), and then its topic goes, row and all. Only the program itself can say it, never one above. Whoever says it has to mean that beginning again does no harm. For `terms` that is so: it begins only when new money comes in. That something is done once is for `once` to see to.

Neither holds up the building. Both should be there before many people use it.

### 13.11 Side by side, cost, home

**What can run side by side**

| | |
|---|---|
| Payments to one account | all of them: adds |
| Two payments out of one account, also by two rights | one after the other, since they take from one balance |
| Things set aside | each by itself. *So this is what setting aside is for:* it makes sure, and it keeps out of the way. A right does neither, and locks nothing |
| Two buyers of one offer | one after the other. Whoever expects a crowd makes several |

An entry stands first with its signers, then in the asked accounts in turn, then in their states. So taking from an offer takes one exchange among the members more than taking from a row did. *Reasoned, not measured.*

**What it costs.** *Measured* ([COSTS.md](COSTS.md)): a plain payment by a key takes 1.25 ms at its fastest and counts 2,093. One out of an `account`, with two members in that run, takes 1.54 ms and counts 3,858. An entry that begins an escrow takes a replica as long as a payment, 4.1 ms. *Estimated* from the price table of [03 §2.2](03-RESOURCES-AND-AUTHORITY.md), with some 300 of fuel for `terms`:

| | Today | Then |
|---|---:|---:|
| a payment by a key | 2,093 | the same |
| setting something aside, by a key | some 2,100 | some 2,800 |
| buying from an offer, by a key | some 2,500 | some 3,500 |
| the same out of an `account` | some 4,600 | some 5,000 |

**The bar for step 3:** a payment by a key is no larger and no slower than before; one by an `account` with one member counts at most 3,200 and takes at most a quarter longer than by a key; buying from an offer takes at most half as long again as from a row; and an `account` buying from an offer fits a step that home can be shown (512 KiB).

*Measured when `terms` was built* (in the suites' ledger on one machine, the median of 1,500 runs of each in turns; counts are what the entry counts):

| | Counts | Median |
|---|---:|---:|
| a payment by a key | 2,093 | 0.45 ms |
| setting something aside, by a key | 3,152 | 0.62 ms |
| buying from an offer, by a key | 3,655 | 0.68 ms |
| laying a row offer / buying from it | 2,138 / 2,859 | 0.46 / 0.49 ms |
| a payment out of an `account` with one member | 3,294 | 0.62 ms |
| the same account buying from an offer | 4,929 | 0.82 ms |

Buying from an offer takes 1.4 times as long as from a row, and an `account` buying from one is accepted on a ledger that others check. **The `account` with one member misses:** 3,294 for 3,200, and 1.4 times as long as a key where 1.25 was asked. Its program is as it was; any program costs some 0.2 ms here, half a payment by a key. It bears on step 5, where people's accounts would be `account` (§13.12.3), not on rows going.

**Home.** The book gets smaller, so what a vault rests on does. A step more often has a contract in it, and home runs that as it does now.

**The way out of a closed vault** reads who speaks for an account in the last state ([06 §2.2](06-COMPOSITION-AND-MINIMAL-CORE.md)). *Built,* for members who are keys. Not for members who are accounts or units, and not for other programs.

**The rules** see the accounts that something leaves and say no to frozen ones. They still can't move anything.

### 13.12 For the owner to look at

1. **Rows with terms leave the core.** On 23 December you decided that deposits and holds are terms on rows and need no program. This turns that round, because of what you asked on the 28th. *The other way:* the book keeps rows, without `lanes`, `standing` and `form`. Then an offer stays a third cheaper, and the core keeps a language of conditions that nobody can extend. `owed`, the ids and `relies` are worth building either way.
2. **Who may give an account another program.** *Decided by the owner on 2026-12-28:* a ledger's governance is bound by its constitution, the laws at its top, and can change anything else ([17 §13](17-LAWS.md)). So nothing new is built here: the members' way of [04 §6](04-PROGRAMS.md) stays.
3. **People's accounts are `account` from the start,** and every payment of theirs runs it. That is the price for never moving house.
4. **A freeze doesn't follow what was set aside** (§13.8).

### 13.13 What was looked at and left out

| | Why not |
|---|---|
| **A program at a key's id,** as the first design had it | Two could speak for one account, or a key's signature would stop counting some day. So every use of a signature, also as a member elsewhere, would have to look up whether it still does. That look reads the topic into which others pay, so a plain payment would wait for them. The other place, a key that goes on counting as a member, leaves a stolen key its seats. With ids that say who speaks, nobody ever has to look |
| **No keys at all, only programs** | the signature check is in the core anyway. It saves a few lines there and makes the cheapest payment dearer |
| **`owed` worked out by the core,** such as "nothing a program gives counts as a payment" | then no account could buy anything |
| **A program that calls another** | re-entry. `relies` gives what was wanted of it |
| **Scripts as parts below `account`** | works as well, and costs every payment of every account two calls in place of one |
| **A guard for each asset** | below |

**A guard for each asset, looked at again.** Its four troubles were that it holds up exits, runs at every move, can break with everybody's money in it, and that nobody needs it. With ids that name the program there is a better form: *an asset names a law, and lies only in accounts whose program was shown to keep it.* It is checked once, when something goes there, from the receiver's `First`. No program of the issuer's runs, so nothing of theirs can break, and nothing is asked at each move. Freezing would be such a law, and would leave the rules. *Still not taken in:*

- the book can't see which program was shown to keep which law. That is in the log's authority, and the first use of it below a program is §4.2, part 2;
- a key's account, an offer under `terms` and every pool couldn't hold such an asset until their programs were shown to keep that law too;
- everybody who pays into an account would have to bring its `First`;
- whoever holds such an asset away can still be kept from leaving, by a law that says so. That is then the holder's choice and can be read beforehand, but it is a choice against [§3.2](#32-an-exit-that-home-was-asked-for).

It would add one field to a definition and change nothing else here. So it can come after §4, if somebody wants an asset with such rules.

### 13.14 To be proved

Proved of the book, `terms`, and `rights` is in [03 §6.3](03-RESOURCES-AND-AUTHORITY.md), [04 §7](04-PROGRAMS.md), and [17 §2](17-LAWS.md). *Completed:*

1. `id_says_its_first` (`formal/lean/ChronologLedger/Canonical.lean`, in `CheckAxioms.lean`): two different `First` have different ids unless SHA-256 collides, and no key's id is an account's.
2. `rights` (`crates/contracts/rights/proof/RightsProof.lean`): `cancel_rest_says`, `may_give_says`, `no_buys_is_owed`, and `pass_allowed_says` are proved over the Rust source.

### 13.15 Attacks

| Attack | What stands against it |
|---|---|
| Somebody's payout is used as the price of their own offer | it is owed, and counts for nothing (§13.6) |
| What is handed back from one offer pays for another of the same owner | `back` is owed |
| One pledge pays for two loans | its `reference` names one offer |
| A supplier lets an escrow's payout count as the price of something else they sell to a friend | the escrow's rights don't have `buys` |
| Two accounts open each other | `relies` only looks back |
| A contract whose answer means nothing is given as a member | only whoever made that account a member is harmed. The review shows members that are programs it can't read |
| Somebody begins my account before me | it begins just as I wrote it. My entry says `program:begun` and goes again without `first`. *Once for each account*, and the person signs a second time |
| Somebody pays into an account whose `First` was never shown | their app says that it can't tell who speaks for it. For a key's id it can't either |
| A stranger's `First` with a back door is passed off as my account | my device works out the id from my own `First` |
| An old key of mine on a ledger where my account never began | there the first rules still hold, over what has come to that id there. So nothing that one ledger does for another's sake may go by `First` alone (§13.11) |
| A member is asked for a word in one matter, and it is used in another | `agrees: to` names the account, and the program looked at its input. `agrees: deal` is for the whole deal, which is shown |
| Somebody wants something for me that nobody can pay | the deal is refused, as with any no. It is their entry |
| A program says `keeps` of money that isn't there | the deal is refused |
| Dust is paid into an offer that is over | nobody has it, or its owner, by beginning the same account again |

### 13.16 The order

Each step lands whole, in Rust, Lean, the kit, the runtime, the page and the specs, with `check:all`. What is built moves from here to the spec that owns it.

| | Step | Deletes | Done when |
|---|---|---|---|
| **1, built** | **Words.** `owed`, wants for anybody, `keeps`, no amounts told, `agrees`, `relies`. Rows still stand: what a row pays back is owed, and its price is a want for its owner. Closes the hole | `Said.once`, `agrees(input)`, `says`, amounts of balances in the question. `vesting`, `vault`, `agent`, `solvers` and the example `fund` count for themselves | Eve's entry is a scenario that fails in all three evaluators, and so is each program that pays out; `everybody_is_paid`, `more_never_stops`, `no_circle` |
| **2, built** | **Ids.** `First`, `accountId`, `state/<id>`, `begin` and `run` | `thingId`, `ask.thing: null`, `Goes.ask`, `Named.ask`, contracts in the genesis, `agreed` | an account is paid, issues an asset and is named in a deal before it begins |
| **3, built** | **`terms`** with its base and proofs, and the kit's words over it, beside rows for this step alone | – | the eight laws; every use in [17 §2](17-LAWS.md)'s table as a test; measured against the bar of §13.11 |
| **4, built** | **Rows go** | rows with terms, their topic, lanes, standing orders, `Own.holders` | – |
| **5, built** | **Rights with `buys` and `holds`, programs as holders; people's accounts are `account`** in the wallet, the page, the proved apps and the review | the kit's two ways to give an allowance | a script as a holder, in a test, that says no and can't say more; an allowance from an empty account; an agent that reserves |
| **7** | **Namlu** | see below | its two payment tests pass, and all others |

*Step 5 as built:* the two allowances that went are the apps', the filled account that a device paid from and money set aside for somebody to take. Money put away for somebody is `terms.said` with them as its taker; the word `purse` for that is gone, since it said nothing more. The people of a shared account are still named by their keys, and only money goes through their own accounts. The pool takes shares in as it takes anything, wanting them back at their supply, so that somebody's account can leave it.

C10 and C11 are Chronolog's and can come at any time. If step 3 misses its bar, the design changes before step 4 and not after.

**Namlu**

- *A person's account* is an `account` whose only member is their key. Its id is known before they sign anything, so `First` is kept with the person. The first signature begins it, and can give the first allowance in the same entry.
- *An allowance* is a right: `perPayment` is `once`, `perDay` and `perPeriod` are `period`, a total only if somebody wants one. Stopping it ends the right, and nothing returns, since nothing had left. What is left of it is read from `right/<id>`.
- *A hold* is an account under `terms`: payee as only taker and `to`, `bound`, `until` to the millisecond, `reference` for what it is for. `HoldRef` and the rounding to days go. An agent reserves with the same words under its right.
- *Whether a booking was paid* counts only gives that were owed, or what was taken from the hold with that reference. Since a hold that is used up leaves nothing in the state, the follower keeps what it saw, as it does today.
- `purseTerms`, `spendingRight`, `rowLookup` and the two branches of `allowPlan` go.
- The approval window names the two programs it knows by their hashes, and refuses to ask for a signature under any other at the person's own account.

### 13.17 Not settled

- **What one exchange more does to a purchase among members.** Not measured.
- **A step for home with several contracts in it.** By the estimate an account that buys from one offer fits into 512 KiB and one that buys from two doesn't. Then the kit makes it two deals, or the bound grows.
- **What an auction does.** The bases bid with their own money lying in the contract. Whether a bid is better an account under `terms` with the house as its taker, so that losers never have to be paid back, is for whoever ports `solver_auction` and `solvers` to compare. Both can be said.
- **How a wallet finds what is mine.** An offer's state names its owner, and `changes` labels it so. For a private ledger with many of them, whether that is quick enough isn't measured.
