# What is left to build

Status: design of 27 December 2026, asked for by the owner. **Nothing on this page is built** unless a line says so. It rests on Chronolog 0.11.0 and was written from the code of both repositories. Nobody but its author has looked at it yet.

This page has one design for everything that the other specs still leave open, in the order in which it gets built. **It is meant to become empty.** What is built moves into the spec that owns it, in the same commit, and goes from here. Where this page and another one differ about something unbuilt, this one holds. §12 lists where it decides something anew.

> **Owns,** until they are built: the entry in layers, `Deal`, `Said` (§2); the share of a person (§5); the rows of `hidden` (§6).

## 1. In short

| | Today | Then | § |
|---|---|---|---|
| **Rules, book, contracts** | one module with everything in it. Contracts' code and state are rows that it keeps, calls and exchanges by ways of its own | three layers of topics, each with its own program and state. Chronolog runs, begins, exchanges and shows them all alike | 2 |
| **Vaults** | close when the other ledger changes any rule | judge the book and the contracts alone. No change of the rules reaches them | 3 |
| **Laws** | one flat bundle for a thing, let in by a table of the ledger's | each belongs to a power, goes down the tree, is proved or tested, and is Chronolog's | 4 |
| **What somebody may write** | nothing holds anybody back but the right to write | a share for each person, that gets smaller when it is busy | 5 |
| **Hidden payments** | a design with open ends | a contract, `hidden`, below the book like any other | 6 |
| **Persons known only by a name** | a design | Chronolog's people. A name in a ledger is a person like any other | 7 |
| **The rest** | in twelve specs | §8, each with where it goes | 8 |

**Three rules for all of it**

1. *Nothing old stays beside the new.* Each step names what it deletes and is done once none of these names is left in the code, the tests and the specs.
2. *What isn't about money is built in Chronolog,* for every program (§9).
3. *A problem with the design changes the design.* No exception, no flag.

## 2. Rules, book and contracts are topics

### 2.1 The tree

Below the topic that the log binds, such as `money`:

| Name | Whose state | What is in it |
|---|---|---|
| `''` | rules | nothing but which program and config stand here |
| `frozen/<id>` | rules | one holder, frozen in one asset ([13 §6](13-people.md)) |
| `book` | book | which program, config and notice it has |
| `book/account/<id>` | book | balances, marks of `once` |
| `book/row/<id>`, `book/asset/<id>`, `book/supply/<id>` | book | as today ([14 §2](14-TOPICS.md)) |
| `book/thing/<id>` | **the contract** | which program it has, and its own state in whatever form it likes |
| `book/thing/<id>/<place>/<name>` | a part of the contract | the same, one layer further down |

- **A thing and its money have one id.** Its balance is in `book/account/<id>`, so money is paid to a contract as to anybody.
- **`program/<hash>` goes.** A program is content that the entry declares, and each thing's own row names it.
- **`admitted/<id>` goes** with the laws (§4).
- *Four layers are all that Chronolog allows,* so a contract can have parts, and these have none.

### 2.2 What each layer does

Chronolog calls `admit` from the top down, then `run`, then `settle` from the bottom up (its `docs/BATCH_PROGRAMS.md`, "Programs below a program"). All of it counts or nothing does, but for what `admit` wrote. Here no `admit` writes anything.

| | Before the contracts | After them |
|---|---|---|
| **Rules** | `admit`: the form of its own part; that the book's part belongs to it; hands on the signatures | `settle`: nothing leaves a frozen holder; writes the freezes. Can say no, and moves nothing |
| **Book** | `admit`: form, place and time; signatures; that `once` is new; that the rows are there and hold what is taken. Hands every contract the deal | `settle`: hears what the contracts said, strikes the deal, writes balances, rows, supplies and the mark |
| **Contract** | (`admit`, if it has parts) | `run`: reads and writes its own state, and says what it lets go and must get. One with parts has `settle` in its place |

So nobody has others run programs before everything is checked that can be checked without them.

### 2.3 The entry

```text
Payload    { book: Below, own: bytes }                     what the log carries. The signatures are the entry's seal
Below      { program: Id, fuel: U32, uses: [Use], signers: [Id], input: bytes }
Own        { freezes: [Freeze], holders: [Holder], rules: null | Id }

BookInput  { deal: Deal, own: Id, things: [Below without program, fuel and input], brings: [bytes], statements: [SignedStatement] }
Deal       { logId, domainId, signers, once, validFromMs, validUntilMs, rows, takes, wants, definitions, statements: [Id], shows, asks: [Ask] }
Ask        { thing: null | Id, program: Id, fuel: U32, input: bytes, brings: null | Id, reads: [{ at: Id, key: bytes }], lays, pays, maxGives, forSigners }

tx    = SHA-256("chronolog-ledger/tx/v3"   ‖ SHA-256(CBOR(deal)) ‖ own)        own = SHA-256(CBOR(Own))
plan  = SHA-256("chronolog-ledger/plan/v2" ‖ SHA-256(CBOR(deal without signers, statements, shows)) ‖ own)
```

- **What was signed is the deal and the hash of the rules' part.** So whoever judges the book alone can check every signature, and doesn't get to see what the rules were told.
- **`uses` isn't signed.** Whoever enters it asks each program for its `bound` and writes the answer in. A program that is held to too little says no, so a wrong one harms only that entry.
- **Everybody signs the deal in one way.** The case "whoever signed the entry leaves their place empty" goes. An entry whose signature is the payer's own needs no other (§9, C4), so a plain payment has one signature and not two.
- **`brings`** is for what only one contract needs and nobody else should have to read, such as the evidence for a watch. The deal has its hash.
- **The ids of things that begin** are `thing_id(tx, place)` as today. They follow from what was signed, never from the entry around it.

### 2.4 What passes between the layers

```text
rules → book        { signatures, changes: [Change] }
book → contracts    all:  { tx, plan, atMs, log, domain, asks: [{ thing, program, input }], rows, takes, wants, defined, statements, shown }
                    each: { begins: bool, signers: [Id], reads: [{ at, key, value }], brings: null | bytes }
contract → book     Said { once: bool, takes: [Gives], wants: [Gets] }        or a no with a number of its own
book → rules        { left: [{ owner, asset }] }                               who let go of something that can be frozen, and didn't get it back
```

- **The book believes nothing that the rules hand it.** It checks the signatures. A change is only passed on, and Chronolog's runner takes none that wasn't announced for long enough. So rules that are wrong or hostile can say no, and no more.
- **A contract hears no other's answer.** What it wants to see of another one's state is named in `reads`, and the book reads it.
- *`Said` has no state any more:* a contract writes its own. It has no `becomes`, `laws` and `over` either (§2.6).
- *A no* is the outcome's code, `no:<number>`, and `at` says whose it was.
- *What fits:* 1 MiB from the book to all contracts together and 64 KiB for each answer. A test makes the largest entry that the form allows and shows that both are enough.

### 2.5 What a contract is written in

```rust
contract::program!(needs, run);
fn needs(input: &[u8]) -> Needs                                                   // the fuel and the rows of its own that it will look for
fn run(q: &Question, mine: &Mine, state: &mut State) -> Result<Said, No>          // get, has, list, set, drop, add
```

- **The words are a thin shell.** What decides stays plain Rust without them, so Aeneas translates it as now and its laws stay proved over that very source.
- **What a contract reads is paid by its fuel,** the evidence that somebody elsewhere would need included. *Built in Chronolog, on a branch:* 125 instructions a byte, so a unit of fuel is at most 80 bytes. Before, a contract could cheaply make a step that is too large to be shown, and whoever posted it honestly would have lost their bond.
- **The size of a step then follows from two numbers** that every entry has: 9,300 bytes for each topic and 80 for each unit of fuel, beside its own bytes. The limit of 512 KiB is checked by that. The ledger's own count of rows (`size.rs`, `Size.lean`, `SizeCovers.lean`) goes.

### 2.6 A contract's program

- **No contract can change its program, and the stock rules can't either.** They have no word for it. A ledger whose members want that binds rules that hand down `changes`, by the process that a change of the rules takes, and everybody sees it coming ([04 §10](04-PROGRAMS.md)).
- **The book knows the word from the start,** since it hardly ever changes itself. A test runs it under rules of the suites alone (`crates/obedient`) that hand down whatever they like.
- **Every thing begins with the book's notice,** at least `askMs + includeMs` of what vaults may ask for (four days by default). The book itself is under the rules with the same one.
- **A contract that is over** drops its state and says no from then on. Its row stays, so its name is never given again. That takes no word of the kernel's.

### 2.7 Contracts that others extend

A contract with a place for parts does for them what the book does for it: it hands down a question, hears what they say and answers for all of it. So the slot for a handed-in program that the kernel has today goes.

- **The fund** ([examples/fund](../../examples/fund/README.md)) is the first: its owner's part is the program at `thing/<fund>`, strategies stand at `strategies/<name>`. If a strategy is convicted, the fund no longer asks it. That is the way out, and it needs nothing of the kernel.
- *Who may put a part there, and what it has to keep,* is §4.

### 2.8 Findings leave the kernel

A finding is what a ledger works out by itself about another one's step ([07](07-DISPUTES.md)). Today the kernel has a stage for it, and statements that nobody signed.

**The watch asks Chronolog itself.** A program below can ask another module for its verdict, with the evidence from `brings`. So `findings.rs`, `judge.rs`, the stage and the exception for unsigned statements go from the kernel, and what is left of them belongs to `crates/contracts/watch`. On a ledger that others check there is no verdict, as now.

### 2.9 What goes, and where each ability went

| Goes | Its ability |
|---|---|
| `Topic::Program`, `Table::Programs`, `programs` in the body | content that the entry declares |
| the slots `program` and `laws` of a thing, `thing_meta` | the thing's own row, which Chronolog's runner keeps |
| `state` in the answer, `Puts`, `reads` of one's own rows | the contract's own words |
| `Host::ask`, `Judges`, the module's use of `ask` | the runner calls the layers |
| `becomes` | the rules' `changes`, if members want them |
| `over` | §2.6 |
| `instead`, `nextLaws`, `laws`, `admission.rs`, `AdmissionAct` | §4 |
| `limit.changer`, `proposeProgram`, `carryProgram` of the market; `becomes` in `account` | gone on purpose: *nobody* changes the program of a pool that others have money in. Its owner opens another, and people move over when they like |
| `findings.rs`, `judge.rs`, the last stage | §2.8 |
| `size.rs` | §2.5 |
| the empty place among the signatures | §2.3 |
| `IntentBody`, `TransitionIntent` | `Deal`, `Own` |

**What stays:** rows and their terms, the deal, supplies, `once`, `maxGives`, `forSigners`, the kit's builders. `crates/ledger` becomes `crates/rules`.

### 2.10 Proofs and comparisons

The kernel in Lean stays, written from the specs and not from the Rust.

| | |
|---|---|
| **The book** | all that is proved today of value, leave, once, supply and what was shown ([03 §6.3](03-RESOURCES-AND-AUTHORITY.md)), with the rules as an unknown that answers anything. The five sentences of [07 §8.2](07-DISPUTES.md) are the main theorems |
| **The rules** | the laws of freezing; and `rules_only_refuse`: whatever they say, the book's state after is the one before or the one that the book alone would come to |
| **Contracts** | the laws of the bases, as now. `state_by_its_word` and `untouched_state` become the runner's, and stand in Chronolog's models (`WritePhases`, `ProgramTable`) |
| **The step's size** | one theorem in place of `SizeCovers`: evidence is at most `9,300 · topics + 80 · fuel`, over the state tree that is there in Lean |
| **The book's Rust** | its deal (`deal.rs`, without the state) goes through Charon and Aeneas like a contract's base and is proved equal to Lean's `strike`. The book is where a proof is worth most, and today it is only compared |
| **Compared** | outcome, code, topics' roots and each question, on all scenarios, bad entries and random ones, as today |

### 2.11 What has to be measured

With the test program a contract alone took 0.03 ms, with one layer above it 0.21 and with two 0.44 (median, 27 December). To be measured with the real ones, on the same day as today's module: a plain payment, one out of an account of several, a swap; time, fuel, the entry's bytes, the step's evidence.

**The bar:** a plain payment is no larger than today, and takes at most a fifth more time. If it doesn't hold, the cut between the layers is wrong and is looked at again before this lands.

## 3. A vault checks the money book alone

### 3.1 What it goes by

```text
BookOf   { logId, domainId, program: Id, config: Id }          in place of LedgerRules
Step     { input: Id, given: Id, atMs, after: Id }              after: the root of `book` with all below it
```

- **A step is what the book did with one input,** and only entries that the book counted have one. What the rules refused changed nothing in the book, so nobody has to show it.
- **Home judges it with Chronolog's `judge` for one layer** (`given`): the book's module on `input`, with the contracts below. The row that says which program the book has is part of the evidence, and with another one there is no verdict.
- **The root is that of the branch.** A state has one hash for a topic and everything below it (§9, C2). So what else the log or the rules change doesn't show in it.

### 3.2 An exit that home was asked for

An exit can be asked for at home. A post then has to carry it out, or show that the **book**, or a contract that it asks, says no. That the rules said no is no answer.

**So the stock rules let it through, whatever they would say otherwise.** If they didn't, no honest post could exist, and *one* frozen person could close a vault for everybody by asking. A ledger that others check names its home in its config, and its rules refuse nothing that is shown to stand there as a request.

- **A freeze away doesn't hold up an exit.** Whoever has to be able to stop money that has its home elsewhere freezes it there: the exit is then paid into a frozen account. This changes [13 §6.4](13-people.md).
- **The share of §5 must not hold it up either.** Any member can enter it, and `includeMs` is at least three windows.
- *If the rules refuse it all the same,* the vault closes by the last state that stood, and people are paid by that.

### 3.3 When something changes

| Changes | The vault |
|---|---|
| The rules, their config, who governs or orders | notices nothing |
| A contract's program | goes on, if the change stood in the state for the whole notice. Else that step is false |
| The book | doesn't follow. By default it closes by the last state under the old one, which has to have been posted with its data and no open question. Its terms may name the next module, after a notice of at least `askMs + includeMs` |

`strandsVault`, `closesVault` and `VAULT_WOULD_CLOSE` ask only whether the book changes. The reader for each release and the rules' hash in a claim go.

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
| **1. Shown** | One way to let code in: *run the checker here, or take so many claims of so many people*. Claims are counted at the entry's place, for good. A hash is said first and shown later, so that nobody copies. `L + 1` can convict | `admission.rs`, the letting in of `release.ts`, `laws.ts` of the kit |
| **2. Kinds** | A topic says what it takes below itself, and under which laws. The runner compares rows when something begins or is exchanged, and never at an ordinary write | the ledger's `programs: open \| genesis`, the fund's shell |
| **3. Tested** | Where `tested` is yes, the topic above runs the law on each answer and takes a no as a refusal. The entry pays | – |
| **4. TypeScript** | LemmaScript writes a program out for Lean, and the statement comes from the law and never from comments in the file | Dafny (§8) |

- **A way out** belongs to the thing that needs one, is named when it begins, and stands in its row. It answers once the program is convicted. A contract that asks its parts needs none (§2.7).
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
| [00 §6](00-CHRONOLOG-REFACTORS.md) | Which parts of the domain's record may change once it holds value | all, by the rules' process and its notice. What people rely on is said by that process (§2.6) | L |
| | A market for fees, rollups, one public main net | off. The first is answered by §5, and nobody asked for the others | – |
| [03 §6.2](03-RESOURCES-AND-AUTHORITY.md) | The Rust rules aren't proved | the book's deal is (§2.10). The rest stays compared | L |
| [04 §7](04-PROGRAMS.md) | Checkers of a result drawn from all who are there | the same letting in as §4.2, part 1, over a drawn group. `ResultChecker` and its fixed list go | C, L |
| | Shells around the bases aren't proved | they get smaller with §2.5. What is left is tested | L |
| [06 §2.5](06-COMPOSITION-AND-MINIMAL-CORE.md) | When the other log changes its signers by a step | built with that step (row 10 §11), by the rules that are there and modelled (`ClaimWaits`) | L |
| [07 §7.2](07-DISPUTES.md) | The honest witness is never larger than its count | §2.10 | L |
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
| [NATIVE](../NATIVE.md) 1 | A page calls `setUp` | the genesis declares the ledger, with C1 | T |
| 2 | 14 calls of its own for a page | live queries over named rows, in the page's own tables. Each program names its rows itself, contracts too | C, T |
| 5 | A seat in a browser | Chronolog's module, with frames through the page's connection | C, T |
| 6 | Two lists, who orders and who governs | one vote an account, a set in Chronolog's rules | C |
| 8 | A payment is signed twice | §2.3 | C, L |
| [CORE](../CORE.md) | A person's account as a stock program | settled by §2: a bare key needs none, and several devices are the contract `account` | – |
| Tools | Dafny | its three files get their laws in Lean with §4.2, part 4, and it goes. Left are Lean, TLA+ and Rattle | L |

**What a person has to do, and no program can:** the reviews from outside (vaults, hidden payments); who runs a relay that hides addresses; a lawyer on payments nobody can see; an amount from which on an app advises against a name.

## 9. What Chronolog has to have

| | What | For | There |
|---|---|---|---|
| **C1** | **A log can begin with programs below programs.** `start` of the top one says which topics begin below it, with what program, config, notice and genesis, and each gets its own `start` | §2: genesis assets, balances and things lie in the book. Today `start` refuses to begin anything below | no |
| **C2** | **A hash for a topic and all below it,** in the state's tree, in checkpoints and in what is signed. The other session has settled on one tree by names, before the ledger's next format | §3 | no |
| **C3** | Evidence is paid | §2.5 | on a branch |
| **C4** | **An entry whose signature is its payload's own,** taken by the log, with the seal handed to the programs. The runner knows such entries; I found nothing that lets a log take one | §2.3 | in part |
| **C5** | `law`, `shown`, `kind`, as in §4 | §4, §6.3 | no |
| **C6** | The share for each person | §5 | no |
| **C7** | Queries and named rows of a program below, by its topic | reading contracts | to be checked |
| **C8** | Longer names. A part's name with two ids has some 150 bytes, and 160 are allowed with the names above it | §2.7 | no |
| **C9** | People: names, seats in two halves, one vote an account | §6, §7 | no |

## 10. The order

Each step lands on main whole, with its specs, proofs and tests, and with what it replaces gone.

| | Step | Waits for | Done when |
|---|---|---|---|
| **1** | C1, C2, C3, C4, C7, C8 | the release of 0.11.0 | each has its test in Chronolog, and C1 and C2 a model or an existing one that covers them |
| **2** | Laws, part 1 (§4.2) | – | an app and a contract are let in by the same call, and `admission.rs` has nobody left who needs it |
| **3** | **Rules, book, contracts** (§2) | 1, 2 | no name of §2.9 is left; `check:all`; the bar of §2.11 |
| **4** | **Vaults** (§3) | 3 | the model, the five theorems, `false_claim`; a vault goes on through a change of the rules on two real logs |
| **5** | **The share** (§5) | 0.11.0 | the model and the simulation; the old limits are gone. *Side by side with 1 to 4.* |
| **6** | Laws, parts 2 and 3; the fund on them | 3 | a strategy that nobody proved runs tested, one that is proved runs without |
| **7** | Running a log together moves up; one vote an account | 1 | the ledger has no `voters.ts`, `record.ts`, `notice.ts` |
| **8** | TypeScript in Lean (§4.2, part 4) | 2 | the fund's strategy in TypeScript is let in by its proof; Dafny is gone |
| **9** | Seats and names in Chronolog; `hidden` | 3, 5, and 2 for proofs | §6.6 but for the review. Stays off |
| **10** | The rest of §8 that is marked L, C or T | as it says there | each by its line |

*Why in this order:* 3 is what most else stands on, and every format changes with it once. 5 is needed before strangers are let into any ledger. 9 comes last, since it can't be used before a review anyway.

## 11. Attacks this design was held against

By its author, by reasoning. Each gets a test or a place in a model with its step.

| Attack | What stands against it |
|---|---|
| Rules hand the book a false signature, or a change of the watch's program | It checks signatures itself. A change stands announced for the notice, and vaults see it |
| Rules leave out an entry that somebody needs to get out | §3.2 |
| Somebody frozen asks for an exit to close the vault | the rules let it through, so an honest post can carry it |
| A contract reads so much that nobody can show the step | it pays 125 instructions for each byte that could be needed |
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

None of it is built, so each can still go the other way.

1. **A freeze on the other ledger doesn't hold up an exit** (§3.2). *The other way:* freezing moves into the book. Then vaults see it, and the book is larger and has a power over people's money in it.
2. **No pool can be given another program,** not even by whoever its owner named (§2.9). It follows from what you decided about contracts on 27 December. *The other way:* the ledger's rules hand such a right down.
3. **Confidential rows and private messages between logs go,** and hidden coins do their work (§6.5).
4. **No combining of proofs** (§6.3). So a member who checks hidden payments fetches gigabytes a day, as computed, and phones don't check.
5. **Strangers together have one share** (§5.3).
6. **Off the list:** a market for fees, rollups, a public main net, several solvers for a job, proofs within proofs (§8).
