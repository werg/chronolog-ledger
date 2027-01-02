# 04 — Programs: how a contract speaks

It owns the ask, the question and the answer. Contracts are ordinary WebAssembly programs of Chronolog's, each at a topic of its own below the money book, decided by the owner on 2026-12-23 and 2026-12-27. Why most things need no program at all, and which need laws and a proof, is [17-LAWS.md](17-LAWS.md). Code: `crates/book/src/ask.rs`; for whoever writes one, `crates/contract`; the contracts there are, `crates/contracts`; in Lean, `formal/lean/ChronologLedger/Asks.lean`. How programs stand below programs is Chronolog's (its `docs/BATCH_PROGRAMS.md`, "Programs below a program").

## 1. The idea

**A contract is an *account* whose word is its program's.** It has balances like anybody, in `book/account/<id>`, and a state that only its program writes, in `book/state/<id>`. Its id is the hash of what it begins with ([03 §1.2](03-RESOURCES-AND-AUTHORITY.md)).

**An entry asks such an account.** Its program is shown the deal and answers with

- what it lets go of its own,
- what it must have got by the end.

What it wants to keep it writes into its own state. Or it says no, and the entry has no effect.

It calls nothing: not the book, not another contract, no clock. So nothing happens in the middle of anybody's work, and there is no re-entry to defend against. **The book carries out all answers at once or none.** It checks every give against the account that gives it and the one line for everybody (Spec 03 §2.3). So whatever a program answers, nothing is made or lost, nothing leaves any account against its own word, and the worst a bad program can do is to give away what is its own.

- *Programs don't hear each other's answers.* Each says what it must get, and the book sees whether that came. So the order in which they are asked can't matter. A program sees the order, and may go by it: an `account` counts only accounts that are asked before it, so that two can't each go by the other.
- *The entry doesn't write the result down beforehand.* Two people who use a pool at the same moment both get through, each at the price that holds when it is their turn, or not at all if they get less than they want.
- **Each state has one author.** The book never writes a contract's state, and a contract never the book's.

## 2. The ask

```ts
interface Ask {
  at: Bytes32                  // the account
  program: Bytes32             // the one its asker has agreed to
  first: { salt: Bytes32; input: Uint8Array } | null  // it begins here. Then `at` is the id of program, salt and input. At most 16 KiB
  input: Uint8Array | null     // what is wanted of it, in the program's own words. At most 16 KiB. null only where it begins and that is all
  brings: Bytes32 | null       // the hash of what it alone is shown, which lies beside the deal
  reads: { at: Bytes32; key: Uint8Array }[]          // rows of other accounts' states that it is shown. At most 16
  pays: { of: Bytes32; to: Bytes32 }[]               // accounts that its answer may pay, each in one asset, also its own. At most 16
  fuel: U32                    // the most work it may take, all of which counts
  maxGives: { of: Bytes32; max: U256 }[] | null      // no more than this may leave it here, and of nothing else (Spec 18 §6)
  forSigners: Bytes32[] | null // whose signatures this ask hears. null: all signers'. Named, even as none: no account's word either
}
```

At most 16 asks in an entry, each account once. An ask has `first`, `input` or both (`ask:malformed`).

- **Which accounts and topics an entry can reach follows from its bytes alone** ([14-TOPICS.md](14-TOPICS.md)). So the ask says whose states' rows are shown and who may be paid in what. A client finds that out by trying the entry on its own copy. An answer that goes beyond it is refused (`ask:beyond`, `ask:exceeded_cap`). *Its own rows a contract reads and writes without naming them,* since nobody but those who ask it waits for its topic.
- **The program is named,** so nobody is served by code they didn't agree to. If another stands there by now, or nothing has begun there: `program:other`. The program isn't called then. The entry declares the program as its content, so whoever gets the entry can get the program.
- **It begins where an ask has `first`.** The id fixes all of that, so anybody may bring it and chooses nothing. The book checks the id, the runner that nothing has begun there (`program:begun`). Whoever comes second sends the entry again without `first`. So all that ever stands in a contract's state was written by its program.
- **Its id is known before it begins,** so it can be paid and named like any account: as who gets something, who may take from an account under `terms`, or the issuer of an asset. A signer's give can pay it in the entry in which it begins. An asset can be defined in its name there, if its word agrees to the deal.
- **What only one contract needs lies in `brings`,** such as the evidence for a watch. Nobody else has to read it, and the deal has its hash.
- **Whoever reads another account's row waits for whoever writes it,** and not the other way round.

## 3. The question

Canonical CBOR (Spec 00 §2.3), in two parts.

*All that are asked are told the same* (`Question`):

| Field | |
|---|---|
| `log`, `domain`, `tx`, `plan`, `atMs` | where and when. `atMs` is the time that counts, on which all devices agree |
| `asks` | the accounts asked, in order, each with its program, `first` and input |
| `from` | the accounts and supplies that the deal gives from: whose and of what. *Not how much is there:* a program counts that itself (§4) |
| `gives`, `wants` | what the signers give, to whom and whether it is theirs already, and what they must get |
| `defined` | the assets the entry defines, with their ids |
| `statements` | what others signed, all checked |

*And each what is its own* (`Mine`): `me`, its id; `signers`, who signed for it; `reads`, the rows of others that its ask names, null where there is none; `brings`, what lies beside the deal for it alone.

What the entry is shown of other logs, Chronolog gives to every program itself ([06](06-COMPOSITION-AND-MINIMAL-CORE.md) §1).

**What it isn't shown:** other programs' answers, how much is in any account, and anything the entry doesn't name. A list of offers may be incomplete, and a program can't tell. Whoever needs a total keeps it in their own state.

**What a contract is told comes from the book, and never from the rules.** Else new rules could tell it of a payment that never was, and it would pay out for it ([07 §8](07-DISPUTES.md)).

**All of it has to fit** into the 1 MiB that Chronolog hands down to all contracts together. So what a deal is told and brings, what it is shown and 18,700 bytes for each row in `reads` (one `MAX_VALUE_BYTES` row of 18 KiB plus CBOR framing) may come to 960 KiB (`can_be_told`, `bounds:exceeded`). `conformance/limits.test.ts` makes the largest entry that this allows and has every contract told all of it.

## 4. The answer

```ts
interface Word {
  gives: { to: To; from: U32; owed: boolean; amount: U256 }[]        // from its own account, or from the supply of an asset that it issues. At most 32
  keeps: { of: Bytes32; amount: U256 }[]                             // at least so much of this asset is left with it afterwards. At most 16
  wants: { of: Bytes32; to: Bytes32; amount: U256 }[]                // what somebody must get from others in all. At most 16
  agrees: { kind: 'no' } | { kind: 'deal' } | { kind: 'to'; accounts: Bytes32[] }
  relies: Bytes32[]                                                  // sorted: whose agreement this word rests on, each asked before it
}
```

- **`owed`: this is theirs already** ([03](03-RESOURCES-AND-AUTHORITY.md) §2.3). A payout that anybody can send, such as an escrow whose time is over or wages that have vested, says it, and is no price of anything. A price that the program pays on behalf of its account says `false`. The kit's crate has `pays_out` for the first and `spends` for the second.
- **`keeps`** is how a program sees to it that its money is there: it counts what it has let in, never what lies in its account, which it isn't told. It needs no place in the question's `from` of its own. Money that somebody simply paid to it is counted the same way: an ask says how much, the program adds it and keeps that much, and the book refuses it if less is there (`fund` of `agent`, `more` of a claim in `vesting`).
- **A want can be for anybody,** since all it can do is refuse.
- **`agrees`** says how far the word goes beyond its own account. `deal`: it decides about everything of its account, so the mark of what the entry carries out may lie with it, assets may be defined in its name, and it freezes ([03](03-RESOURCES-AND-AUTHORITY.md) §2.1, §1.2). `to`: it has looked at what those accounts are asked here, and it is what it wants.
- **`relies`** says: I say this if these agree. Each stands earlier in `asks` and agrees to the deal, or to this account (`word:not_agreed`), so no two rest on each other (`no_circle`). `Question::speaks` is how a program asks whether somebody speaks: a signer, or one asked before. An ask that names its `forSigners`, even as none, rests on nobody (`word:not_agreed`): the signature that an account agreed with is not for it.
- **A give from a contract's account comes from its answer and from nowhere else.** Nobody can sign for it.
- *An asset whose issuer is a contract* is made by that contract's give from the supply. So assets need no program of their own.
- **A no has a number:** `no:1001`. The numbers are the program's, and `at` in the outcome says whose it was.
- **Anything else is no answer.** One that isn't in this form is `ask:no_answer`. A program that traps, or takes more work or memory than it may, is stopped by the runner (`program:work_limit`), at the same place on every device.
- **Where several say no,** the no that counts is that of the first of them by the name of its topic, which is the order in which the runner asks. The order in the deal, which `relies` looks back along, plays no part in it.
- **A contract that is over** drops its state, writes down that it is over and says no from then on. Its row stays, so its name is never given again. *Money that is still in its account* can't be taken out by anybody, so a program hands out everything first.

## 5. How it is written and run

```rust
contract::program! { needs, begin, run, first: Opening, input: Wish, rows: ROWS }
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs         // from what it is begun and asked with alone: how much work, and whose keys it looks at
fn begin(first: Opening, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No>
fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No>
```

- **The macro reads what it is told** as the types that stand there. What isn't in that form is `no:2` before the program sees it.
- **The macro calls `begin` where the ask has `first`, then `run` where it has `input`,** and puts the two words together: the gives, keeps and wants of both, what either agrees to, and whom either relies on. A no from either is the answer. A program that keeps nothing to begin with takes empty first words (`solver_auction`).
- **What a program is asked its needs with** (`bound`) is `{ first: bstr | null; input: bstr | null }` (`Told`): the input of `first`, and the ask's `input`.
- **The macro is a thin shell** around Chronolog's words. What decides stays plain Rust without them, so its laws can be proved over that very source (§7). One in another language says the same words itself.
- *Its state* are rows: keys from 1 to 64 bytes, values to 18,432 (18 KiB; `MAX_VALUE_BYTES`). That covers an `account` `OpenWord` of up to 16,000 bytes (`MAX_PLAN`) plus all 64 possible voters (`own` + `helpers`) and keeps cross-contract `reads` within `can_be_told` (1 MiB `given`), `READ` fuel (`600` units/read), and checkable-step witness bounds (`<= 512 KiB`, with rows over 4,096 bytes carried beside the witness in 4 KiB pieces).
- **It has no imports but those words, and a fresh memory for each call.** So an answer depends on the question, the state and what the runner checked, and on nothing else.
- **A small memory is cheap.** Each call begins with the memory that the module was compiled with, written anew. So all modules of the ledger come with 320 KiB and an allocator that begins inside of it (`crates/door`).
- *Floating point is allowed.* The runner's rewriting makes every "not a number" the same one. Amounts are whole numbers all the same.
- **It can ask another module for its verdict** (`State::verdict`), which is how a `watch` checks what another ledger did ([07](07-DISPUTES.md)). On a ledger that others check there is none.

**What it costs** (Spec 03 §2.2). It runs on the fuel that its ask names and on what it takes to be told the deal. *All of that counts for the entry, used or not,* and what the contract reads and writes is paid from it, with the evidence that somebody elsewhere would need. So what an entry counts follows from its bytes, no outcome holds a number that a compiler could change, and whoever orders knows the sum before anything runs. A client tries the entry first and names a little more than it took.

### 5.1 Words: what a module says of itself

*"I hope that our system is capable of handling arbitrary ledger interactions and not just payments"* (the owner, 2027-01-02). So somebody has to be able to read what they tell a contract of which their window never heard. Each module carries a description of that in a custom section, `words`, which the runner passes over.

```rust
record! { Job { from: Id = "from" as "Who ordered it", what: Rc<[u8]> = "what" as "What is to be done" (text), } }
choice! { Wish { Done = "done" as "Say that jobs are done" { names: Vec<Id> = "names" as "Jobs that are done" (row "job/") }, } }
```

- **It can't drift from the program.** The macros that read a value write its description (`record!`, `choice!`, `names!`, `rows!`, `program!`), and `conformance/kit-parity.test.ts` reads by it all that the kit's suites tell a contract, and every row that one keeps.
- **Nobody can exchange it.** A program's id is the hash of its module. A page hands over the bytes, and who gets them checks that (`wordsOf`).
- **It holds** the types of `first`, `input`, `brings`, of the statements that it goes by and of the rows of its state. Each field and case can have a *label* for people and a *unit*: a time (`time`, `span`), a part of 10,000 (`bps`), an asset (`asset`), so much of the asset that stands there (`sum book:of`), one of a list (`item`), a row of its state (`row "job/"`), text in bytes (`text`), or bytes that are themselves such a value (`holds`). The form is at the top of `crates/book/src/described.rs`. One in another language writes the same text.
- **A label is its maker's word.** It is at most 80 letters, all of one writing (Latin, Cyrillic, Greek, Japanese and so on), with plain punctuation: no digit, quote, bracket or sign of a currency, no word of just the letters O, l and I that looks like a number ("lOO"), no letter of another writing, no circle around one, nothing that isn't seen and nothing that runs from right to left. So it can't break out of the place where a window puts it. *It can still say anything in words, also "five hundred" or "this window checked it", and letters can still look like a number ("I-O-O", "lÖÖ", a Cyrillic "ЗОО"). No pattern would catch them all.* So a window marks each label as its maker's. A module with another label has no words, and neither has one that names more than 64 types of statements or 64 kinds of rows.
- **Whoever shows an input shows all of it.** `told` gives its lines, `written` makes the bytes out of those lines again, and both have to be the same.
- *A module without words* is a contract like any other. Somebody who is asked about it sees the bare names of its fields, and a warning.

What a window makes of them is in [18 §4.1](18-END-TO-END.md).

## 6. A contract's program stays

- **No contract can change its program, and the stock rules give nobody the right to.** They have no word for it. That the stock rules have none is the design's choice. So a contract is unchangeable as long as the rules stay as they are.
- **The members can give their rules that right,** by the process that a change of the rules takes, for the ledger is governed by all of it together and by nobody below or beside it. The book passes such a change on (`RulesToBook.changes`), for the contracts that the entry itself names (`program:invalid_change`), and the runner carries it out. What that process asks for is the strength of the promise: how many votes, and how long a notice. A client says just that before somebody puts money in, and never "nobody can change this".
- **It is announced first.** It stands in the state with its time, not before the notice in force is over, and Chronolog's runner holds to that whatever the rules say (`program:early`). Ending a contract, setting another config and shortening the notice wait as long, and the book is under a notice itself. Else a vote for rules without a notice would exchange every contract the same minute. Every contract begins with the book's notice, four days unless a ledger says otherwise.
- **The new program has to say that it goes on from the old one's state** (`adopts`, `program:follows`). The contracts there are say that of none.
- **What a notice can't do:** those above can refuse entries while it runs, and money that is bound in a contract for longer can't leave in time. For money that has its home in another log there is a way out that doesn't go through them ([07 §8](07-DISPUTES.md)). For money that is the ledger's own there is none.

`conformance/changes.test.ts` runs the book under rules that hand down whatever they like.

### 6.1 Contracts that have parts

**Whatever the book does for contracts, a contract can do for topics below itself:** hand down a question, hear what they say, and answer for all of it (`program_with_parts!`, with `begin`, and `admit` and `settle` in place of `run`). Where it only begins, nothing is handed down. A part has a program and a state of its own, and none below it. The [fund](../../examples/fund/README.md) is the first: its owner's rules are the program at the account, and strategies stand at `strategies/<name>`. What a contract demands of its parts, and who may put one there, is [17 §13](17-LAWS.md).

### 6.2 When somebody else checks a step

A vault that goes by a [watch](07-DISPUTES.md) has the away ledger's book judged, and with it every contract that the entry asked, each from the evidence. Which program a contract has stands in its own topic, so one witness shows both. The size of what has to be shown follows from the entry alone (Spec 07 §7).

## 7. The contracts there are

`crates/contracts`, each a program of some 80 to 160 KB, and the watch with 290. The words the kit has for them are in `packages/kit/src`.

| Program | What it is for |
|---|---|
| `account` | Anything about which several decide: a joint account, a board, an office, one person with several devices. Members with weights and a threshold do anything in its name; a member can be a key, another account, or whoever holds a unit of an asset. They give *rights* to take from it or to make some of an asset it issues: who may use it and to whom, how much in all, at once and in a period, from when until when, whether what is taken may pay for things, passed on or not, ended at any time. A right may also let its holder *reserve*: lay what it could take in a new account under `terms` that only one payee takes from, the one the right names where it names one, for so long at most. Its holder can be any program, which is asked and can only say no: the limits hold whatever it answers. Nothing need lie in the account when a right is given. The rules, rights and notes that it begins with are in its id, so whoever takes one for theirs compares that. Whatever came later its members gave. Changes of its rules can be made to wait, and be stopped; helpers let somebody back in who lost every device. Who agrees one after the other leaves their word in it (`say`, up to `MAX_PLAN = 16,000` bytes for `OpenBody`), with the whole plan for the others to look at, for both `Act` and `Change` (`word: Option<Id>`): it counts for just that plan and until its time, can be taken back, and is gone once the plan is carried out. Whenever new rules take effect (`Change` or `Finish`), every open word of the account is dropped too, since words were agreed under the old rules and none may be used under new ones. What is left of others any member clears away after its time. It keeps notes |
| `jobs` | What somebody is to do outside the ledger, such as a payout: each job stands there until its keeper says it is done. No money lies with it ([Spec 15 §1](15-ONE-WAY-FOR-EACH-THING.md)) |
| `terms` | Something set aside: who may take it, where it may go, for what price, how much in each period, until when ([17 §2](17-LAWS.md)). One account for each, which is over when nothing is left |
| `vesting` | Something that becomes somebody's over time, or is locked until a day. Somebody may be able to stop it. What anybody pays to it beside that is the beneficiary's at once: whoever claims says how much |
| `market` | A pool of two assets, with shares. Its first owner can choose that only so much of it leaves in a day, and who can stop its trading ([17-LAWS.md](17-LAWS.md) §9). Nobody changes its program: an owner opens another pool, and people move over when they like |
| `vault`, `claims` | An asset of one ledger used on another ([06](06-COMPOSITION-AND-MINIMAL-CORE.md)) |
| `watch` | Lets anybody check what another ledger did ([07](07-DISPUTES.md)) |
| `agent` | A treasury that an autonomous agent spends from, within limits that its owner set ([22](22-AGENT-ECONOMY.md)) |
| `compute` | A market for computation, with peers who are drawn to check and judges for what they differ on ([23](23-VERIFIED-COMPUTE.md)) |
| `tasks` | Tasks that run again and again for pay, with standbys, beats, bills that anybody concerned can ask about, and runs that pay within limits ([32](32-STANDING-TASKS.md)) |
| `solver_auction`, `solvers` | Sealed bids for one lot, and for who carries out a swap ([26](26-CONFIDENTIAL-MARKETS-AND-SOLVERS.md)) |

*What is only an example* lies in `crates/examples` and isn't released, such as [a fund](../../examples/fund/README.md) for which somebody's proved strategy trades, and the base of [a fund that many pay into](../../crates/examples/mandate/README.md), which no contract uses yet.

*Escrow is an account:* the buyer's money lies in one of which both are members, with a right for the buyer and the arbiter to send it to the seller until the deadline, one for the seller to send it back, and one for anybody to send it back from the deadline on (`escrow` in `account.ts`). Deposits, holds, allowances and standing offers are accounts under `terms` (`terms.ts`, [17 §2](17-LAWS.md)).

*What a long computation came to is a note* in the account of its checkers (`recordResult`, `resultAt` in `results.ts`). A program too long for every replica to run is run as a derivation of Chronolog's, whose id names it with all it was given. Each checker runs it again and agrees to what came out; the account says how many of them it takes. Any contract that trusts them reads the note, as it reads any other account's state (`reads` with `at`). To pay for the work is an escrow with the checkers as arbiter. `ResultChecker` (`packages/runtime/src/result-checker.ts`) does it on a checker's device. *Still to come:* checkers drawn from all members who are there, in place of a fixed list.

**What is proved about them.** Each that pools or chooses rests on a base in plain Rust, and Charon and Aeneas turn that very source into Lean, where the laws are proved (`scripts/contracts.sh prove`). The sentences are for whatever questions come, in whatever order.

| Base | Laws |
|---|---|
| `rights` (`account`, `vesting`, `terms`) | Nothing is decided below the threshold, nor when nobody said yes. A right never gives more than its total, more at once than it says, or more in a period. What has become somebody's stays theirs. `dispatch_wish` gates every wish: only `Act` or `Take` emits gives, helpers alone never agree to a deal or spend, `Change` enforces the timelock, only an allowed `Act` or `Change` drops its open word, and only an allowed `Change` or `Finish` drops all open words |
| `conditions` (`terms`) | Nobody but the owner takes without paying at least the price of each begun piece. The owner can leave at any moment, or from the end on where it is bound, and before that takes nothing. Others take only on the word and where it was said, from the first day until the end, never more than is left. Taking in pieces costs no less. What goes back is owed. What is begun to pay for an offer pays for that one, and just its price |
| `pool` (`market`) | Whatever terms somebody submits, no trade makes a share worth less. Whoever leaves gets the exact part of everything |
| `leaving` (`market`) | Whoever leaves is through in as many days as was said at the most, whatever others do. No more than the days' parts gets out, whoever asks and with what. What people wait for stays there. Only shares that count by then, and enough of them, stop it. It always answers |
| `passage` (`vault`) | A vault closes only when nobody showed that the other ledger was alive, and then for good. What lies in it is enough for all it owes, if the other ledger keeps its rules |
| `dispute` (`watch`) | What was put up is there to the last coin. A post about which somebody asked for a step that can't be shown never stands |
| `runway` (`agent`) | Ordinary spends and subtasks preserve `minRunwayReserve` and per-tx/per-epoch caps; compute spends never touch encumbered funds; `amend` forgets nothing spent; `killSwitch` returns `max(0, held - encumbered)` |
| `powers` (`agent`) | Who may do what with an agent's purse in which state. An owned agent approves nothing for itself and never gets what is left; a stop stops its retirement too; only the agent or whom it pays settles an order for less; what an old owner, key or reviewer approved binds nothing, whatever comes after |
| `compute_sla` (`compute`) | Every sum is its plain formula; at the end nothing is made or lost, a wrong claim earns nothing and costs its bond, a right one is paid, silence of the judges earns nothing of the escrow, who checks and is right keeps pay and stake, and every job can end |
| `tasks_base` (`tasks`) | Over any order of steps nothing is made or lost, and every open bill or act has a lock of its own. One unanswered question or wrong leaf takes the whole bill, and whoever shows all that is asked is paid in full. One seat is paid for a slot, none bills it twice, it acts once, and every bill ends |
| `auction` (`solver_auction`) | Sealed-bid uniform-price clearing matches supply without over-allocation and charges one clearing price to all winners |
| `offers` (`solvers`) | Turn ordering picks the highest valid opened offer, computes forfeited vs returned bonds, and conserves all posted bonds |

*Not proved:* what stands around a base, which reads the question and writes the answer; it is tested, by itself and through the book. That what is taken by a right counts for the whole line it came from. The programs without a base.

## 8. What of it runs

All of the above, on a log (`examples/fund/fund-log.test.ts`, `packages/runtime/src/ordered-ledger.test.ts`) and in the suites, in Chronolog's runner in both. In Lean a contract is a given function from question to answer, so what is proved about the ledger holds whatever contracts there are (`answered_by_its_program`, Spec 03 §6). Lean works out each question itself, and has to have asked the same one as the Rust (`conformance/kit-parity.test.ts`, `transition-parity.test.ts`).

*Not yet:* laws for what stands below a contract ([17 §13](17-LAWS.md)). Until when a contract's state serves as its outbox ([15](15-ONE-WAY-FOR-EACH-THING.md) §1). Drawing who checks the result of a process (§7).

## 9. Where the abilities of CRL, objects and capabilities went

| Before | Now |
|---|---|
| A language with bounds of its own, a type checker, an encoding, an evaluator in Rust and one in Lean | WebAssembly, and any language that gives it |
| Sure to end, and at a known cost | the fuel an entry names |
| An object under a program, with a version and a datum | an account under a program, with its state at a topic of its own. No version, so nobody's entry fails because somebody else was first |
| An object with an owner: a record, a document | a note in the state of their `account` |
| Redeemers for inputs, outputs, takes, supplies, grants, revocations | one ask, with one input |
| `guards`, the list of programs to be asked | the asks name them |
| A new contract is let in by its program | it is asked when it begins, and writes its own state |
| An asset with a program that decides over making it | an asset whose issuer is a contract |
| The same program deciding over destroying it | gone: whoever has something may destroy it. Who wants to hear of it takes it in and destroys it |
| Capabilities to act or to mint, with limits, periods, delegation, revocation, and reserving within them | rights in the state of an `account`, also for the assets it issues |
| Offices given out by the log's authority | an `account` whose members are accounts or keys |
| `ledger.consumed`, an effect for each contract that was used | a row in the contract's state; a job |
| Escrow, treasury, office, person, hold, offer, vesting, vault, checked vault as programs | §7, `terms` among them |
| A contract that exchanges its own program or laws (`becomes`, `laws`, `nextLaws`), or answers by another one after a conviction (`instead`) | the rules' `changes`, for a ledger whose members want that (§6). A contract with parts stops asking one (§6.1) |
| Rows of its state that the ask names and the answer writes, `over` | the contract reads and writes its own state |
| Theorems about contracts in CRL | proofs about the Rust, for those that pool or choose. About the others nothing is proved |

**What is lost:** that one small evaluator, proved to end, is all there is to trust. Now it is Chronolog's rewriting and the engine. The ledger rests on both already, since its own rules run there.
