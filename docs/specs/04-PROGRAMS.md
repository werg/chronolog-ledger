# 04 — Programs: how a contract speaks

It owns the ask, the question, the answer and what a program costs. Contracts are ordinary WebAssembly programs, decided by the owner on 2026-12-23; the ledger's own contract language is gone. Why most things need no program at all, and which need laws and a proof, is [17-LAWS.md](17-LAWS.md). Code: `crates/book/src/ask.rs`; for whoever writes one, `crates/contract`; the contracts there are, `crates/contracts`; in Lean, `formal/lean/ChronologLedger/Asks.lean`. What of it runs is said in §8. **Decided and not built:** a contract becomes a topic of its own below the ledger, and asks the ledger for what it wants (§10). Until then this page says how it is.

## 1. The idea

**A contract is a *thing*: an account whose word is its program's.** It has balances like anybody, and a small state that only its program writes.

**A program is a function from a question to an answer.** An entry asks a thing. The program is shown what the entry names, and answers with

- what it lets go of its own,
- what it must have got by the end,
- how its own state changes.

Or it says no, and the entry has no effect.

It calls nothing: not the ledger, not another thing, no clock. So nothing happens in the middle of anybody's work, and there is no re-entry to defend against. **The kernel carries out all answers at once or none.** It checks each take against its row and the one line for everybody (Spec 17 §2). So whatever a program answers, nothing is made or lost, nobody's row leaves against its terms, and the worst a bad program can do is to give away what is its own.

- *Things don't hear each other's answers.* Each says what it must get, and the kernel sees whether that came. So the order in which they are asked can't matter to what the kernel does. A program sees the order, and may go by it: an `account` counts only accounts that are asked before it, so that two can't each go by the other.
- *The entry doesn't write the result down beforehand.* Two people who use a pool at the same moment both get through, each at the price that holds when it is their turn, or not at all if they get less than they want.

## 2. The ask

```ts
interface Ask {
  thing: Bytes32 | null        // null: a new one begins here
  program: Bytes32             // the one its asker has agreed to
  laws: Bytes32 | null         // the laws the thing is under, to which any program it ever has must have been let in (Spec 17 §5)
  nextLaws: Bytes32 | null     // the laws that it may go over to here, by its own word (Spec 17 §8)
  instead: { program: Bytes32; rest: Bytes32 } | null   // its own program was convicted, and `program` is the way out that its laws name (Spec 17 §6)
  input: Uint8Array            // what is wanted of it, in the program's own words. At most 16 KiB
  fuel: U32                    // the most work it may take, all of which is paid for
  reads: { at: Bytes32 | null; key: Uint8Array }[]   // rows of state it is shown. null: its own. At most 16
  pays: { of: Bytes32; to: Bytes32 | null }[]        // accounts that its answer may pay, each in one asset. null: its own. At most 16
  lays: U32                    // how many rows it may lay. At most 16
}
```

At most 16 asks in an entry, each thing once, and 64 rows for all of them together (`ask:malformed`).

- **What an entry can reach follows from its bytes alone** ([14-TOPICS.md](14-TOPICS.md)). So the ask says which rows of state are shown and who may be paid in what. A client finds that out by trying the entry on its own copy. An answer that goes beyond it is refused (`ask:beyond`).
- **The program is named,** so its topic is known and nobody is served by code they didn't agree to. If the thing has another one by now: `ask:other_program`. If there is no such thing: `ask:absent`.
- **A thing under laws** says so from its beginning, and every ask names them, or is refused (`ask:other_laws`). Its program must have been let in under them (`program:not_admitted`) and not been convicted since (`program:convicted`). For one that was, the way out answers, and only then (`program:not_convicted`).
- **A new thing** has the id `SHA-256("chronolog-ledger/thing/v1" || txId || uint32be(i))` for ask *i*. It is asked right away, with nothing in its state. So all that ever stands in a thing's state was written by its program. The one exception is the genesis.
- What the signers take can go to it (`to: { kind: 'ask', index }`), so it begins with something in its account. *It can't define its own asset or own anything in the entry in which it begins*, since its id isn't known before the entry is.
- **Its state** is a table in its account's topic: keys from 1 to 64 bytes, values from 1 to 4,096. Under the empty key stands which program it has. It can write the rows of its own that the ask names, and read those of other things. Whoever reads another thing's row waits for whoever writes it, and not the other way round.

## 3. The question

Canonical CBOR (Spec 00 §2.3), a map with these fields:

| Field | |
|---|---|
| `log`, `domain`, `tx`, `plan`, `atMs` | where and when. `atMs` is the time that counts, on which all devices agree |
| `me` | its id. Its own input stands among `asks` |
| `state` | the rows it reads, each with `at`, `key` and `value`, null where there is none |
| `signers` | who signed |
| `asks` | the things asked, in order, each with its program and input |
| `rows` | the rows that the entry takes from: whose, of what, how much is there, and their terms |
| `takes`, `wants` | what the signers let go, to whom and on which terms, and what they must get |
| `defined` | the assets the entry defines, with their ids |
| `statements` | what others signed, and what this ledger found itself ([07](07-DISPUTES.md)). All checked |
| `shown` | rows of other logs, checked by Chronolog: each with its path and value, and the source, root and time it stands under ([06](06-COMPOSITION-AND-MINIMAL-CORE.md) §1) |

All things in an entry are shown the same, but for `me` and `state`.

**What it isn't shown:** other things' answers, how much is in an account beyond the rows named, and anything the entry doesn't name. A list of offers may be incomplete, and a program can't tell. Whoever needs a total keeps it in their own state.

## 4. The answer

```ts
type Answer = { kind: 'no'; number: U32 } | { kind: 'yes'
  takes: { row: U32; amount: U256; to: { kind: 'one'; principalId } | { kind: 'supply' } & SupplyOf; laid: Laying | null }[]   // at most 32
  wants: { of: Bytes32; amount: U256; form: RowTerms | null }[]      // what it must get from others in all. At most 16
  state: { at: U32; value: Uint8Array | null }[]                     // by the place in `reads`, rising. null: the row goes
  becomes: Bytes32 | null                                            // the program it has from now on, which the entry brings
  laws: Bytes32 | null                                               // those it is under from now on, which the ask names as `nextLaws`
  once: boolean                                                      // the mark of what the entry carries out may lie with it (Spec 03 §2.1)
  over: boolean                                                      // it is no thing any more
}
```

- **A take in a thing's name comes from its answer and from nowhere else.** Nobody can sign for a thing. The rows it may take from are its own, or those whose terms name it.
- *An asset whose issuer is a thing* is made by that thing's take from the supply. So assets need no program of their own.
- *`no` with 1001* refuses the entry with `ask:no(1001)`. The numbers are the program's.
- **Anything else is no answer** (`ask:no_answer`): it trapped, ran out of work or memory, wrote something that is no answer, or isn't a program that Chronolog runs. All devices see that alike. So a program is only looked at for its size (256 KiB at most) and its first four bytes when it is added: one that can't run never answers.
- *`once`* is no unless a program says otherwise. It says yes only where those speak who may decide everything about the thing, since that uses up the id for all of them.
- *`becomes`* lets a thing go over to another program, by its present program's word.
- *`laws`* lets it go over to other laws ([17](17-LAWS.md) §8). The program that it has from then on must have been let in under them, whether that is another one or stays (`program:not_admitted`, `program:convicted`). Laws can be exchanged for others and never dropped.
- *Money that is still in the account of a thing that is over* can't be taken out by anybody. So a program hands out everything first.

## 5. How it is run

A module exports `memory`, `alloc(length)` and `call(pointer, length)`, as the ledger's own does ([11-BATCH-PROGRAMS.md](11-BATCH-PROGRAMS.md) §2), but has no words to ask the state. The question goes in, the answer comes out.

- **No imports, and a fresh instance for each question.** So an answer depends on the question alone.
- **Chronolog's runner runs it.** The ledger's module says `ask` with the program's bytes, the question and its limit, and gets the answer or none.
- **Work, depth of calls and memory are counted in the module itself** by Chronolog's rewriting, so every engine stops it at the same place. A device that has no memory left stops and tries again; that is no outcome.
- *Floating point is allowed.* The rewriting makes every "not a number" the same one. Amounts are whole numbers all the same.

**What it costs** (Spec 03 §2.2). One unit of fuel is 10,000 instructions, as everywhere in Chronolog. **The entry pays for all the fuel it names, used or not,** besides 15,000 for each ask, 100 for each row the ask names, and the entry's bytes once more, since every thing is shown all of them. So what an entry counts follows from its bytes, no outcome holds a number that a compiler or an engine could change, and whoever orders knows the sum before anything runs. A client tries the entry first and names a little more than it took.

## 6. When somebody else checks a step

A step of ledger A is shown to ledger B (Spec 07). B's module asks A's to judge it. A's rules find an ask in it, and need the program's answer.

1. The program is a row of A's state. The step has read it, so its bytes are in the evidence, checked against A's root.
2. A's module hands them to the host with the question, just as at home.
3. The host runs the program and hands back the answer. The program asks nobody.

So a judge goes two modules deep and never more: **whoever is asked by a module that was itself asked gets no answers.** A step in a ledger that others check carries no evidence about a third one, so it never needs any.

- *What it adds to the size of a step* (Spec 07 §7): the program's bytes, and each row of state counted at the most it can have, whatever is in it. So nobody but the author decides whether a step fits.
- *What it adds to the work:* the fuel the entry names, which are in its count already.
- Whoever checks with a proof has to prove the program's run too. That is possible, since it is WebAssembly like the rest, and it isn't cheap. So a ledger that lives by proofs prefers rows.

## 7. The contracts there are

`crates/contracts`, each a program of some 40 to 120 KB. The words the kit has for them are in `packages/kit/src`.

| Program | What it is for |
|---|---|
| `account` | Anything about which several decide: a joint account, a board, an office, one person with several devices. Members with weights and a threshold do anything in its name; a member can be a key, another account, or whoever holds a unit of an asset. They give *rights* to take from it or to make some of an asset it issues: to whom, how much in all, at once and in a period, from when until when, passed on or not, ended at any time. Each right says whether the members gave it (`agreed`): anybody can begin an account for somebody and put a right for themselves in it, so whoever takes an account for a person's own looks at that. Changes of its rules can be made to wait, and be stopped; helpers let somebody back in who lost every device. Who agrees one after the other leaves their word in it, with the whole plan for the others to look at: it counts for just that plan and until its time, can be taken back, and is gone once the plan is carried out. What is left of others any member clears away after its time. It keeps notes |
| `jobs` | What somebody is to do outside the ledger, such as a payout: each job stands there until its keeper says it is done. No money lies with it ([Spec 15 §1](15-ONE-WAY-FOR-EACH-THING.md)) |
| `vesting` | Something that becomes somebody's over time, or is locked until a day. Somebody may be able to stop it |
| `market` | A pool of two assets, with shares. Its first owner can choose that only so much of it leaves in a day, who can stop its trading, and who may give it another program ([17-LAWS.md](17-LAWS.md) §8, §9) |
| `vault`, `claims` | An asset of one ledger used on another ([06](06-COMPOSITION-AND-MINIMAL-CORE.md)) |
| `watch` | Lets anybody check what another ledger did ([07](07-DISPUTES.md)) |

*What is only an example* lies in `crates/examples` and isn't released, such as [a fund](../../examples/fund/README.md) for which somebody's proved strategy trades, and the base of [a fund that many pay into](../../crates/examples/mandate/README.md), which no contract uses yet.

*Escrow is an account:* the buyer's money lies in one of which both are members, with a right for the buyer and the arbiter to send it to the seller until the deadline, one for the seller to send it back, and one for anybody to send it back from the deadline on (`escrow` in `account.ts`). Deposits, holds, allowances and standing offers are rows with terms and need no program at all (`rows.ts`).

*What a long computation came to is a note* in the account of its checkers (`recordResult`, `resultAt` in `results.ts`). A program too long for every replica to run is run as a derivation of Chronolog's, whose id names it with all it was given. Each checker runs it again and agrees to what came out; the account says how many of them it takes. Any contract that trusts them reads the note, as it reads any other account's state (`reads` with `at`). To pay for the work is an escrow with the checkers as arbiter. `ResultChecker` (`packages/runtime/src/result-checker.ts`) does it on a checker's device. *Still to come:* checkers drawn from all members who are there, in place of a fixed list.

**What is proved about them.** Each that pools or chooses rests on a base in plain Rust, and Charon and Aeneas turn that very source into Lean, where the laws are proved (`scripts/contracts.sh prove`). The sentences are for whatever questions come, in whatever order.

| Base | Laws |
|---|---|
| `rights` (`account`, `vesting`) | Nothing is decided below the threshold, nor when nobody said yes. A right never gives more than its total, more at once than it says, or more in a period. What has become somebody's stays theirs |
| `pool` (`market`) | Whatever terms somebody submits, no trade makes a share worth less. Whoever leaves gets the exact part of everything |
| `leaving` (`market`) | Whoever leaves is through in as many days as was said at the most, whatever others do. No more than the days' parts gets out, whoever asks and with what. What people wait for stays there. Only shares that count by then, and enough of them, stop it. It always answers |
| `passage` (`vault`) | A vault closes only when nobody showed that the other ledger was alive, and then for good. What lies in it is enough for all it owes, if the other ledger keeps its rules |
| `dispute` (`watch`) | What was put up is there to the last coin. A post about which somebody asked for a step that can't be shown never stands |

*Not proved:* what stands around a base, which reads the question and writes the answer; it is tested, by itself and through the kernel. That what is taken by a right counts for the whole line it came from. The programs without a base.

## 8. What of it runs

The kernel in Rust with its host for the suites, and the same in Lean. There a program is a given function from question to answer, so what is proved about the kernel holds whatever programs there are (`answered_by_its_program`, `state_by_its_word`, Spec 03 §6). Lean works out each question itself, and has to have asked the same one as Rust (`conformance/kit-parity.test.ts`, `transition-parity.test.ts`). The contracts of §7 and the kit for them.

On a log Chronolog's host runs them (`examples/fund/fund-log.test.ts`, `packages/runtime/src/ordered-ledger.test.ts`).

*Not yet:* jobs, something to be done outside the ledger ([15](15-ONE-WAY-FOR-EACH-THING.md) §1), until when a thing's state serves as its outbox. Drawing who checks the result of a process (§7).

## 9. Where the abilities of CRL, objects and capabilities went

| Before | Now |
|---|---|
| A language with bounds of its own, a type checker, an encoding, an evaluator in Rust and one in Lean | WebAssembly, and any language that gives it |
| Sure to end, and at a known cost | the fuel an entry names |
| An object under a program, with a version and a datum | a thing with its state. No version, so nobody's entry fails because somebody else was first |
| An object with an owner: a record, a document | a note in the state of their `account` |
| Redeemers for inputs, outputs, takes, supplies, grants, revocations | one ask, with one input |
| `guards`, the list of programs to be asked | the asks name them |
| A new contract is let in by its program | it is asked when it begins, and writes its own state |
| An asset with a program that decides over making it | an asset whose issuer is a thing |
| The same program deciding over destroying it | gone: whoever has something may destroy it. Who wants to hear of it takes it in and destroys it |
| Capabilities to act or to mint, with limits, periods, delegation, revocation | rights in the state of an `account`, also for the assets it issues |
| Offices given out by the log's authority | an `account` whose members are accounts or keys |
| `ledger.consumed`, an effect for each contract that was used | a row in the thing's state; a job, once there are jobs |
| Escrow, treasury, office, person, hold, offer, vesting, vault, checked vault as programs | §7, and rows with terms |
| Theorems about contracts in CRL | proofs about the Rust, for those that pool or choose. About the others nothing is proved |

**What is lost:** that one small evaluator, proved to end, is all there is to trust. Now it is Chronolog's rewriting and the engine. The ledger rests on both already, since its own rules run there.

## 10. Contracts as topics below the ledger

> How it gets built, with the forms and what goes: [28 §2](28-WHAT-IS-LEFT-TO-BUILD.md).

*Decided by the owner on 2026-12-27. Not built: messages and gates between topics are Chronolog's to build, after its topic tree.*

Today a contract's state lies in its account's topic, but for Chronolog the program of that topic is the ledger. The contract's code is known to the ledger alone, which adds, calls, exchanges and reads it by ways of its own (§2 to §5). Chronolog has all of these for topics. The second set goes.

**Between the ledger's rules and its contracts lies the money book** ([07 §8](07-DISPUTES.md), decided the same day). What this section calls the ledger is two topics, one above the other: the rules, which look at the form and at who may enter, and can say no; and the book, which asks the contracts, hears them and keeps the balances. So the gate around the contracts is the book's, and that around the book is the rules'.

**A contract is an ordinary topic below the ledger, with its own program and its own state.** Its program gives its new state and messages, such as "pay Ann 5 from my account". The ledger is an ordinary topic too, with a **gate** around what is below it: nothing that goes in or out there passes it by. A gate has two halves, and each is called at most once for an entry:

1. *In, before the contracts.* The ledger looks at the entry's form, who signed, whether the rows are there and whether each program was let in under its laws ([17](17-LAWS.md)). So nobody has others run programs for nothing. It hands each contract the deal as it stands (`Question`, §3), so a contract knows nothing of the ledger's rows, and changes nothing yet.
2. *The contracts,* each once, on its state from before the entry. None hears another's answer.
3. *Out, after them.* The ledger gets all messages at once. If one contract failed or said no, all is refused, as now, and this half doesn't run. It goes by its rules: each takes only what is its own, nothing made and nothing lost. It says yes or no.

**What a no undoes** *(agreed with Chronolog's session on 2026-12-27; to be modelled there before it is built).* What the *in* halves write stays, always, such as what is counted toward somebody's limit. A no there ends the way down, and there is one kind of no. The contracts and the *out* halves count together or not at all.

- *Why not "refused at the door, so nothing is kept":* a contract that others extend has an *in* of its own, and anybody may have written it. If its no undid what was counted, everybody could be made to run programs for nothing.
- *A contract that begins in an entry* begins with the contracts and not on the way down, so it isn't there if they are refused.

What contracts send up in an entry is what `out` is given, all at once in the same step (taken over by Chronolog's session on 2026-12-27, not built). Sent later, a payment could still be refused after the contract has written that it let go of the money. Down and up are no circle, since the two halves are two steps. **No topic waits for another in the middle of its run,** so nobody finds one half done. A contract that wants to hear what came of it reads it, or gets a message of a later entry.

What has to hold:

- **Each state has one author.** The ledger never writes a contract's state, and a contract never the ledger's. Balances are the ledger's. A gate never changes what somebody signed.
- **A contract cannot change its own program, and the ledger's rules give nobody the right to** *(the owner, 2026-12-27; it replaces "exchanged by its present program's word alone")*. So a contract is unchangeable as long as the rules stay as they are. The members can give their rules such a right, by the process that a change of the rules takes, for the ledger is governed by all of it together and by nobody below or beside it. What that process asks for is the strength of the promise: how many votes, and how long a notice. A client says just that before somebody puts money in, and never "nobody can change this".
- **An exchange is announced first.** It stands in the state with its time, not before the notice in force is over, and Chronolog's runner holds to that whatever the rules say. Ending a contract, setting another state and shortening the notice wait as long, and the rules are under a notice themselves. Else a vote for rules without a notice would exchange every contract the same minute.
- **What a notice can't do:** those above can refuse entries while it runs, and money that is bound in a contract for longer can't leave in time. For money that has its home in another log there is a way out that doesn't go through them ([07 §8](07-DISPUTES.md)). For money that is the ledger's own there is none.
- **The topics that an entry touches follow from its bytes,** those of other contracts that it reads too. So contracts that have nothing to do with each other run side by side. The rules and the book are on the way of every entry, and must not put them all in one line: each account, row and supply is a part of the book's state with an order of its own, as now ([14](14-TOPICS.md)), and what is only added to, such as an account that many pay into, keeps nobody waiting.
- **What an entry can count follows from its bytes:** it names the fuel for each contract, and all of it counts.
- **Within one domain only.** Between domains nothing happens in one step: that is what [06](06-COMPOSITION-AND-MINIMAL-CORE.md) is for.
- **Where others check steps** ([07](07-DISPUTES.md)), contracts are WebAssembly without imports, the entry names the rows they read and write, and which program a topic has can be shown from the state. That replay should be Chronolog's, for every topic with a gate above it. On other ledgers a contract can be any program that Chronolog runs.

**Contracts that others extend.** Whatever a ledger can do for contracts, a contract can do for topics below itself: hold a gate, hand down a question, take messages, and set laws for all that is below ([17 §13](17-LAWS.md)). So a fund is a contract with a place for strategies below it, a market one with a place for ways to set a price, and a group's account one with a place for its rules. Who may put something there is the contract's to say, and what it has to keep is said once, for all that will ever come. The slot for a submitted program that the kernel has for this today (`laws`, the owner's part around it) goes.

Open, to be measured before anything is built: what a step costs if balance and state are two topics and no longer one, and what each gate more on the way costs.
