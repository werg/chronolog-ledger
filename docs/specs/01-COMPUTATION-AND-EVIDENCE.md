# 01 — What Is Agreed, What Was Computed, and Why to Believe It

**Status:** describes what the code does. Rewritten 2026-12-23: the general system of claims and policies that stood here is gone, since nothing used it. §4 says where each of its abilities is now.
**Companion specifications:** [00](00-CHRONOLOG-REFACTORS.md) · [02 — Time and order](02-TEMPORAL-SEMANTICS.md) · [05 — State](05-AUTHENTICATED-STATE-AND-WITNESSES.md) · [06 — Between ledgers](06-COMPOSITION-AND-MINIMAL-CORE.md) · [07 — Disputes](07-DISPUTES.md)

This page owns no format. It says which questions a reader of a ledger has to keep apart, and which ways there are to answer them.

## 1. Eight questions, and no ranking

"Final" is not one thing that a ledger has more or less of. These eight questions are independent of each other:

| # | Question | Answers a ledger can have |
|---|---|---|
| 1 | **Authority:** who may write, bind programs, change the rules? | One owner, voters together, a committee, whoever has some asset |
| 2 | **Order:** how do entries get their place? | By their own times, final by anchors; or in batches, by one orderer, a crash-tolerant or a Byzantine committee ([Spec 02 §3](02-TEMPORAL-SEMANTICS.md)) |
| 3 | **Conflict:** two valid entries want the same thing. Who wins? | The earlier in the order; the other is refused by name |
| 4 | **Computation:** why believe that this state follows from those entries? | §2 |
| 5 | **Availability:** can one go on from here, or only look? | The whole history, a checkpoint with what came after it, or a single row with its path |
| 6 | **Disclosure:** who sees what? | Everybody, the members of a domain, or the reader of one row |
| 7 | **Recovery:** what happens when keys or members are lost? | Recovery by the owner or helpers; a new committee named by the authority. What is final stays |
| 8 | **Resources:** what can no entry do, whatever it says? | Conservation, ownership and bounds of the kernel ([Spec 03](03-RESOURCES-AND-AUTHORITY.md)) |

Why they cannot be put in one line:

- **A proof that a program ran right says nothing about which entries count.** Nor does it say whether the state is the newest, whether it can be continued, or whether anybody honours the asset.
- **Agreed entries are no agreed state.** Anchors and batch certificates fix the entries and their order. Whoever believes a state believes one of the ways in §2 as well.
- **One key and a committee can both make a prefix final.** The difference is whom one trusts, so an app names it.
- **A copy is not the original.** A fork repeats the whole history correctly, under another log id. Whether its money counts is for those to say who redeem it ([Spec 03 §4](03-RESOURCES-AND-AUTHORITY.md)).

So three things are always decided apart: **which entries count** (the domain's verifier), **what they add up to** (the program), and **whether that is worth something to me** (whoever relies on it).

## 2. Ways to believe a state

| Way | What one needs | Whom one trusts | Code |
|---|---|---|---|
| **Be a replica** | The log | Nobody about the computation; the domain's verifier about the order | `openLedger`, `readFinal` |
| **Run the record** | One file, and the log's id | The same, without ever having been a member | `exportRecord`, `replayRecord` |
| **Start from a checkpoint** | The checkpoint and what came after it | The owner or admin who signed it, for everything before it | `exportCheckpoint`, `installLedgerCheckpoint` |
| **Take the signers' word** | A row with the way to it, and the votes under the state (`showRows`) | As many of that log's signers as the reader asks for, wherever their keys come from | Chronolog's `checkShown`, `LedgerSession.setSource` |
| **Have a step shown** | The claim, and the nodes that one step reads | That one person looks and asks in time | [Spec 07](07-DISPUTES.md), `crates/contracts/watch/src/judge.rs` |

**The record** (`packages/runtime/src/record.ts`) is the genesis, every signed entry of the ledger and of the log's authority, and what makes them final. Nothing in it is believed. The genesis must be the one the log's id names; signatures, roles and finality are checked as in any replica; and every transaction is run again by the rules the reader has. It comes to the final state itself, so whoever ran the record can tell whether a state somebody signed is the true one.

- A record can leave out the latest entries. It shows *a* final state, and not that there is no later one.
- It opens the whole ledger to whoever gets it. The log's other domains stay out. The exception: where guests may write, Chronolog limits them over all public domains ordered by author time together. A ledger that is one of those cannot be decided without the others, so they come along.
- A replica that started from a checkpoint does not have it all, and refuses to write one (`RECORD_HISTORY_MISSING`).

**A checkpoint is a shortcut, and an app says so.** It is never shown as if the state had been run again.

## 3. Rules for whoever relies on something

1. **The reader brings the pins.** Which log, which program, which committee: none of it is taken from the evidence itself. A contract has them in its terms, a program outside in its own settings (the source rule in `examples/committee-demo`).
2. **What a reducer decides rests on bytes in the entry and on signed config alone.** Never on a device's clock, its cache or the network. Otherwise two replicas would disagree.
3. **Something missing is no verdict.** Neither for nor against. It counts against whoever had to bring it, and only where a rule says so ([Spec 07](07-DISPUTES.md)).
4. **A device that fails decides nothing** (`HostFaultError`, [Spec 02 §5.2](02-TEMPORAL-SEMANTICS.md)).
5. **Two signed states for one place are kept.** They show who signed both.
6. **The newest cannot be proven.** A reader can only ask for something no older than a time of its choice.

## 4. Where each ability of the old system went

Until 2026-12-23 this page described `ClaimBundle`, `VerifiedClaim`, `AcceptancePolicy` and `PolicyContext`, and `CertifiedExport` in Spec 06 was built on them. No program outside the tests used any of it. The certificates of committees went with them when Chronolog 0.4.0 brought one way between logs.

| It could | Now |
|---|---|
| Show an object of another ledger, with the committee's signatures and the path | `ShownPart` ([Spec 06 §1](06-COMPOSITION-AND-MINIMAL-CORE.md)): any row of its state, or that something is *not* there. It works inside a transaction |
| Run the entries again instead of believing | `replayRecord`, with a real ledger behind it. Before, the caller had to supply that part |
| Let the reader say whom to believe | A source, set in the reading log and named in a contract's terms; the pins of a program outside |
| Bind evidence to one recipient, and use it once | The contract notes in its own state what it has paid for, by the row's name |
| Let evidence run out | The program is told the time of the state and compares |
| Open the ledger's root in a checkpoint | `showRows` on a signed checkpoint: the way from its root to any row (`examples/committee-demo`) |
| Check a final cut offline | Chronolog's own `verifyFinalityCertificate` |
| Run one transition over its witness (`verifyStep`) | Chronolog's `judge` runs the ledger's money book over the step's evidence; the contract `watch` says what comes of the verdict |
| Bind a proof of a step to its effects | The step's claim commits to its outcome and root ([Spec 07 §3.1](07-DISPUTES.md)) |
| Register a proof system | An entry of the kind `proof` in Chronolog's registry. What gets proven, and how cheaply, is Chronolog's `docs/PROOFS_BY_DESIGN.md` |
| Combine conditions into a policy ("this committee or a proof, and no older than…") | A contract's program, which can say anything a policy could |
| Say that somebody promises to keep the data (`externally-retained`) | **Not replaced.** It was a signed promise, and nothing ever made or checked one |

## 5. Tests

| What must hold | Test |
|---|---|
| A record gives the state that a member has, for each kind of order, and shows up a state all members signed that never was | `packages/runtime/src/ordered-ledger.test.ts` |
| The same for a ledger final by anchors; without the anchors nothing is final | `examples/committee-demo/committee-demo.test.ts` |
| Left-out certificates, changed signatures and another log are noticed | `ordered-ledger.test.ts` |
| Beside a public domain in which guests write | `packages/runtime/src/record.test.ts` |
| A state is believed only with enough weight, for the right log, program and time | `committee-demo.test.ts`, `packages/kit/src/bridge.test.ts`, `packages/runtime/src/ordered-bridge.test.ts` |
| A checkpoint signed by somebody who may not is refused | `examples/escrow-demo/escrow-demo.test.ts` |
