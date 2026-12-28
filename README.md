# Chronolog Ledger (`chronolog-ledger`)

A distributed computing and selective-consensus economic ledger designed to sit downstream of [`chronolog`](../chronolog).

Rather than starting from a globally ordered blockchain and bolting applications on top, `chronolog-ledger` starts from the opposite direction: **independently meaningful distributed computations that explicitly state and verify the minimum agreement, disclosure, availability, and resource discipline they require.**

> **Project status (pre-launch):** nothing is publicly launched; the specs describe what the code does and the planned phases (each spec says at its top what is built). Specifically:
> * A ledger is its rules, its money book and its contracts, each a WebAssembly program with a topic of its own, one below the other (`crates/rules`, `crates/book`, `crates/contracts`). A Chronolog log binds the first, and every device runs them all (`packages/runtime`). Their state lies in Chronolog's state tree. Anybody can run a ledger again from its record alone, without having been a member (`packages/runtime/src/record.ts`). A ledger counts its entries by their own times, or in the order that one orderer, a crash-tolerant or a Byzantine committee agrees on (`packages/runtime/src/profiles.ts`). What it takes from Chronolog, and what it still needs there, is in [Spec 00](docs/specs/00-CHRONOLOG-REFACTORS.md).
> * Economic transitions apply provisionally at once and are authoritative once the domain's final cut covers them.
> * Lean has the same rules, written from the specs. The suites give both every request, and both must answer alike.
> * The rules themselves are proved in Lean: that nothing is made or lost, who may do what, that nothing happens twice, and that a history keeps them. So are the parts of the contracts that pool money or choose between people, over their Rust source. What stands around those parts, and the other contracts, is tested and not proved ([Spec 04 §7](docs/specs/04-PROGRAMS.md)).
> * A replica can start from a Chronolog checkpoint. That is believing whoever signed it, and is never shown as if the state had been run again.

## Core Architectural Direction

* **Universal Distributed Computing (Path A):** Personal local-first collaborative logs, federated org domains, and public settled domains share one authenticated log and one way to check it, connected across sovereign boundaries by **shown rows**: any row of the other ledger, or that it isn't there, under a state that the other log's own signers signed.
* **An economic core of rows and programs (Path B):** what somebody puts in stays theirs and says itself how it may leave, and a program decides only where that isn't enough (Spec 17). The money book checks every deal by itself, whatever the programs answer. It runs in its domain's order and counts at the final cut.
* **Contracts in any language that gives WebAssembly** (Spec 04): a function from a question to an answer, without imports and under a limit. Those of the kit are Rust, with proofs in Lean over their source where they pool or choose.
* **Strictly Post-Quantum End-to-End:** ML-DSA-65 (FIPS 204), ML-KEM-768 (FIPS 203), SHA-256, and, for proofs, hash-based systems without a trusted setup, registered in Chronolog.

## Active Foundational Specifications (`docs/specs/`)

**Where the design is heading:** [docs/CORE.md](docs/CORE.md) puts the base on one page, in six ideas. It is a proposal, partly built (it says which parts), and until it is agreed the specs hold.

| # | Specification | Central Question & Owned Canonical Schemas |
| :--- | :--- | :--- |
| 00 | [00-CHRONOLOG-REFACTORS.md](docs/specs/00-CHRONOLOG-REFACTORS.md) | *What does the ledger take from Chronolog, and what does it still need?* Says how a ledger runs in a log, who can make it final and who governs it; owns the hash preimage registry and the Strict Ledger CBOR profile; lists the Chronolog primitives used and the upstream asks. |
| 01 | [01-COMPUTATION-AND-EVIDENCE.md](docs/specs/01-COMPUTATION-AND-EVIDENCE.md) | *What is agreed, what was computed, and why believe it?* The questions a reader keeps apart, the ways to believe a state, and where each ability of the old claims and policies went. |
| 02 | [02-TEMPORAL-SEMANTICS.md](docs/specs/02-TEMPORAL-SEMANTICS.md) | *How do time, order, execution, stability and checkpoints interact?* What the reducer receives, and how the ledger uses the two ways to order a domain; checkpoints are Chronolog's. |
| 03 | [03-RESOURCES-AND-AUTHORITY.md](docs/specs/03-RESOURCES-AND-AUTHORITY.md) | *Who has what, how does it move, and what keeps it from being made or lost?* Owns assets, rows and their terms, things, marks, signed statements, the entry in its layers, the order of the checks and their prices, and what a fork of a ledger is worth. |
| 04 | [04-PROGRAMS.md](docs/specs/04-PROGRAMS.md) | *What is a contract?* A WebAssembly program that is asked and answers. Owns the ask, the question and the answer, the contracts there are, and what is proved about them. |
| 05 | [05-AUTHENTICATED-STATE-AND-WITNESSES.md](docs/specs/05-AUTHENTICATED-STATE-AND-WITNESSES.md) | *What must a verifier possess at scale?* Owns the topics' tables and keys in Chronolog's state trees, what a witness holds and how a step is run again over one, and scaling budgets. |
| 06 | [06-COMPOSITION-AND-MINIMAL-CORE.md](docs/specs/06-COMPOSITION-AND-MINIMAL-CORE.md) | *How does a ledger act on what another one says?* Owns how rows of another log are read, and the bridge: an asset of one ledger used on another. |
| – | [COSTS.md](docs/specs/COSTS.md) | *What do an entry, a replica and a payment among several members cost?* Measured figures, and the scripts that give them (`bench/`). |
| 07 | [07-DISPUTES.md](docs/specs/07-DISPUTES.md) | *How can a vault pay only what another ledger's money book produced, even if its whole committee lies?* Owns `BookOf`, claims about steps and the evidence for them, and the checked vault with its posts, questions and requests. **Not for real money yet:** a model, some proofs and an outside review are open (its §8). Vaults work only between ledgers with a named committee so far, not with a ledger run by all its members. |
| 09 | [LEAST-WORK](docs/specs/09-LEAST-WORK.md) | *What is the least work between a payment and its finality?* The agreed direction, not built: one sequence for payments and authority, each payment run once, each signature checked once. |
| 10 | [MEMBER-CONSENSUS](docs/specs/10-MEMBER-CONSENSUS.md) | *How do the members of a ledger run it themselves, so that nobody can leave an entry out?* Built: signed chains whose windows close by themselves, and voters who govern the log. Design for review: extra steps at the edge of a window, presence that runs out, and shards, all in the order of the authors' times. An agreed order stays as an option. |
| 11 | [BATCH-PROGRAMS](docs/specs/11-BATCH-PROGRAMS.md) | *How does Chronolog run the ledger's programs, one below the other, on a state it knows by its root?* Built. |
| 12 | [CHANGING-THE-PROGRAM](docs/specs/12-CHANGING-THE-PROGRAM.md) | *How does a ledger that people already use get new rules, and what can its holders rely on?* Each stretch of the log runs with the program bound for it, a change that voters decide waits 14 days unless the ledger says otherwise, and the state goes over as it is |
| 13 | [PEOPLE](docs/specs/13-people.md) | *Who is somebody in a ledger, what keeps a request from being paid twice, and who can freeze what?* Built, but for payments that hide who pays whom and names that nobody can connect with a person. |
| 14 | [TOPICS](docs/specs/14-TOPICS.md) | *What can run, become final or be decided apart from the rest?* Built: each person, contract and row is a topic, with one account for all currencies, and the money book runs once over the topics a transaction names. What becomes final by account is built as well. |
| 15 | [ONE-WAY-FOR-EACH-THING](docs/specs/15-ONE-WAY-FOR-EACH-THING.md) | *Which mechanisms do the same job, and which one stays?* Design, being checked: three guards against twice, one limit, one permission, one way between ledgers, two presets, ten kinds of rows instead of eighteen tables |
| 17 | [ROWS, PROGRAMS AND LAWS](docs/specs/17-LAWS.md) | *How can anybody's program work with what belongs to others?* Built: rows that say how they may leave, so most programs need no proof, proofs for pools and for who is chosen, and laws that somebody's code has to keep before it gets in, which are Chronolog's. Design: laws down the topic tree. |
| 18 | [END TO END](docs/specs/18-END-TO-END.md) | *What is proved from what somebody sees to what the ledger does?* Built: the approval window's sum is the kernel's, and over any history nothing leaves a key but what its person was shown. Design: releases that name their build, receipts that others can check |
| 19 | [PROVABLE INTERFACES](docs/specs/19-PROVABLE-UI.md) | *Is what somebody presses what their money does?* Built: apps in Lean over a ledger that pay, set money aside, share a pool or an account and stop an agent ([what is there](formal/pay/README.md)), proved from the press to the ledger. How such apps are written, shown and let in is Chronolog's package `@chronolog/ui`. |
| 20 | [FOUNDATION COMPLETENESS](docs/specs/20-FOUNDATION-COMPLETENESS.md) | *What separates the prototype from production?* A list of what is missing. Work costs nothing, and a limit for each person is the log's to build. |
| 21 | [ON-LOG PLATFORM](docs/specs/21-ON-LOG-PLATFORM.md) | *What does a log keep of how things were made?* Built: whoever may write offers another app for a page, and the device of whoever picks it checks its proofs before it runs. One app works over any number of ledgers. Not built: builds on a log, the list of what is proved. |
| 22 | [AGENT ECONOMY](docs/specs/22-AGENT-ECONOMY.md) | *How do autonomous agents hold capital, buy compute, and subcontract safely?* Built: a purse with a reserve, limits for each epoch, a lane for computation, tasks that a named verifier releases, and an owner who can change its limits and stop it (`crates/contracts/agent`, `packages/kit/src/agent.ts`). The limits are proved over the Rust (`crates/contracts/runway/proof`), and the owner has a proved app. |
| 23 | [VERIFIED COMPUTE](docs/specs/23-VERIFIED-COMPUTE.md) | *How do agents pay for LLM compute?* Built: a market with escrow, bonds, disputes and a record for each provider (`crates/contracts/compute`, `packages/kit/src/compute.ts`). Whether a run was honest is an arbitrator's word; no vendor's attestation is connected. Tested, not proved. |
| 25 | [ZK AUTO-RESEARCH](docs/specs/25-ZK-AUTO-RESEARCH.md) | *Application blueprint: curator-run private-task ZK benchmarks over core Chronolog sealed cross-domain/cross-log primitives.* Built as an example (`crates/examples/benchmark`, `examples/benchmark-demo`) with query budgets, scores that a named verifier signs, and a prize paid when the winner reveals the key. |
| 26 | [CONFIDENTIAL MARKETS & SOLVERS](docs/specs/26-CONFIDENTIAL-MARKETS-AND-SOLVERS.md) | *How do hidden amounts, fair auctions and routing across pools work?* Built: an auction of sealed bids with one price for all winners (`crates/contracts/solver_auction`, `packages/kit/src/auction.ts`), and jobs that go to whichever solver offers most (`crates/contracts/solvers`, `packages/kit/src/solvers.ts`). Hidden amounts are design. |
| 27 | [SEALED ENTRIES](docs/specs/27-FLAT-SEALED-ENTRIES.md) | *How can an entry stay sealed until its place is certain, and value cross between logs unseen?* The first is built as the two contracts of Spec 26; the second is a draft. |
| 28 | [WHAT IS LEFT TO BUILD](docs/specs/28-WHAT-IS-LEFT-TO-BUILD.md) | *What is not built yet, in which order does it come, and what goes with it?* Built: rules, book and contracts as topics, and vaults that check the book alone. Design: laws down the tree, a share for each person, hidden payments, names, and the rest of all specs. |

What of this is not yet a natural part of a log, and what takes its place: [NATIVE.md](docs/NATIVE.md).

## Reviews

* **Pass-1 Architectural Review:** [2026-12-13-gpt-astra-6.3-review.md](docs/reviews/2026-12-13-gpt-astra-6.3-review.md)
* **Pass-2 Architectural Review:** [2026-12-13-gpt-astra-6.3-review-pass2.md](docs/reviews/2026-12-13-gpt-astra-6.3-review-pass2.md)
* **Port to Chronolog 0.3.1:** [2026-12-22-review.md](docs/reviews/2026-12-22-review.md)

[RATTLE.md](docs/RATTLE.md) is about the other way to prove things about contracts: over their very bytes.
