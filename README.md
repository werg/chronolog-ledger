# Chronolog Ledger (`chronolog-ledger`)

A distributed computing and selective-consensus economic ledger designed to sit downstream of [`chronolog`](../chronolog).

Rather than starting from a globally ordered blockchain and bolting applications on top, `chronolog-ledger` starts from the opposite direction: **independently meaningful distributed computations that explicitly state and verify the minimum agreement, disclosure, availability, and resource discipline they require.**

> **Project status (pre-launch):** nothing is publicly launched; the specs describe what the code does and the planned phases ([Spec 06 §4.1](docs/specs/06-COMPOSITION-AND-MINIMAL-CORE.md) lists what exists). Specifically:
> * The ledger runs on Chronolog 0.3.3 (`@chronolog/peer-session` from npm) as a pinned reducer on a hostless page log (`packages/ledger-program`, `packages/runtime/src/ledger-session.ts`). Its state commitment is the root of one Chronolog prolly tree holding the ledger tables; anybody can run a ledger again from its record alone, without having been a member (`packages/runtime/src/record.ts`). A ledger folds by its facts' own times, final by Chronolog's anchors (`decideDomain`), or in the order one orderer, a crash-tolerant or a Byzantine committee agrees on, final by their batch certificates (`packages/runtime/src/profiles.ts`). Each domain's record states its lane, finality verifier, privacy and programs; the ledger registers its interpreter there, and a replica refuses a domain without it. The items still needed upstream are listed in Spec 00 §5.
> * Economic transitions apply provisionally at once and are authoritative once the domain's final cut covers them.
> * The `CRL` reference evaluator (`packages/crl-ref`) and interpreter (`crates/crl-interpreter`, `crl-interpreter.wasm`) agree with the Lean model; ledger bindings run the interpreter. The extended `nanoda-lean4.wasm` proposition/AST checker is Phase 3 work.
> * The ledger's rules are also written in Rust (`crates/ledger`), which is to replace the TypeScript kernel; no ledger runs them yet. The suites give them every request the Lean oracle gets, and both must answer alike.
> * **Six contracts of the kit have no proof as they ship:** `vault`, `checkedVault`, `posts`, `treasury`, `motion` and `person`. Tests and the shared scenarios are all that speaks for them. There were proofs of earlier forms of them, but the contracts have changed since. The proofs about the other contracts, and those about every history of a ledger, are written over the rules from before the topics (Spec 14) and are not checked at present: `formal/lean/CheckAxioms.lean` lists each file with what it promised.
> * Checkpoint-first boot from a Chronolog checkpoint is an explicit trust-bounded optimization, strictly distinct from independently replayed or validity-proven execution.

## Core Architectural Direction

* **Universal Distributed Computing (Path A):** Personal local-first collaborative logs, federated org domains, and public settled domains share one authenticated log and one way to check it, connected across sovereign boundaries by **imports**: single objects, balances or absences, proven under a state the other ledger's committee signed.
* **Resource-Oriented Economic Core (Path B):** Versioned capability objects / extended-UTXO resources validated by transaction-level composition and a predicate-independent Universal Conservation Checker—executing in its domain's order and authoritative at its final cut.
* **Tiny Total Directly-Interpreted Contract Language (`CRL`):** A small, syntactically total, first-order transition language specified and proved in Lean 4, executed inside one fixed, float-free WASM interpreter portable across Node.js, browsers, and Cloudflare Workers (`workerd`), with exact proposition proofs to be checked on-log by an extended `nanoda-lean4.wasm` (Phase 3).
* **Strictly Post-Quantum End-to-End:** ML-DSA-65 (FIPS 204), ML-KEM-768 (FIPS 203), SHA-256, and, for proofs, hash-based systems without a trusted setup, registered in Chronolog.

## Active Foundational Specifications (`docs/specs/`)

**Where the design is heading:** [docs/CORE.md](docs/CORE.md) puts the base on one page, in six ideas. It is a proposal, nothing of it is built, and until it is agreed the specs hold.

| # | Specification | Central Question & Owned Canonical Schemas |
| :--- | :--- | :--- |
| 00 | [00-CHRONOLOG-REFACTORS.md](docs/specs/00-CHRONOLOG-REFACTORS.md) | *What does the ledger take from Chronolog, and what does it still need?* Owns the ledger's registration in a domain, the hash preimage registry and the Strict Ledger CBOR profile; lists the Chronolog primitives used and the upstream asks. |
| 01 | [01-COMPUTATION-AND-EVIDENCE.md](docs/specs/01-COMPUTATION-AND-EVIDENCE.md) | *What is agreed, what was computed, and why believe it?* The questions a reader keeps apart, the ways to believe a state, and where each ability of the old claims and policies went. |
| 02 | [02-TEMPORAL-SEMANTICS.md](docs/specs/02-TEMPORAL-SEMANTICS.md) | *How do time, order, execution, stability and checkpoints interact?* What the reducer receives, and how the ledger uses the two ways to order a domain; checkpoints are Chronolog's. |
| 03 | [03-RESOURCES-AND-AUTHORITY.md](docs/specs/03-RESOURCES-AND-AUTHORITY.md) | *What constitutes ownership, exclusive consumption, conservation, delegation, and economic forks?* Owns resources, objects, capabilities, signed statements, `IntentBody`/`TransitionIntent` and the kernel, which knows no module. |
| 04 | [04-EXECUTABLE-TRANSITION-SEMANTICS.md](docs/specs/04-EXECUTABLE-TRANSITION-SEMANTICS.md) | *What is the smallest total, formally verifiable machine (`CRL`)?* Owns `CRL` grammar/typing/evaluator/cost semantics, `crl-interpreter.wasm`, extended `nanoda` verification, and what predicates see; works out escrow as an example module. |
| 05 | [05-AUTHENTICATED-STATE-AND-WITNESSES.md](docs/specs/05-AUTHENTICATED-STATE-AND-WITNESSES.md) | *What must a verifier possess at scale?* Owns the layout of the ledger tables on one Chronolog prolly tree, whose root is the ledger state commitment, what a witness holds and how a step is run again over one, and scaling budgets. |
| 06 | [06-COMPOSITION-AND-MINIMAL-CORE.md](docs/specs/06-COMPOSITION-AND-MINIMAL-CORE.md) | *How do sovereign authorities compose, and what do we build first?* Owns imports from other ledgers, what a committee signs (`SettlementQC`), the Minimal Core demos, the authoritative **Phase 0–7 roadmap**, and the **11 Phase 0 golden conformance vectors**. |
| – | [COSTS.md](docs/specs/COSTS.md) | *What do a fold and a replica cost today?* Measured figures, and the scripts that give them (`bench/`). |
| 07 | [07-DISPUTES.md](docs/specs/07-DISPUTES.md) | *How can a vault pay only what another ledger's rules produced, even if its whole committee lies?* Owns `LedgerRules`, claims about steps, findings, and the checked vault with its posts, questions and requests. **Not for real money yet:** an outside review and the condition of its §7.2 are open. Vaults work only between ledgers with a named committee so far, not with a ledger run by all its members. |
| 09 | [LEAST-WORK](docs/specs/09-LEAST-WORK.md) | *What is the least work between a payment and its finality?* The agreed direction, not built: one sequence for payments and authority, each payment run once, each signature checked once. |
| 10 | [MEMBER-CONSENSUS](docs/specs/10-MEMBER-CONSENSUS.md) | *How do the members of a ledger run it themselves, so that nobody can leave an entry out?* Built: signed chains whose windows close by themselves, and voters who govern the log. Design for review: extra steps at the edge of a window, presence that runs out, and shards, all in the order of the authors' times. An agreed order stays as an option. |
| 11 | [BATCH-PROGRAMS](docs/specs/11-BATCH-PROGRAMS.md) | *How does Chronolog run the ledger as one module, many transactions at a time, on a state it knows by its root?* Proposal for Chronolog, not built. |
| 12 | [CHANGING-THE-PROGRAM](docs/specs/12-CHANGING-THE-PROGRAM.md) | *How does a ledger that people already use get new rules, and what can its holders rely on?* Design for review: each stretch of the log runs with the program bound for it, a change waits for a time the ledger sets, and the state goes over as it is |
| 13 | [PEOPLE](docs/specs/13-people.md) | *Who is somebody in a ledger, with which devices, and what do they sign?* Design, being built in Rust: persons and devices, the transaction's form and its price, plain payments in fixed bytes, and assets that say whether they can be frozen. |
| 14 | [TOPICS](docs/specs/14-TOPICS.md) | *What can run, become final or be decided apart from the rest?* Format decided, not built: each person and each contract is a topic, with one account for all currencies, and the accounting runs once over the topics a transaction names. |
| 15 | [ONE-WAY-FOR-EACH-THING](docs/specs/15-ONE-WAY-FOR-EACH-THING.md) | *Which mechanisms do the same job, and which one stays?* Design, being checked: three guards against twice, one limit, one permission, one way between ledgers, two presets, ten kinds of rows instead of eighteen tables |
| 17 | [ROWS, PROGRAMS AND LAWS](docs/specs/17-LAWS.md) | *How can anybody's program work with what belongs to others?* Design, nothing built: what somebody puts in stays theirs and says itself how it may leave, so most programs need no proof. Laws and proofs are for pools and for who is chosen |

What of this is not yet a natural part of a log, and what takes its place: [NATIVE.md](docs/NATIVE.md).

## Reviews & Candidate Research

* **Pass-1 Architectural Review:** [2026-12-13-gpt-astra-6.3-review.md](docs/reviews/2026-12-13-gpt-astra-6.3-review.md)
* **Pass-2 Architectural Review:** [2026-12-13-gpt-astra-6.3-review-pass2.md](docs/reviews/2026-12-13-gpt-astra-6.3-review-pass2.md)
* **Latest review (port to Chronolog 0.3.1):** [2026-12-22-review.md](docs/reviews/2026-12-22-review.md)
* **Where this goes next:** [07-MODULAR-LEDGER.md](docs/candidates/07-MODULAR-LEDGER.md), a sketch of a modular, à-la-carte ledger; [RATTLE.md](docs/RATTLE.md), verifying the interpreter's Rust source
* **Candidate Design Archive (later phases — PoS economics, fees, FOCIL, encrypted mempools, PQ STARK circuits, rollups, Mainnet):** [`docs/candidates/`](docs/candidates/README.md)
