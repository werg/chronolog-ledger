# Chronolog Ledger (`chronolog-ledger`)

A distributed computing and selective-consensus economic ledger built on top of [`chronolog`](../chronolog)'s unified Domain / CALM runtime.

Rather than starting from a globally ordered blockchain and bolting applications on top, `chronolog-ledger` starts from the opposite direction: **independently meaningful distributed computations that explicitly state and verify the minimum agreement, disclosure, availability, and resource discipline they require.**

## Core Architectural Direction

* **Universal Distributed Computing (Path A):** Personal local-first collaborative logs, federated org domains, and public settled domains share one authenticated log, evidence, and verification model, connected across sovereign boundaries via narrow **certified exports**.
* **Resource-Oriented Selective-Consensus Core (Path B):** Versioned capability objects / extended-UTXO resources where owned objects transition without global ordering, contested shared objects use ordered settlement, and bounded escrow allowances enable accountable economic activity even inside eventual domains.
* **Tiny Total Directly-Interpreted Contract Language (`CRL`):** A small, syntactically total, first-order transition language specified and proved in Lean 4, executed inside one fixed, float-free WASM interpreter portable across Node.js, browsers, and Cloudflare Workers (`workerd`), with proofs checked on-log by `nanoda-lean4.wasm`.
* **Strictly Post-Quantum End-to-End:** ML-DSA-65 (FIPS 204), ML-KEM-768 (FIPS 203), SHA-256, and transparent hash-based proof backends behind a pluggable `ProofBackend` interface.

## Active Foundational Specifications (`docs/specs/`)

| # | Specification | Central Question |
| :--- | :--- | :--- |
| 00 | [00-CHRONOLOG-REFACTORS.md](docs/specs/00-CHRONOLOG-REFACTORS.md) | Which breaking refactors (`CR-1`–`CR-8`) make upstream `chronolog` cleanest, and what are the exact downstream ramifications (Tendriller, checkpoints, wire formats)? |
| 01 | [01-COMPUTATION-AND-EVIDENCE.md](docs/specs/01-COMPUTATION-AND-EVIDENCE.md) | What exactly has been computed, agreed upon, and verified? (`ClaimEvidence` & `AcceptancePolicy`) |
| 02 | [02-TEMPORAL-SEMANTICS.md](docs/specs/02-TEMPORAL-SEMANTICS.md) | How do authored time, ordering, execution, stability, recovery fences, and checkpoints interact? |
| 03 | [03-RESOURCES-AND-AUTHORITY.md](docs/specs/03-RESOURCES-AND-AUTHORITY.md) | What constitutes ownership, exclusive consumption, conservation, bounded delegation, and economic forks? |
| 04 | [04-EXECUTABLE-TRANSITION-SEMANTICS.md](docs/specs/04-EXECUTABLE-TRANSITION-SEMANTICS.md) | What is the smallest total, formally verifiable machine (`CRL`) capable of expressing real economic applications portably? |
| 05 | [05-AUTHENTICATED-STATE-AND-WITNESSES.md](docs/specs/05-AUTHENTICATED-STATE-AND-WITNESSES.md) | What must a verifier possess to validate a transition or continue computation at scale? (`@chronolog/prolly` witnesses) |
| 06 | [06-COMPOSITION-AND-MINIMAL-CORE.md](docs/specs/06-COMPOSITION-AND-MINIMAL-CORE.md) | Under what conditions may one authority rely on another, and what is the sharpest minimal core + Phase 0–7 roadmap? |

## Reviews & Candidate Research

* **Architectural Review:** [2026-12-13-gpt-astra-6.3-review.md](docs/reviews/2026-12-13-gpt-astra-6.3-review.md)
* **Candidate Design Archive (later phases — PoS economics, fees, FOCIL, encrypted mempools, PQ STARK circuits, rollups, Mainnet):** [`docs/candidates/`](docs/candidates/README.md)
