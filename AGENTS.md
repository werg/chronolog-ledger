# Working with Chronolog Ledger (`chronolog-ledger`)

`chronolog-ledger` is the resource-oriented economic core and distributed computing extension being designed downstream of [`chronolog`](../chronolog).

## What stands above everything below

Set by the owner: build the cleanest, most complete system. The project is not public, so nothing is kept, delayed or bent for compatibility with what exists. The principles below were written by agents. They describe the design, and give way when a cleaner one needs it: change the text in the same commit.

## Core Architectural Principles

1. **Single Schema Ownership:** Every canonical type has exactly one owning spec listed in [`docs/specs/00-CHRONOLOG-REFACTORS.md`](docs/specs/00-CHRONOLOG-REFACTORS.md); other specs MUST import rather than redefine it. No format is frozen before the first public release.
2. **Why to believe a state (`01-COMPUTATION-AND-EVIDENCE.md`):** Which entries count, what they add up to and whether that is worth something are three questions, answered apart. What a reducer decides rests on bytes in the entry and on signed config alone, never on local clocks, caches or the network. Whoever relies on something brings the pins (log, program, committee); none come from the evidence. What is missing is no verdict. A start from a checkpoint is somebody's word and is never shown as if the state had been run again.
3. **Sovereign Domains on Chronolog (`00-CHRONOLOG-REFACTORS.md`):** A ledger is a domain of a Chronolog log, whose topics are bound to the ledger's module. The domain's record (lane, finality, privacy, fact fuel) is Chronolog's, and so is everything that both need: entries and their order, finality, the state tree and its proofs, canonical CBOR, checkpoints, records, and who governs a log. The ledger uses it from the npm release that every `package.json` pins, and has no second one of any of it. What is missing in Chronolog is built there.
4. **Order and Finality (`02-TEMPORAL-SEMANTICS.md`):** A ledger folds in Chronolog's authored order `(authorTime, factId)` or in the order its members agreed on (`ordered`, `replicated`, `consensus`), as whoever makes its log chooses; apps show provisional results at once without waiting for finality, and economic results are authoritative at the final cut decided by the domain's declared finality verifier (Chronolog's anchors or batch certificates), through `queryFinal` / `factStatus`. A `SettlementQC` is evidence about a state for others and never decides finality.
5. **Resource-Oriented Linear Core (`03-RESOURCES-AND-AUTHORITY.md`):** Model economic value as versioned capability objects (`immutable`, `owned`, `shared`) with `U256` fungible amounts everywhere, non-circular `IntentBody` → `txId` → materialized `ObjectId`, state-derived required predicates, transaction-level composition, and an independent Universal Conservation Checker. Distinguish resource identity, representation, issuance authority, redemption authority, and application forks explicitly.
6. **Directly-Interpreted Formal Core (`04-EXECUTABLE-TRANSITION-SEMANTICS.md`):** High-stakes economic predicates are written in `CRL` (syntactically total, bounded, float-free Lean 4 core) and run by the reference evaluator (`packages/crl-ref`) or the fixed, float-free WASM interpreter (`crates/crl-interpreter`; its evaluator is the safe-Rust `core` crate), chosen by the signed binding config; the two agree with Lean on outcome and fuel. Exact theorem propositions checked by an extended `nanoda-lean4.wasm` verifier are Phase 3 work.
7. **Strictly Post-Quantum & Tier-1 Deterministic:** ML-DSA-65, ML-KEM-768, SHA-256, BLAKE3 for the state tree, and hash-based proof systems without a trusted setup, registered in Chronolog and never here. Whoever deletes something says where each of its abilities went. Zero classical public-key crypto; zero host-native addons on the verification path; zero `f32`/`f64` floats in contract execution or ledger CBOR.
8. **One Running Kernel, One Independent Check:** The ledger's rules run in one implementation, Rust (`crates/ledger`), and Lean, written from the specs and not from the Rust, is the independent evaluator it is compared with on the golden vectors and on random states. TypeScript has encoding, API and storage, and no rules. Spec 06 gives an order of work, not a permission to start: nothing waits for a phase.

## Checks

The repository has no CI and no remote. Run `pnpm check:all` (`scripts/check-all.mjs`) before every commit that changes behavior, and record its summary in the commit or review. It fails closed: a missing tool or artifact, a skipped, todo or empty test, or any unexpected result exits non-zero.

| Step | What must hold |
| :-- | :-- |
| tools | node ≥ 22, pnpm, `lake` (elan), `cargo` from `~/.cargo/bin` (rustup, honours `rust-toolchain.toml`), `java`, `node_modules` installed |
| typecheck | `pnpm typecheck` exits 0 |
| tests | every test file runs and every test passes; none skipped, todo or empty. The three-way vector suites (`golden-vectors`, `transition-parity`, `act-capability`, `prolly-parity`, `effect-ids`, `native-parity`, `rust-parity`, `judge-parity`) must be among them: Lean oracle, TS kernel with the reference and WASM CRL, reducer in Node and QuickJS; `native-parity` compares the interpreter's Rust core built for this machine with the wasm |
| lean | `lake build` with 0 warnings; no `sorry`, `admit` or `native_decide` in code; `formal/lean/CheckAxioms.lean`: nothing in the library uses more than `propext`, `Classical.choice` and `Quot.sound`, and the main theorems are there |
| wasm | `pnpm wasm:check`: two clean builds and the in-tree artifact equal `CRL_INTERPRETER_SHA256` |
| tlc | every model in `formal/tla` gives its listed result with `tla2tools.jar` v1.7.4, fetched once into `~/.cache/chronolog-ledger` (or `$CHRONOLOG_LEDGER_CACHE`) and checked against its pinned SHA-256 before each use. `AnchorConsumption-mutant` and `-rawcut` must violate their invariants: they show the two upstream findings Chronolog has since fixed. The configurations of `SequencedAuthority` and `SeatChange` that must violate something each leave one rule of spec 09 out. A new model needs an entry in `TLC_MODELS` |

`--workers=N` (1 to 4, default 3) is the budget the steps share, vitest's and TLC's workers in it; the machine is shared, and every step runs under `nice -n 10`. `--part=code` and `--part=models-1/N` to `models-N/N` run it in parts, side by side on another machine; only all of them together are the check.
