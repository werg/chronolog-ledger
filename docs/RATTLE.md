# Rattle

[Rattle](https://github.com/anthropics/rattle) is Anthropic's Rust-like, dependently typed language. A program carries contracts and proofs in AnTT, Rattle's own proof assistant. In Chronolog's fork (`chronolog-rattle`), Rattle also has a verified WebAssembly backend (`wasm/model/src/`, `Wasm.Promise.FileKeeps Passes FILE`) that targets the `answers` ABI (`host.m`, `host.0`..`host.5`, `f<N>` entry).

**Status: supported beside Rust + Lean.** Both proof paths run on the ledger:

1. **Rattle `answers`-ABI contract host adapter** (`crates/ledger/oracle/src/things.rs` and `packages/ledger-program/src/rattle-answers.ts`): executes Rattle-compiled `.wasm` modules directly alongside existing `alloc`/`call` contracts without altering their byte-level proof (`Wasm.Promise.FileKeeps`), under the same deterministic fuel budget (`units * UNIT`) and 64 MiB linear-memory cap (`1024` pages).
2. **On-log admission by `L + 1` checker claims** ([Spec 17 §5–§6](specs/17-LAWS.md)): `crates/ledger/src/admission.rs`, `formal/lean/ChronologLedger/Kernel.lean`, `@chronolog-ledger/core`, and `@chronolog-ledger/kit` (`laws.ts`) enforce the `admitted/<hash(laws, module)>` topic rule. A law-governed thing pins `program || laws` (64-byte header). Before any entry may ask it, `L + 1` enrolled members run the resource's pinned proof checker (such as `antt-image` via `chronolog-rattle/wasm/answers/check-claim.mjs`) off-path, post phase-1 anti-copying commitments (`Commit`), and reveal signed `ADMIT_CLAIM` derivation claims (`Admit`) to permanently admit `(laws, module)`. If a claim is later shown false, `L + 1` enrolled members sign `ADMIT_REFUTE` (`Convict`) to permanently stop the module (`program:convicted`) while leaving rows and exits open.
3. **Portable authoring & checking toolchain** (`chronolog-rattle/wasm/tools/wasi-toolchain.sh`, `chronolog-rattle/wasm/portable/cli-host.mjs`, single-threaded fallback in `rattle/compiler/cli/rattle/src/main.rt`): checking proofs (`antt-image.wasm` / `antt-core`) runs anywhere in WASI/WASM; unproved `.rt -> .wasm` compilation runs on any CPU architecture via `antt` (`BACKEND=wasm stage0.sh`); and `wasi-toolchain.sh --bootstrap-wasm` compiles Rattle's own compiler to portable `.wasm` runnable on `cli-host.mjs` without needing an x86-64 Linux host.

## Note on upstream Rattle

Upstream Rattle's README states that it is an unaudited research preview with known holes and should not be treated as a sole trust anchor for untrusted code. `pnpm check:all` therefore does not require a native `rattle/build/rattle` binary; the Rust/Lean contracts (`crates/contracts`, [Spec 04 §7](specs/04-PROGRAMS.md)) remain the default, while Rattle contracts run through the same kernel, fuel, row-conservation, and `L + 1` admission/conviction rules.

*Before 2026-12-24 this note was about the evaluator of CRL, the ledger's own language for contracts. That is gone, and nothing of what was planned for it is needed.*
