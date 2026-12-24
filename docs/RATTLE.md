# Rattle

[Rattle](https://github.com/anthropics/rattle) is Anthropic's Rust-like, dependently typed language. A program carries contracts and proofs in AnTT, Rattle's own proof assistant, and a verified backend compiles it to x86-64 Linux. It also compiles a dialect of ordinary Rust from `.rs` files. This note says where it fits the ledger. What is said about Rattle is based on the public repository at `3237c14` (2026-12-17).

**Status: an option beside Lean, not in use here.** The owner wants both to stay possible: Rattle, and Rust with Lean. What the contracts have today is proved with the second: Charon and Aeneas turn the Rust of a base into Lean, and the laws are proved there ([Spec 04 §7](specs/04-PROGRAMS.md)).

## What rules it out as a runtime

- **It has no WebAssembly target.** The ledger's rules and every contract run as WebAssembly in Chronolog. So a Rattle binary can check something of the ledger, and never runs it.
- **It is a research preview.** Its README says it is not audited, has known holes, is not maintained and should not be used to verify untrusted code. `pnpm check:all` therefore doesn't require it.

## Where it would help

1. **The bases of the contracts,** `rights`, `pool`, `passage` and `dispute` in `crates/contracts`. Each is plain Rust without allocation or unsafe code, and its laws are a page. Proving the same laws in Rattle over the same source gives a second opinion that shares neither the translation nor the prover with the first. It is also the comparison by which the owner can choose.
2. **What stands around a base,** which reads the question and writes the answer. Today that is only tested.
3. **The kernel's Rust** (`crates/ledger`): that no input makes it panic, and the bound on memory that `conformance/work.test.ts` only measures.

*Before 2026-12-24 this note was about the evaluator of CRL, the ledger's own language for contracts. That is gone, and nothing of what was planned for it is needed.*

Building Rattle takes 4 to 6 hours on 12 cores with 32 GB of memory according to its own instructions, and it has no binary releases, so it belongs on a dedicated machine.
