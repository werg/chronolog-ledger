# Rattle and the CRL interpreter

[Rattle](https://github.com/anthropics/rattle) is Anthropic's Rust-like, dependently typed language. A program carries contracts and proofs in AnTT, Rattle's own proof assistant, and a verified backend compiles it to x86-64 Linux. It also compiles a dialect of ordinary Rust from `.rs` files. This note says where it fits the ledger. It is based on the public repository at `3237c14` (2026-12-17).

**Status: prepared, not tried.** No Rattle toolchain has been built for this repository, `crl-core` has not been compiled with it, and nothing here is proved with it.

## What rules it out as a runtime

- **It has no WASM target.** The CRL interpreter runs inside Chronolog on Node, browsers and `workerd`, so it stays Rust compiled to the pinned `crl_interpreter.wasm`.
- **Host-native code may not sit on the verification path** (Tier 1, AGENTS.md principle 7). A Rattle binary can check the ledger, never run it.
- **It is a research preview.** Its README says it is not audited, has known holes, is not maintained and should not be used to verify untrusted code. `pnpm check:all` therefore never requires it.

## Where it helps

The interpreter is checked today by agreement: Lean, `crl-ref` and the WASM give the same outcome and fuel on the vectors. Nothing proves anything about the Rust source itself, such as that no request makes it panic. Rattle can prove that about the source we ship.

The crate is split so that this is possible:

| Crate | Content |
| :-- | :-- |
| `crates/crl-interpreter/core` (`crl-core`) | The evaluator: CBOR, AST, type checker, evaluation, `U256`, SHA-256. `#![forbid(unsafe_code)]`, no target or allocator. |
| `crates/crl-interpreter` | The WASM shell: arena allocator, exports, panic handler. All the `unsafe` code is here. |

`conformance/native-parity.test.ts` builds `crl-core` for the host machine and compares it with the pinned WASM, byte for byte, on valid, malformed and bit-flipped requests. `CRL_NATIVE_BIN=<path>` runs another build in its place: any program that reads one hex request per line and writes one hex response per line.

## Steps, each useful alone

1. **Compile `crl-core` with Rattle and run it under `CRL_NATIVE_BIN`.** This gives an independent compiler for the same source. Likely friction: `extern crate alloc`, `macro_rules!` and slices behind `Rc`.
2. **Prove memory safety and the absence of panics** for `respond` on every input, including termination within the fuel limit.
3. **Prove the arena bound:** the most memory an accepted request can use. Today `conformance/crl-arena.test.ts` only measures it.
4. **Prove functional correctness** against CRL's semantics stated in AnTT. The Lean theorems do not carry over by themselves: the semantics would exist in both systems, and the golden vectors would compare them.

Building Rattle takes 4 to 6 hours on 12 cores with 32 GB of memory according to its own instructions, and it has no binary releases, so it belongs on a dedicated machine.
