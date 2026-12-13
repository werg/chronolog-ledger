# Working with Chronolog Ledger (`chronolog-ledger`)

`chronolog-ledger` is the distributed ledger, economic consensus, mesh/L2 settlement, post-quantum ZK, and total-contract platform built on top of [`chronolog`](../chronolog).

## Non-Negotiable Architectural Invariants

1. **Frozen Shared Contracts First:** All CAS format strings, CBOR domain separation prefixes, `$*` control topics, finality tiers, error codes, and upstream `chronolog` hooks are defined in [`docs/specs/00-ARCHITECTURE.md`](docs/specs/00-ARCHITECTURE.md). Never invent ad-hoc record tags or drift across packages without updating Spec 00 first.
2. **Strictly Post-Quantum End-to-End:** Zero classical public-key cryptography anywhere in consensus, bridges, mempool encryption, or ZK proofs (no secp256k1, Ed25519, X25519, RSA, BN254, BLS12-381). Signatures are ML-DSA-65; KEM is ML-KEM-768; ZK proofs are transparent hash-based STARKs (Plonky3 + WHIR / FRI) with ≥128-bit PQ soundness.
3. **Tier-1 Determinism Across All Runtimes:** Verification, VM execution (`chronolog-wasm/v2`), Asset Kernel transitions, Merkle state-proof checks, and `chronolog:zk` STARK verification MUST produce byte-identical outputs on Node, browsers, and Cloudflare Workers (`workerd`) with zero host-native addons on the core verification path (WASM32 only, deterministic fuel/memory/call-depth limits, zero `f32`/`f64` floats in `ledger-strict` contracts).
4. **Universal Linear Asset Safety:** Assets are first-class linear resources (`Vault`, `Bucket`, `Cap`) managed by the Asset Kernel. Any invocation returning with an unconsumed `Bucket` MUST deterministically abort and roll back (`ledger:unconsumed_bucket`).
5. **Proof-Carrying Constitutional Contracts:** Core Mainnet contracts (native asset, staking/slashing, bridges, governance) are total, proof-carrying, and gated on-log by `nanoda-lean4.wasm` inside `$seals.specs` (`governance: 'sealed'`, `onRefuted: 'freeze'`).
6. **Mesh-Capable Protocol, Mainnet Instance:** Never hardcode Mainnet's `logId` into protocol logic. Every light-client, state-proof, bridge, and L2 anchor primitive works between any pair of Chronolog logs.
7. **Upstream Hygiene:** Only the 4 minimal substrate hooks (`UP-1` through `UP-4` in `00-ARCHITECTURE.md`) belong in `../chronolog`. All economic, ledger, ZK prover, and Mainnet logic stays in `chronolog-ledger`.
