# Chronolog Ledger (`chronolog-ledger`)

A mesh-capable, strictly post-quantum distributed ledger and mixed-consensus distributed computing platform built on [`chronolog`](../chronolog).

`chronolog-ledger` spans three orthogonal sliding scales in one integrated runtime:

* **Trust:** Personal full-trust local-first logs ↔ Federated/attested org logs ↔ Zero-trust permissionless Mainnet.
* **Time & Consensus:** Eventual consistency (CRDT) ↔ Trusted Time Authority / soft sequencer ↔ Crash-fault Raft ↔ Stake-weighted Byzantine BFT + censorship resistance + L2 forced inclusion + PQ STARK finality.
* **Code Rigor:** TypeScript reactive UI (`createLiveView`) ↔ QuickJS-NG / SQLite-CAS collaborative app logic ↔ No-float `chronolog-wasm/v2` high-stakes contracts with kernel-enforced linear assets (`Vault`/`Bucket`/`Cap`), verified in Lean 4 (native total `CTIR` eDSL and `no_std` Rust via `Charon`/`Aeneas`) and checked on-log by `nanoda-lean4.wasm`.

## Specification Suite

Start with the frozen master architecture and shared contract registry, then explore any module specification:

| # | Specification | Focus |
| :--- | :--- | :--- |
| 00 | [00-ARCHITECTURE.md](docs/specs/00-ARCHITECTURE.md) | Topology, sliding scales, finality ladder, PQ baseline, shared CAS formats/tags, upstream `chronolog` hooks |
| 01 | [01-TOTAL-CONTRACTS.md](docs/specs/01-TOTAL-CONTRACTS.md) | Lean 4 total `CTIR` eDSL, verified WASM lowering, `no_std` Rust + `Charon`/`Aeneas` → Lean 4, `chronolog-abi/v1` |
| 02 | [02-LEDGER-VM.md](docs/specs/02-LEDGER-VM.md) | `chronolog-wasm/v2` strict no-float profile, linear Asset Kernel, access lists, EIP-1559 gas/fees & storage rent |
| 03 | [03-CONSENSUS-AND-CENSORSHIP.md](docs/specs/03-CONSENSUS-AND-CENSORSHIP.md) | TSA soft-sequencer, stake-weighted Malachite PoS + slashing, inclusion lists, threshold-encrypted mempool |
| 04 | [04-MESH-L2-BRIDGES.md](docs/specs/04-MESH-L2-BRIDGES.md) | Mesh `$peers` light clients, `chronolog-state-proof/v1`, cross-log bridges, DA certs, L2 optimistic dispute game & escape hatch |
| 05 | [05-PQ-ZK-LAYER.md](docs/specs/05-PQ-ZK-LAYER.md) | Pure PQ Plonky3 + WHIR STARKs, `chronolog:zk` WASM verifier, `clean`/`zkLean` circuits (ML-DSA-65 agg, L2 validity, shielded side logs) |
| 06 | [06-MAINNET-AND-DX.md](docs/specs/06-MAINNET-AND-DX.md) | Constitutional Mainnet genesis, `$gov`, full-stack DX, mesh devnet, parallel execution DAG & 4-layer verification |

## Current Status

* **Phase 0 (Specification):** Complete architecture and module specifications under [`docs/specs/`](docs/specs/).
* **Phase 1+ (Implementation):** Ready for parallel execution across the tracks defined in [06-MAINNET-AND-DX.md](docs/specs/06-MAINNET-AND-DX.md).
