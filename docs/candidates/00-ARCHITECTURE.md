# 00 — Chronolog Ledger Master Architecture & Shared Contracts

**Status:** Draft Specification v0.1 (Frozen Cross-Spec Interface Contract)  
**Repository:** `chronolog-ledger` (downstream of [`chronolog`](file:///home/werg/chronolog/AGENTS.md))  
**Scope:** System topology, three orthogonal sliding scales, unified finality ladder, strictly post-quantum cryptographic baseline, shared CAS record & domain-tag registry, and the Upstream Extension Contract for `chronolog`.

---

## 1. Mission & Core Thesis

`chronolog-ledger` builds an integrated distributed computing and distributed ledger platform on top of Chronolog's deterministic undo-do-redo runtime. Rather than forcing every application into one global, slow, fully public blockchain—or fragmenting into incompatible chains and off-chain silos—`chronolog-ledger` unifies the entire spectrum inside one authenticated Merkle-DAG log model:

1. **Mesh-capable from day one, anchored by a flagship Mainnet:** Any Chronolog log may act as a sovereign settlement hub, L2 rollup, or peer to any other log through uniform cross-log light-client verification, canonical Merkle state proofs, and PQ ZK validity/privacy proofs. **Chronolog Mainnet** is simply the canonical public zero-trust L1 instance of this protocol.
2. **Sovereignty defines the log boundary; consistency and privacy define intra-log partitions:**
   * Inside **one sovereignty/governance boundary** (an organization, DAO, application, or L2 rollup), one log mixes eventually consistent collaborative topics (`notes`, `chat`, `drafts`) with one or more disjoint strongly settled partitions (`{ kind: 'topics', topics: ['ledger', 'escrow'] }` or private `{ kind: 'group', group }`) using Chronolog's kernel-enforced partition isolation.
   * Across **distinct sovereignty/trust boundaries** (Personal Private Side Log ↔ Org/App L2 Sublog ↔ Zero-Trust Public Mainnet), independent logs coordinate via light-client state proofs, optimistic challengeable checkpoints (`chronolog-drv/v2` + `$builders`), forced-inclusion escape hatches, and strictly post-quantum STARK proofs.
3. **Strictly post-quantum end-to-end:** Zero elliptic curves (no secp256k1, Ed25519, BN254, or BLS12-381) anywhere in signatures, key exchange, mempool encryption, or ZK proofs. Every cryptographic primitive is pure PQ: **ML-DSA-65** (FIPS 204), **ML-KEM-768** (FIPS 203), **SHA-256 / BLAKE3 / Poseidon2**, and transparent hash-based **STARKs (FRI / WHIR)**.
4. **Total, verified, linear-asset contracts integrated with everyday app & frontend code:**
   * **Universal linear asset safety** enforced by a small, language-agnostic **Chronolog Asset Kernel** (`Vault`, `Bucket`, `Cap` handles).
   * **Constitutional core contracts** written in a syntactically total, statically bounded **Lean 4 Total eDSL (`CTIR`)**, compiled via a small auditable/verified emitter to no-float `chronolog-wasm/v2`, with machine-checked proofs verified **on-log** by Chronolog's `nanoda-lean4.wasm` kernel in `$seals.specs`.
   * **General high-stakes contracts** written in `no_std` safe Rust, compiled off-the-shelf to both `chronolog-wasm/v2` and `riscv32im` (PQ STARK zkVM), verified in Lean 4 via **`Charon` + `Aeneas`**, and checked on-log by `nanoda-lean4.wasm`.
   * **Collaborative/eventual app logic & UI** written in QuickJS-NG + SQLite-CAS + Datalog + TypeScript (`createLiveView`), sharing one canonical schema (`chronolog-abi/v1`).

---

## 2. Three Orthogonal Sliding Scales

Every log—and every partition inside a log—positions itself independently along three orthogonal axes, and can monotonically tighten over time (e.g., activating consensus post-genesis via `$admission.activateConsensus`, freezing `$seals.specs`, or anchoring to a parent hub):

| Axis | Full-Trust / Personal | Federated / Verified Participant | Zero-Trust / Permissionless |
| :--- | :--- | :--- | :--- |
| **1. Trust & Authority** | Single-owner `$admission`; local-first; owner-signed checkpoints (`checkpoints.trust = 'owner'`). | Permissioned org/consortium committee; attested `$admission`; encrypted key groups (`chronolog/groups`); blind hosts. | Constitutional genesis; **no unilateral admin**; sealed `$reducers`/`$seals.specs`; stake-weighted open validator set (`$staking`); replay/ZK/fraud-proof verification (`checkpoints.trust = 'none'` or STARK-verified). |
| **2. Time & Consensus** | Eventual CRDT (`chronological` / `order-key`), offline-first authoring, deterministic suffix rewind. | **Trusted Time Authority (TSA)** / soft-sequencer (`append-only` batches with equivocation proofs) or crash-fault `raft-rs`. | Stake-weighted Byzantine **Malachite BFT** + automatic slashing + inclusion lists (FOCIL) + threshold-encrypted mempool + L1 forced-inclusion escape hatches for L2s. |
| **3. Code Rigor** | Frontend TypeScript UI (`createLiveView`, local `createViewStore`, provisional reads). | QuickJS-NG ES modules + SQLite-CAS + Datalog (`TopicKernel`, schema-validated commands). | No-float `chronolog-wasm/v2` contracts: `no_std` Rust + `Charon`/`Aeneas`→Lean 4 (`nanoda-lean4.wasm`), or constitutional **Lean 4 `CTIR`** total contracts, plus `clean`/`zkLean`-verified PQ STARK circuits. |

### 2.1 Intra-Log Eventual ↔ Consensus Seam

Chronolog enforces strict read/write isolation (`settlement:cross_partition_write`) between settled partitions and open/eventual topics so late-arriving eventual operations cannot invalidate prefix-stable settled state. Therefore:

* **Open → Settled:** Collaborative/eventual topics *never* mutate settled money directly. They emit structured intents or guide a client/agent to sign a dedicated command targeting the settled partition (which enforces authorization, balances, and linear asset conservation).
* **Settled → Open:** Open topics may read settled partition state deterministically (or react to `createSessionEffects` sealed events from the settled partition) to reflect authoritative balances, escrow receipts, and governance outcomes.

---

## 3. Unified Finality & Stability Ladder

Every read surface (`session.readView()`, `session.settledReadView()`, TypeScript UI hooks, and cross-log state proofs) reports an explicit, monotonically ordered `FinalityTier`:

| Level | `FinalityTier` | Backing Evidence | Reversible? | Eligible For |
| :---: | :--- | :--- | :--- | :--- |
| `0` | `'provisional'` | Unreplayed snapshot overlay (`basis.state = 'provisional'`). | Yes (invalidated on replay mismatch). | Non-paranoid UI preview only. Never money, auth, or exports. |
| `1` | `'local-eventual'` | Locally replayed CRDT (`chronological` / `order-key`) cut; no settlement certificate. | Yes (late-arriving earlier op rewinds suffix). | Collaborative docs, drafts, local personal state. |
| `2` | `'tsa-soft'` | Signed `chronolog-tsa-consensus/v1` batch certificate from a Trusted Time Authority / L2 sequencer. | Only via provable sequencer equivocation (slashed/halted) or parent hub dispute. | Low-latency app UX, soft L2 confirmations. |
| `3` | `'bft-prefix'` | Stake-weighted ≥2/3 BFT quorum certificate (`Malachite`) + `executionEnvironment: 'on-log'` + prefix-stable interpreter + complete local input availability. | No under <1/3 Byzantine stake (equivocation triggers slashing). | Intra-log asset settlement, sealed effects, BFT hub finality. |
| `4` | `'hub-optimistic'` | L2 checkpoint + DA certificate anchored on a parent hub log, challenge window `Δ` elapsed with zero upheld `$builders` one-step fraud proofs. | No once challenge window closes on a `'bft-prefix'` hub. | Optimistic L2 → hub withdrawals and cross-log messages. |
| `5` | `'zk-final'` | Valid PQ STARK proof (`chronolog:zk`) verified on a `'bft-prefix'` hub log committing exact transition / shielded invariant + DA commitment. | No (cryptographic soundness under hash-based PQ assumptions). | Instant L2 → hub finality, private side-log → public L1 mint/burn, compact light-client bridges. |

---

## 4. Strictly Post-Quantum Cryptographic Baseline

All packages in `chronolog-ledger` inherit Chronolog's pure PQ posture and **forbid** classical public-key algorithms (`secp256k1`, `Ed25519`, `X25519`, `RSA`, `BN254`, `BLS12-381`, `P-256` in ledger consensus/proof paths):

| Primitive | Standard / Choice | Parameters & Target Security |
| :--- | :--- | :--- |
| **Signatures** | **ML-DSA-65** (FIPS 204) via `@chronolog/protocol` (`verifyMLDSA65Sync`) | 1,952 B pubkey, 3,309 B sig, context `chronolog/ML-DSA-65/v1` (NIST Level 3). |
| **Key Encapsulation** | **ML-KEM-768** (FIPS 203) via `@chronolog/crypto` | 1,184 B pubkey, RFC 9180 HPKE + Key-Tagged TreeKEM. |
| **Symmetric AEAD** | `hkdf-aes-256-gcm` | 256-bit key, 24-byte salt, padded anonymous envelopes. |
| **State / CAS Hashing** | **SHA-256** (canonical CBOR & Merkle CAS) | Exact parity with `chronolog-state/v2` and `chronolog-cas-map/v1`. |
| **ZK Proof System** | **Transparent Hash-Based STARKs (Plonky3 + WHIR / FRI)** | Small prime fields (`KoalaBear` / `BabyBear` / `Goldilocks`), hash commitments (`Poseidon2` / `BLAKE3` / `SHA-256`), **≥128-bit post-quantum soundness** (conjectured & provable parameter profiles documented in Spec 05), **zero trusted setup**, **zero elliptic-curve wrapper**. |

---

## 5. Frozen Cross-Spec Registry (CAS Formats, Domain Tags & Error Codes)

Specs `01` through `06` MUST use these exact identifiers without redefinition.

### 5.1 Canonical CAS Record Formats

All new CAS objects are encoded as **canonical CBOR** (`@chronolog/canonical`) with a leading format tag string, hashed with SHA-256 (`cas:sha256-<64-hex>`):

| Format Tag | Defined In | Purpose |
| :--- | :--- | :--- |
| `chronolog-abi/v1` | Spec 01 | Canonical contract interface schema (commands, queries, asset inputs/outputs, access declarations) shared across Lean, Rust, QuickJS, and TypeScript. |
| `chronolog-ctir/v1` | Spec 01 | Canonical serialized AST of a Lean 4 total contract (`CTIR`) bound into `chronolog-drv/v2` and `chronolog-proof-cert/v1`. |
| `chronolog-wasm-manifest/v2` | Spec 02 | Strict ledger WASM module descriptor (`abi: 'chronolog-wasm/v2'`, profile `'ledger-strict'`, float-free checksum, declared host intrinsics, static bounds). |
| `chronolog-asset-def/v1` | Spec 02 | Immutable definition of a linear asset class (asset ID, decimals, supply policy, mint/burn/recall authority predicates). |
| `chronolog-fee-policy/v1` | Spec 02 | EIP-1559 dynamic gas/base-fee schedule, storage-deposit rates, and fee-burn/validator-reward split. |
| `chronolog-tsa-consensus/v1` | Spec 03 | Trusted Time Authority / soft-sequencer `ConsensusContract` config, batch proof, and equivocation evidence schema. |
| `chronolog-pos-consensus/v1` | Spec 03 | Stake-weighted Malachite BFT `ConsensusContract` config, epoch validator snapshot, quorum cert, and slashing evidence schema. |
| `chronolog-encrypted-tx/v1` | Spec 03 | Epoch threshold-encrypted mempool envelope for MEV/frontrunning resistance prior to deterministic reveal. |
| `chronolog-state-proof/v1` | Spec 04 | Canonical Merkle inclusion / non-inclusion proof over `chronolog-state/v2` + `chronolog-cas-map/v1` + `partitionRoot`. |
| `chronolog-da-cert/v1` | Spec 04 | Data Availability commitment (hub-inline CAS blob ref or erasure-coded DA committee quorum certificate). |
| `chronolog-l2-anchor/v1` | Spec 04 | L2 sublog checkpoint anchor posted to a parent hub (prev/next state root, DA cert, forced-inclusion watermark, optimistic or ZK proof ref). |
| `chronolog-bridge-packet/v1` | Spec 04 | Cross-log mesh packet / asset lock-mint-burn commitment with sequence nonce, source/dest `logId`, timeout, and receipt proof. |
| `chronolog-stark-vk/v1` | Spec 05 | Pinned PQ STARK verifying key & cryptographic parameter set (field, hash, blowup, queries, WHIR/FRI config, program digest). |
| `chronolog-stark-proof/v1` | Spec 05 | Canonical hash-based STARK proof bytes + public inputs commitment, consumed by `chronolog:zk`. |
| `chronolog-shielded-note/v1` | Spec 05 | Private side-log / shielded pool commitment + nullifier + PQ STARK conservation proof for private ↔ public bridging. |

### 5.2 Domain Separation Prefixes

Every signature or domain-separated hash uses `hashDomain(domain, payload)` with exact ASCII prefixes:

* `chronolog-ledger/asset/v1` — deterministic AssetId derivation from `(originLogId, creator, salt)`.
* `chronolog-ledger/tsa-batch/v1` — TSA sequencer batch commitment.
* `chronolog-ledger/pos-vote/v1` — stake-weighted BFT vote & epoch transition commitment.
* `chronolog-ledger/slashing/v1` — equivocation / downtime evidence digest.
* `chronolog-ledger/da-att/v1` — DA committee availability attestation.
* `chronolog-ledger/bridge-pkt/v1` — cross-log packet identity.
* `chronolog-ledger/stark-pub/v1` — public-input transcript binding for PQ STARK circuits.
* `chronolog-ledger/nullifier/v1` — private side-log / shielded note nullifier derivation.

### 5.3 Reserved Ledger Control Topics (`$*` Public Partition)

On ledger-enabled logs, the following `$*` control topics extend Chronolog's built-in control plane (`$reducers`, `$admission`, `$seals`, `$keys`, `$publications`, `$mounts`, `$builders`) and follow the strict public-partition invariant:

| Topic | Owner Spec | Responsibility |
| :--- | :--- | :--- |
| `$assets` | Spec 02 | Canonical Asset Kernel registry (`chronolog-asset-def/v1` definitions, total supplies, immutable vault roots). |
| `$fees` | Spec 02 | Active `chronolog-fee-policy/v1`, rolling block gas utilization, current EIP-1559 base fee, and storage-deposit escrow. |
| `$staking` | Spec 03 | Validator registry, bonded stakes, delegations, unbonding queues, epoch validator-set snapshots, and slashing ledger. |
| `$peers` | Spec 04 | Mesh light-client registry tracking foreign logs' verified `ConsensusContract` epochs and finalized `stateRoot` / `partitionRoot` headers. |
| `$l2` | Spec 04 | Registered child L2 sublogs, pending/finalized anchors, DA certs, forced-inclusion queues, and optimistic/ZK settlement state. |
| `$gov` | Spec 06 | Constitutional stake-weighted timelocked upgrade & parameter governance proposals (bound by `$seals.specs`). |

### 5.4 Canonical Error Code Namespace

All deterministic ledger rejections use namespaced lowercase snake-case codes:

* `ledger:unconsumed_bucket` — WASM/contract returned with ≥1 linear `Bucket` still live (triggers atomic rollback).
* `ledger:invalid_bucket_handle` / `ledger:capability_denied` — forged, already-consumed, or unauthorized linear handle.
* `ledger:insufficient_balance` / `ledger:supply_overflow` — checked `U256` / asset conservation failure.
* `ledger:insufficient_fee` / `ledger:invalid_nonce` / `ledger:gas_limit_exceeded` — pre-execution or execution economic metering failure.
* `ledger:access_list_violation` — contract attempted to read/write a state key outside its declared access list.
* `ledger:reentrancy_blocked` — forbidden reentrant sub-call into an active contract frame.
* `wasm2:float_forbidden` — module rejected at load time for containing `f32`/`f64` instructions or types under `'ledger-strict'`.
* `consensus:tsa_equivocation` / `consensus:slash_evidence_invalid` / `consensus:forced_inclusion_missed` — consensus/L2 safety faults.
* `mesh:invalid_state_proof` / `mesh:unknown_peer_epoch` / `mesh:packet_replayed` / `mesh:packet_expired` — cross-log verification errors.
* `zk:invalid_proof` / `zk:unsupported_vk` / `zk:public_input_mismatch` / `zk:nullifier_spent` — PQ STARK verification errors.

---

## 6. Upstream Extension Contract (`chronolog` Substrate Hooks)

`chronolog-ledger` is designed as a downstream consumer of `@chronolog/*` packages (`@chronolog/canonical`, `@chronolog/crypto`, `@chronolog/protocol`, `@chronolog/records`, `@chronolog/authority`, `@chronolog/materializer`, `@chronolog/peer-session`, `@chronolog/verify`). Only **four minimal, general-purpose hooks** are required upstream in `/home/werg/chronolog`:

| Hook ID | Target Package in `chronolog` | Exact Capability Needed |
| :--- | :--- | :--- |
| **UP-1** | `@chronolog/records` + `@chronolog/materializer` | Add `'chronolog-wasm/v2'` ABI variant to `ChronologWasmAbi` and `WasmSandbox`: load-time float-instruction rejection flag (`forbidFloats: true`), deterministic host-intrinsic plugin registry (for `chronolog:math256`, `chronolog:merkle`, `chronolog:zk`, `chronolog:asset`), and explicit key read/write access-list enforcement. |
| **UP-2** | `@chronolog/records` | Add canonical Merkle inclusion & non-inclusion proof generator/verifier (`chronolog-state-proof/v1`) over `chronolog-cas-map/v1` and `chronolog-state/v2` (`partitionRoot` + `stateRoot`). |
| **UP-3** | `@chronolog/authority` + `@chronolog/materializer` | Allow `ConsensusContract` verifier & pre-admission hook to inspect deterministic stake-weighted validator configs from `$staking` and support a fast pre-execution mempool gate (`precheckOp`) for fee/nonce validation without mutating state. |
| **UP-4** | `@chronolog/peer-session` | Extend `ReadView` / `SettledReadView` stability metadata to surface the 6-level `FinalityTier` enum (`provisional` through `zk-final`) uniformly to reactive views and UI bindings. |

All four hooks are small, pure Tier-1 (zero host-native code, identical across Node, browser, and `workerd`), and add zero overhead to ordinary eventual-consistency Chronolog sessions.

---

## 7. Specification Suite & Parallel Implementation Map

The remaining six specifications build directly on the frozen contracts above and can be implemented in parallel tracks:

* **[01-TOTAL-CONTRACTS.md](01-TOTAL-CONTRACTS.md)** — Lean 4 Total eDSL (`CTIR`), verified `CTIR → chronolog-wasm/v2` lowering, `nanoda-lean4.wasm` on-log proof certificates, `no_std` Rust + `Charon`/`Aeneas` → Lean 4 pipeline, and unified `chronolog-abi/v1` full-stack codegen.
* **[02-LEDGER-VM.md](02-LEDGER-VM.md)** — `chronolog-wasm/v2` strict profile, Chronolog Asset Kernel (`Vault`/`Bucket`/`Cap`), state access lists, reentrancy guards, EIP-1559 gas/fee market, and storage deposits.
* **[03-CONSENSUS-AND-CENSORSHIP.md](03-CONSENSUS-AND-CENSORSHIP.md)** — TSA soft-sequencer verifier, stake-weighted Malachite PoS BFT + slashing, FOCIL inclusion lists, threshold-encrypted mempool, and PQ light-client sync.
* **[04-MESH-L2-BRIDGES.md](04-MESH-L2-BRIDGES.md)** — Mesh `$peers` light-client registry, `chronolog-state-proof/v1` codec, IBC-style packet/asset bridges, DA certificates, L2 forced-inclusion escape hatch, and `$builders` Optimistic Rollup Dispute Game.
* **[05-PQ-ZK-LAYER.md](05-PQ-ZK-LAYER.md)** — Strictly post-quantum Plonky3 + WHIR STARK baseline, deterministic `chronolog:zk` WASM verifier, `clean`/`zkLean` verified circuits (ML-DSA-65 quorum aggregation, L2 validity proofs, private side-log shielded proofs).
* **[06-MAINNET-AND-DX.md](06-MAINNET-AND-DX.md)** — Constitutional Mainnet genesis, timelocked proof-carrying governance (`$gov`), unified Frontend → QuickJS → Lean/Rust DX, local mesh devnet, parallel package/worktree dependency DAG, and 4-layer verification gates.
