# 00 — Upstream Chronolog Refactors & Downstream Impact Analysis

**Status:** Active Foundational Specification (Working Draft)  
**Target Upstream Repo:** [`/home/werg/chronolog`](file:///home/werg/chronolog/AGENTS.md)  
**Primary Downstream Consumers Audited:** [`/home/werg/tendriller`](file:///home/werg/tendriller), `/home/werg/chronolog/examples/`, and `chronolog-ledger`

---

## 1. Purpose & Core Architectural Direction

Following the first-principles architectural review ([2026-12-13-gpt-astra-6.3-review.md](../reviews/2026-12-13-gpt-astra-6.3-review.md)), `chronolog-ledger` adopts:

* **Overall System Architecture (Path A):** Chronolog as a universal, local-first distributed computing runtime where independently meaningful computations declare explicit agreement, disclosure, availability, and verification requirements.
* **Economic Core (Path B):** A versioned capability-object / extended-UTXO resource model with selective coordination (independent ownership transitions without global ordering; ordered consensus reserved for contested shared resources) and a tiny, total, directly-interpreted formal contract language verified in Lean 4.
* **Deployment Option (Path C):** Shared-sequencer / public settlement hub capability built on top of the same narrow certified-export and domain-settlement primitives—without bundling economic PoS, fee markets, FOCIL, encrypted mempools, or general zkVMs into the initial core.

To make **both** `chronolog` and `chronolog-ledger` as clean, small, and mathematically sound as possible, this document specifies **eight deliberate breaking refactors** in `chronolog` itself, together with a concrete audit of their downstream ramifications (specifically against live production usage in `tendriller`).

### Firm Chronolog Invariants Preserved Unchanged

None of these refactors relax Chronolog's core invariants:
1. **Checkpoint-first cold reads on page logs:** Readers start from verified checkpoints and fold only the tail (`checkpoints.trust = 'none'` remains opt-in).
2. **Pure post-quantum baseline:** ML-DSA-65 (FIPS 204), ML-KEM-768 (FIPS 203), `hkdf-aes-256-gcm`, SHA-256; zero classical public-key algorithms.
3. **Tier-1 runtime determinism:** Core verification, fold execution, prolly proofs, and proof verifiers produce bit-identical outputs across Node.js, browsers, and Cloudflare Workers (`workerd`), with zero host-native addons on the verification path.
4. **Device faults never decide facts:** Missing content or host faults interrupt the fold (`FoldInterruptedError` / `HostFaultError`); they never become deterministic application rejections.

---

## 2. The Eight Upstream Breaking Refactors (`CR-1` – `CR-8`)

### CR-1 — Unify the Two Parallel Runtime Architectures onto the Domain / CALM Core

* **Problem today:** `chronolog` currently carries two overlapping execution and settlement stacks:
  * **Legacy v2 stack:** `ApplicationSession`, `TopicKernel`, `SettlementAdmission` ([settlement-admission.ts](file:///home/werg/chronolog/packages/materializer/src/settlement-admission.ts)), `$admission`/`$reducers`/`$seals` JS control reducers, `LiveExecutionPartition` (`chronolog-exec/v4`), `chronolog-cas-map/v1`, `json-tree`.
  * **Domain / CALM stack:** `LogSession` / `LogApplicationSession`, `DomainFoldEngine` ([domain-fold.ts](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts)), `DomainSettlementTracker` ([consensus-state.ts](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts)), `@chronolog/datalog` (3-evaluator parity including `authority-jet.wasm`), `@chronolog/prolly` ([proof.ts](file:///home/werg/chronolog/packages/prolly/src/proof.ts)), and `SovereignFuelMeter` ([fuel.ts](file:///home/werg/chronolog/packages/kernel/src/fuel.ts)).
* **Breaking change:**
  1. Promote the **Domain / CALM core** (`@chronolog/kernel` + `@chronolog/prolly` + `@chronolog/datalog` + `LogSession` / `LogApplicationSession`) to the **single canonical runtime** in `chronolog`.
  2. Port the remaining unique capabilities from `TopicKernel` / `ApplicationSession` onto `DomainFoldEngine` + `DomainSettlementTracker`:
     * `raft-rs` / `Malachite` consensus driver attachment (`attachConsensusDriver`),
     * `nanoda-lean4.wasm` spec seals (`chronolog-proof-cert/v1`),
     * `chronolog-wasm` pure WASM domain programs,
     * Multi-log `ApplicationSpace` leasing and `SHARING.md` certified observations.
  3. Remove legacy `ApplicationSession`, `TopicKernel`, `SettlementAdmission`, and duplicate `createApplicationSession` / `createPeerSession` exports once ported.
* **Why this is huge:** Eliminates double maintenance across every feature (`effect-release.ts` vs `bindLogEffects`, `tx.opId` vs `tx.factId`, two map structures, two settlement engines), shrinks `@chronolog/peer-session` browser/Worker bundle sizes substantially, and ensures `chronolog-ledger` builds on the ONE real upstream kernel.

---

### CR-2 — Make Domain = Execution & Commitment Boundary (Retire Shared `'public'` Partition & Magic `$*` Routing)

* **Problem today:** In [kernel-roots.ts](file:///home/werg/chronolog/packages/materializer/src/kernel-roots.ts#L68-L105), all public topics share a single `'public'` storage partition, so mutating collaborative `notes` changes the `partitionRoot('public')` covering a settled `escrow` topic; meanwhile `isControlTopic('$assets') === false` and jointly updating a topic scope + `$assets` rejects with `settlement:cross_partition_write`.
* **Breaking change:**
  1. Every domain `d` (e.g., `authority`, `collab`, `resources`, or an encrypted key-group domain) is an independent execution and commitment unit with its own canonical `domainStateRoot(d)` and `domainFrontier(d)`.
  2. Mutating domain `A` NEVER changes `domainStateRoot(B)` for any sibling domain `B`.
  3. Authority/control is strictly the dedicated **`authority` domain** linked by explicit `authorityHeight` (as `LogSession` already does), rather than magic `$`-prefixed topics overlaid on a shared public partition.
  4. A domain declares its explicit read-only dependencies (e.g., `authority` at `authorityHeight`, or certified exports from another domain/log); cross-domain mutations never occur silently in one atomic write.

---

### CR-3 — 32-Byte `principalId` Keys & Single Authenticated Tree (`@chronolog/prolly`)

* **Problem today:**
  1. [execution-state.ts](file:///home/werg/chronolog/packages/materializer/src/execution-state.ts#L304-L326) and [domain-fold.ts](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L443) store full 1,952-byte ML-DSA-65 public keys (`3,904` hex chars) inline in flat `authorHeads` / `authorLastOps` arrays—hitting **131,563 bytes at just 66 authors** and making compact state witnesses impossible.
  2. `chronolog` maintains two separate persistent Merkle maps: `chronolog-cas-map/v1` (16-way HAMT in `@chronolog/records`) and `@chronolog/prolly` (content-defined history-independent Merkle search tree with existing inclusion/absence proofs in [prolly/src/proof.ts](file:///home/werg/chronolog/packages/prolly/src/proof.ts#L309-L340)).
* **Breaking change:**
  1. Define canonical **`principalId = SHA-256("chronolog/principal/v1" || mldsa65PubKeyBytes)`** (32 bytes / 64 lowercase hex). Every per-principal register (`authorLastOps`, resource ownership, capability tables) is keyed by `principalId`; full 1,952-byte ML-DSA-65 public keys live once in the `authority` domain's key directory (**60× smaller** per principal).
  2. Commit `authorLastOps`, `topicLastOps`, and domain state tables inside **`@chronolog/prolly`** trees (using `hash-keyed` mode for opaque zero-disclosure proofs and `order-keyed` mode for ordered range proofs), bumping the page-log checkpoint format from `chronolog-checkpoint/v2` → **`chronolog-checkpoint/v3`**.
  3. Converge on **`@chronolog/prolly`** as the single canonical authenticated map across Chronolog and retire `chronolog-cas-map/v1` alongside `TopicKernel`.
* **Pre-launch clean cutover (zero legacy shims):** Because `chronolog` is pre-launch and our live audit of `/home/werg/tendriller` confirmed zero reducer/SQL calls to `ctx.authorLastOpId` or `chronolog_author_last_op`, `ctx.authorLastOpId(principalId)` and SQL `chronolog_author_last_op(principal_id)` take strictly a 32-byte (64-hex) `principalId` (with a standalone helper `principalIdOf(pubKey)` for callers holding a raw ML-DSA-65 public key). No length-sniffing compatibility shim is carried in the kernel.

---

### CR-4 — Separate the Three Frontiers & Make Domain Ordering Semantics Explicit

* **Problem today:**
  1. `settlementOrder` in [interpreter-strategy.ts](file:///home/werg/chronolog/packages/materializer/src/interpreter-strategy.ts#L382-L404) still re-sorts chronologically rather than honoring explicit settled batch order.
  2. [settlement-admission.ts](file:///home/werg/chronolog/packages/materializer/src/settlement-admission.ts#L46-L60) silently excludes late-arriving facts whose `authorTimestampMs` fell in an earlier closed interval even when they were admitted in a later receipt batch.
  3. Statements conflate input ordering with execution results.
* **Breaking change:**
  1. Make three distinct, independently advancing frontiers first-class in `@chronolog/kernel`:
     * **`InputFrontier`** — authenticated input set or ordered sequence settled by a domain's clock/consensus (zero execution claim).
     * **`ExecutionFrontier`** — deterministic `domainStateRoot` + `DomainFoldHeads` root produced by folding a pinned program over an exact `InputFrontier`.
     * **`CertifiedFrontier`** — portable evidence (replay witness, committee quorum, takeover-fenced statement, or transparent proof) attesting to an `InputFrontier` and/or `ExecutionFrontier`.
  2. Define three explicit per-domain temporal ordering contracts (`DomainOrderingMode`):
     * `'authored-crdt'` — chronological `(authorTimestampMs, principalId, factId)` total order with deterministic suffix rewind (collaborative offline editing).
     * `'settled-sequence'` — exact sequencer/committee batch order (`arrival`), zero chronological re-sort, zero authored-time exclusion of settled entries (ordered ledgers, shared objects, effect release).
     * `'causal-object'` — partial-order dependency graph over versioned object transitions (owned resource transitions, selective coordination; total order applied only to contested shared objects).

---

### CR-5 — Replace Ad-Hoc Stability Enums with Composable `ClaimEvidence` + `AcceptancePolicy`

* **Problem today:** Trust, fault model, computation verification, availability, freshness, and foreign dependencies are scattered across `DomainSettlementTracker.stabilityAt()` ([consensus-state.ts](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts#L308-L335)), [effect-release.ts](file:///home/werg/chronolog/packages/peer-session/src/effect-release.ts#L141-L177), `SnapshotTrust`, and `SHARING.md`. A 1D finality rank cannot accurately express incomparable guarantees (e.g., locally replayed vs. committee-settled vs. proof-verified).
* **Breaking change:**
  1. Introduce one canonical **`ClaimEvidence`** record in `@chronolog/kernel` (detailed in [01-COMPUTATION-AND-EVIDENCE.md](01-COMPUTATION-AND-EVIDENCE.md)) recording orthogonal dimensions: `subject`, `coverage`, `ordering` (mode + `faultModel` + epoch/height), `computation` (replayed / checkpoint-trusted / challenged / validity-proven), `availability` (local-complete / externally-retained / reconstructible), `disclosure`, `stability` (`provisional | membership | prefix`), `freshness`, and `dependencies`.
  2. Replace ad-hoc stability gates in `readView()`, `queryFinal()`, `bindLogEffects()`, `createLiveView()`, and `SHARING.md` observations with composable **`AcceptancePolicy`** predicates over `ClaimEvidence`.
  3. Expose named presets (`POLICY_DRAFT_LOCAL`, `POLICY_SETTLED_EFFECT`, `POLICY_BFT_PREFIX`, `POLICY_PARANOID_REPLAY`) for ergonomic application UX without losing protocol precision.

---

### CR-6 — Portable Fixed-Interpreter WASM Slot & Generalized `nanoda-lean4.wasm` Proof Binding

* **Problem today:**
  1. Dynamic `WebAssembly.Module` compilation from CAS is incompatible with standard Cloudflare Workers (`workerd`), which requires statically precompiled WASM modules ([workerd-plugin.ts](file:///home/werg/chronolog/packages/peer-session/src/workerd-plugin.ts#L42-L50)).
  2. `wasm-instrumentation.ts` assumes float scratch registers and does not offer a load-time float-free profile.
  3. [packages/verify/src/lean.ts](file:///home/werg/chronolog/packages/verify/src/lean.ts#L362-L400) currently links `nanoda-lean4.wasm` only to JS Stage-A LemmaScript hashes, and `$seals.specs` ([seals-schema.ts](file:///home/werg/chronolog/packages/protocol/src/seals-schema.ts#L240-L245)) couples sealed specs to legacy `$builders` governance (`requires_builders_and_seals_sealed`).
* **Breaking change:**
  1. Add a **`wasm-strict` (float-free)** instrumentation option (`forbidFloats: true`) and a **statically bundled interpreter registry** in `@chronolog/kernel` / `@chronolog/materializer` (following the exact pattern of `authority-jet.wasm` and `sqlite-cas.wasm`). A single precompiled WASM interpreter (e.g., `chronolog-ledger`'s tiny total transition interpreter) executes arbitrary newly deployed canonical contract *data* from CAS identically across Node, browsers, and `workerd` with zero dynamic WASM compilation.
  2. Generalize `chronolog-proof-cert/v1` so a proof certificate binds a canonical contract-AST CAS hash (not only JS Stage A) to a `nanoda-lean4.wasm` export, and cleanly separate **direct deterministic on-log proof checking** (every replica checks `nanoda-lean4.wasm` at binding activation) from **committee-attested challengeable derivations**.

---

### CR-7 — Binary CBOR Settlement Evidence + Weighted, Evidence-Emitting Consensus Cores (`protocols/`)

* **Problem today:**
  1. Hex-JSON encoding of ML-DSA-65 dual quorum certificates bloats a 256-validator certificate to **~2.30 MiB** (over the 2 MiB canonical limit).
  2. [protocols/src/bft.rs](file:///home/werg/chronolog/protocols/src/bft.rs) hardcodes equal unit voting weights (`1`), exposes no canonical participation record to the domain, and attaches only to legacy `SettlementAdmission`.
* **Breaking change:**
  1. Encode settlement statements, quorum certificates, and `LogService` wire envelopes carrying settlement proofs in **canonical binary CBOR** (cutting ML-DSA-65 signature payloads by **>2×** vs. hex JSON).
  2. Parameterize `BftHost` (`protocols/src/bft.rs`) and `DomainSettlementTracker` with explicit integer `u64` validator weights (defaulting to `1` for equal-weight committees), an explicit canonical participation record in statement metadata, and structured `EquivocationEvidence` emitted directly to `DomainSettlementTracker` (building on its existing `deposedEquivocations` support).
  3. Attach `raft-rs` and `Malachite` WASI reactors directly to `DomainSettlementTracker` (the unified domain settlement layer).

---

### CR-8 — Extract Pluggable `ProofBackend` Interface from `proofs/sequence/`

* **Problem today:** `chronolog` already has a qualified transparent STARK pipeline in [proofs/sequence/README.md](file:///home/werg/chronolog/proofs/sequence/README.md) with real measured verification timings across Node (302 ms), Chromium (126 ms), and `workerd` (90 ms warm / 239 ms cold) and ~224 KB receipts, but it is hardwired to the RISC Zero `sequence-records` profile.
* **Breaking change:** Extract a backend-agnostic **`ProofBackend` interface** in `@chronolog/verify` committing `{ backendId, securityProfile, soundnessModel, vkOrImageDigest, publicJournalHash, verify(receipt, publicInputs, fuelMeter) }`.
  * Keep the existing RISC Zero sequence prover as one registered backend (explicitly labeled with its documented soundness target, never silently promoted to 128-bit PQ!).
  * Allow `chronolog-ledger` (Phase 5) to plug in and benchmark transparent PQ backends (Plonky3 / WHIR / custom bounded resource-transition provers) against the exact same verifier qualification harness across Node, Chromium, and `workerd`.

---

## 3. Downstream Ramifications & Migration Audit

We audited live source files across **`/home/werg/tendriller`** (excluding build outputs, `.results/`, `artifacts/`, and `.tendriller-dev-host/`), **`/home/werg/chronolog/examples/`**, and internal `chronolog` packages to verify exact impact and required tweaks.

### 3.1 Key Finding: Tendriller Is Already on the Domain / CALM Architecture

Live grep audit of `/home/werg/tendriller` confirmed **zero** live source files import or call legacy `ApplicationSession`, `TopicKernel`, `SettlementAdmission`, `createApplicationSession`, or `createPeerSession`. Tendriller's entire live server, MCP participant, browser worker, and test suite already runs on `LogApplicationSession`, `LogSession`, and `@chronolog/peer-session/log-service`.

### 3.2 Refactor-by-Refactor Downstream Impact Matrix

| Refactor | Impact on `/home/werg/tendriller` | Impact on `/home/werg/chronolog` | Required Downstream Tweaks |
| :--- | :--- | :--- | :--- |
| **CR-1** (Unify onto Domain/CALM) | **Zero production breakage**; shrinks browser & Worker JS bundles. | Migrate `examples/` (`local-log.mjs`, `reservations.mjs`, `interpretation.mjs`, `playground/`) onto `LogApplicationSession`; port `Malachite`/`raft-rs` drivers & `nanoda` seals onto `DomainFoldEngine`/`DomainSettlementTracker`; retire legacy v2 session tests. | Update any archived dev-host scripts under `.tendriller-dev-host/` if still used; run `pnpm dev:sync-downstream ../tendriller`. |
| **CR-2** (Domain = Commitment Boundary) | **Zero breakage** (Tendriller already uses per-domain folds and the `authority` domain). | Retire flat `'public'` partition assumptions in `kernel-roots.ts` and multi-topic partition tests; make `domainStateRoot(d)` canonical. | None in Tendriller. |
| **CR-3** (32-byte `principalId` + `@chronolog/prolly` + `checkpoint/v3`) | **Automatic safe upgrade on reopen**; `view.topicLastOpId(topic)` unchanged; zero Tendriller reducer/SQL calls to `authorLastOp`. | Hard-cut `chronolog-checkpoint/v2` → `chronolog-checkpoint/v3`; move `DomainFoldState.authorLastOps` & `lastOps` into `@chronolog/prolly` keyed by strict 32-byte `principalId`; delete `chronolog-cas-map/v1`. | **Checkpoints:** Under Chronolog's existing checkpoint rule (`CRDT_CONTRACT.md`), devices holding stored v2 bases automatically drop them and fold once from genesis or fresh v3 checkpoints. Owners republish v3 checkpoints on next settle. **Tests:** Update `chronolog/packages/peer-session/src/log-checkpoint.test.ts` to assert `principalId`-keyed prolly roots. |
| **CR-4** (Three Frontiers + `DomainOrderingMode`) | **Additive / clean cutover** (`LogApplicationSession` domains default to `'settled-sequence'`/`'arrival'` or `'authored-crdt'`). | Add `InputFrontier` / `ExecutionFrontier` / `CertifiedFrontier` to `DomainFoldEngine`, `DomainSettlementTracker`, and `LogRevision`; fix `settled-sequence` ordering to preserve exact batch order. | Update Tendriller `readView()` consumers to read structured frontiers where needed. |
| **CR-5** (`ClaimEvidence` + `AcceptancePolicy`) | **Small, clean direct cutover** (~3 files in `tendriller/session/`). | Replace `stabilityAt()` / `basis` with `ClaimEvidence` + `AcceptancePolicy` in `@chronolog/kernel`; wire directly into `LogSession`, `bindLogEffects`, `createLiveView`, and `SHARING.md` (zero legacy compat shims). | Update `tendriller/session/diagnostic-actions.mjs`, `log-home.mjs`, `log-public-reader.mjs`, and `tendriller/docs/tutorial/shared/helpers/proposals.mjs` in one synced PR via `pnpm dev:sync-downstream ../tendriller`. |
| **CR-6** (Float-free WASM + Fixed Interpreter Slot + Generalized `nanoda`) | **Zero breakage**; strictly improves Cloudflare `workerd` compatibility (matches existing `sqlite-cas.wasm` / `authority-jet.wasm` static precompilation pattern). | Add `forbidFloats` to `wasm-instrumentation.ts`; add bundled interpreter registry to `DomainFoldEngine`; generalize `chronolog-proof-cert/v1` and domain spec seals. | None in Tendriller (optional: expose bundled interpreter hook in `tendriller/server` Worker if hosting ledger domains). |
| **CR-7** (Binary CBOR Settlement Proofs + Weighted Consensus) | **Targeted wire update** in `tendriller/server/src/log-service.ts` and `notary-log.ts` where `encodeLogWire` / `createLogServiceHandler` serialize settlement statements. | Switch `DomainSettlementStatement` / quorum cert wire format to canonical binary CBOR (`log-wire/v2` or binary attachment); add `u64` weights & participation records to `protocols/src/bft.rs`. | Sync `tendriller/server/src/log-service.ts`, `notary-log.ts`, and `session/log-public-reader.mjs` via `pnpm dev:sync-downstream ../tendriller` when bumping `log-wire`. Roll out with clean version negotiation or coordinated server+worker release. |
| **CR-8** (`ProofBackend` Interface) | **Zero breakage.** | Extract `ProofBackend` in `@chronolog/verify`; adapt `proofs/sequence/` verifier to implement it. | None in Tendriller. |

### 3.3 Recommended Upstream Refactor Sequencing in `/home/werg/chronolog`

To keep `pnpm verify:all` green at every step and minimize Tendriller disruption, execute `CR-1`–`CR-8` in four clean commits/PRs:

1. **PR-A (Data & Frontier Core):** `CR-3` (`principalId` + prolly-backed `DomainFoldState` + `chronolog-checkpoint/v3`) + `CR-2` (domain-isolated commitments) + `CR-4` (3 explicit frontiers + `DomainOrderingMode`).
2. **PR-B (Evidence & Portable Verification):** `CR-5` (`ClaimEvidence` + `AcceptancePolicy`) + `CR-6` (float-free WASM + fixed bundled interpreter slot + generalized `nanoda-lean4.wasm` binding) + `CR-8` (`ProofBackend`).
3. **PR-C (Consensus & Wire Upgrade):** `CR-7` (binary CBOR settlement/quorum wire + weighted Malachite/Raft attached to `DomainSettlementTracker`) + sync Tendriller (`log-service.ts` / `notary-log.ts`).
4. **PR-D (Legacy Retirement):** Complete `CR-1` by migrating remaining `chronolog/examples/` and deleting retired `ApplicationSession`/`TopicKernel`/`SettlementAdmission`/`chronolog-cas-map/v1` code.

---

## 4. Shared Naming Conventions for Specs `01`–`06`

Unlike the exploratory drafts in `docs/candidates/`, **no wire tags are declared "frozen"** until backed by executable reference semantics and conformance vectors (Phase 0). The working identifiers used consistently across Specs `01`–`06` are:

* **Domain & Principal Identity:** `logId` (32 B genesis/branch hash), `domainId` (UTF-8 identifier within a log), `principalId = SHA-256("chronolog/principal/v1" || mldsa65PubKeyBytes)` (32 B).
* **Three Frontiers:** `InputFrontier`, `ExecutionFrontier`, `CertifiedFrontier`.
* **Evidence & Policy:** `ClaimEvidence` (8 orthogonal dimensions) and `AcceptancePolicy`.
* **Resource Primitives:** `ResourceId`, `ObjectId`, `VersionedObject` (`owned` | `shared` | `immutable`), `Capability`, `EscrowAllowance`, `TransitionIntent`, `CertifiedExport`.
* **Directly-Interpreted Core Language:** `Chronolog Resource Language` (`CRL`), a tiny syntactically total, bounded, first-order language specified in Lean 4 and executed by one fixed float-free WASM interpreter (`crl-interpreter.wasm`).
* **Authenticated State:** `@chronolog/prolly` (`hash-keyed` and `order-keyed` trees) + `verifyProllyProof`.
