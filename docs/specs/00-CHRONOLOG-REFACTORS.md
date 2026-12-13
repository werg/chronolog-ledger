# 00 — Upstream Chronolog Refactors, Codec Registry & Downstream Impact

**Status:** Active Foundational Specification (Working Draft — Pass 2, addressing all P0/P1 findings from [2026-12-13-gpt-astra-6.3-review-pass2.md](../reviews/2026-12-13-gpt-astra-6.3-review-pass2.md))  
**Target Upstream Repo:** [`/home/werg/chronolog`](file:///home/werg/chronolog/AGENTS.md)  
**Downstream Consumers Audited:** [`/home/werg/tendriller`](file:///home/werg/tendriller), `/home/werg/chronolog/examples/`, `/home/werg/chronolog/packages/pack/`, `/home/werg/chronolog/packages/verify/`, and `chronolog-ledger`

---

## 1. Purpose, Pre-Launch Posture & Firm Invariants

`chronolog-ledger` is designed as a downstream repository on top of `chronolog` adopting:

* **Overall System Architecture (Path A):** Chronolog as a universal distributed computing runtime where independently meaningful computations explicitly declare and verify their agreement, availability, disclosure, and computational evidence.
* **Economic Core (Path B):** A versioned capability-object / extended-UTXO resource model with transaction-level composition and a predicate-independent Universal Conservation Checker—executed **strictly on an ordered `'settled-sequence'` lane in Phases 0–4**, with distributed `'causal-object'` ownership certification reserved for a dedicated future protocol qualification gate.
* **Deployment Option (Path C):** Shared-sequencer / public settlement hub deployment built from the same narrow certified-export and domain-settlement primitives.

Because neither `chronolog` nor `tendriller` nor `chronolog-ledger` is publicly launched yet, we make **clean breaking cuts** in `/home/werg/chronolog` (`CR-1`–`CR-8`) with **zero long-lived legacy compatibility shims**, coordinated cleanly across `chronolog` and `tendriller` via `pnpm dev:sync-downstream ../tendriller`.

### Firm Upstream Invariants Preserved Unchanged

1. **Checkpoint-first cold reads on page logs:** Readers start from verified checkpoints and fold only the tail (`checkpoints.trust = 'none'` remains opt-in). Note: checkpoint-trusted execution is explicitly classified as `checkpoint-trusted` in `ClaimEvidence`, never silently promoted to `local-replay` or `validity-proven`.
2. **Pure post-quantum baseline:** ML-DSA-65 (FIPS 204), ML-KEM-768 (FIPS 203), `hkdf-aes-256-gcm`, SHA-256; zero classical public-key algorithms.
3. **Tier-1 runtime determinism:** Core verification, fold execution, prolly proofs, and proof verifiers produce bit-identical outputs across Node.js, browsers, and Cloudflare Workers (`workerd`), with zero host-native addons on the verification path.
4. **Device faults never decide facts:** Missing content or host faults interrupt folding (`FoldInterruptedError` / `HostFaultError`); they never become deterministic application rejections.

---

## 2. Normative Schema Ownership, Hashing & Ledger CBOR Registry

To eliminate cross-spec drift (`P0.1`, `P0.2`, `P0.8`), **every canonical type has exactly one owning specification**; all other specs MUST import and reference it rather than redefining it. No wire tags freeze until the Phase 0 independent Lean 4 + TypeScript evaluators pass all 18 golden conformance vectors ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).

### 2.1 Single-Owner Schema Registry

| Owning Spec | Authoritative Types & Schemas Owned |
| :--- | :--- |
| **Spec 00** | `principalId` formula, Normative Preimage Registry (§2.2), Strict Ledger CBOR Profile (§2.3), Upstream Refactor Plan (`CR-1`–`CR-8`), PR Cutover Sequence (§5). |
| **Spec 01** | `ClaimBundle`, `VerifiedClaim`, `PolicyContext`, `AvailabilityClaim` (`history-complete`, `continuation-complete`, `claim-witness-complete`, `externally-retained`), `AcceptancePolicy`, closed vs. local policy evaluation. |
| **Spec 02** | `InputFrontier` (tagged variants, no `-1`), `ExecutionFrontier` (binds `inputFrontierHash`, excludes local diagnostics), `DomainHeader`, `CertifiedFrontier`, `VerifiedDomainInput` (`VerifiedNotaryCut \| VerifiedSettlementBatch \| ProvisionalOverlay`), `DomainOrderingMode`, `chronolog-checkpoint/v3`. |
| **Spec 03** | `ResourceId`, `ObjectRef`, `VersionedObject`, `LedgerTopicState`, `IntentBody`, `ProposedIdentity`, `TransitionIntent`, `EscrowDatum`, `EscrowRedeemer` (`Init \| Release \| Refund`), `SettledAllowanceState`, Universal Conservation Checker & authoritative execution pipeline. |
| **Spec 04** | `CRL` AST, `Ty` (including `OutcomeTy`), typing rules, structurally total Lean `evalExpr`/`evalProgram`, exact cumulative cost semantics, `crl-interpreter.wasm` ABI, extended `nanoda-lean4.wasm` proposition/AST verifier, `chronolog-proof-cert/v2`, and `escrow_v1`. |
| **Spec 05** | `@chronolog/prolly` ledger table encodings under `LedgerTopicState`, typed CAS value envelopes (for deterministic `prollyValueLinks()`), 2-layer `TransitionWitness`, `verifyStep`, typed `PROLLY_NODE_MISSING → FoldInterruptedError` adapter, and measured scaling targets. |
| **Spec 06** | `CertifiedExport` (with distinct `documentDigest`, `documentRef`, `payloadDigest`, `exportId`), binary CBOR settlement QC transcript, Sharpest Minimal Core demo, authoritative **Phase 0–7 roadmap**, and the **18 Phase 0 golden conformance vectors**. |

### 2.2 Normative Hash Preimage Registry

Chronolog currently uses **two distinct hashing primitives** (`C/packages/canonical/src/hash.ts` framed `hashDomain` vs. raw ASCII-prefixed SHA-256). Every ledger digest MUST explicitly state which primitive it uses; **never** call `hashDomain` with an unregistered key.

* **Chronolog framed `hashDomain(key, payload)`** (`SHA-256(uint32be(tagByteLen) || utf8(tag) || 0x00 || payload)`): requires registering new keys in `C/packages/canonical/src/hash.ts` as part of `PR-A1`:
  * `'domainHeader'` → tag `'chronolog/domain-header/v1'` — hashes `DomainHeader` CBOR bytes → `domainStateRoot` (32 B).
  * `'ledgerTopic'` → tag `'chronolog-ledger/topic-state/v1'` — hashes `LedgerTopicState` CBOR bytes → ledger topic digest (32 B).
  * `'executionFrontier'` → tag `'chronolog/execution-frontier/v1'` — hashes `ExecutionFrontier` CBOR bytes → `executionFrontierHash` (32 B).
  * `'inputFrontier'` → tag `'chronolog/input-frontier/v1'` — hashes `InputFrontier` CBOR bytes → `inputFrontierHash` (32 B).
* **Explicit ASCII-prefixed SHA-256** (`SHA-256(asciiPrefix || payloadBytes)` — fixed framing, independent of `hashDomain` registry, identical in Lean 4, Rust `no_std`, and TypeScript):
  * `principalId`: `SHA-256("chronolog/principal/v1" || mldsa65PubKeyBytes[1952])` → `bstr(32)`.
  * `ResourceId`: `SHA-256("chronolog-ledger/resource/v1" || originLogId[32] || encodeUtf8LenPrefixed(originDomainId) || issuerPrincipalId[32] || salt[32])` → `bstr(32)`.
  * `txId`: `SHA-256("chronolog-ledger/tx/v1" || encodeLedgerCbor(IntentBody))` → `bstr(32)`.
  * Fresh `ObjectId`: `SHA-256("chronolog-ledger/obj/v1" || txId[32] || uint32be(outputIndex))` → `bstr(32)`.
  * `agreementDigest`: `SHA-256("chronolog-ledger/agreement/v1" || encodeLedgerCbor(BilateralAgreementCore))` → `bstr(32)`.
  * `exportPayloadDigest`: `SHA-256("chronolog-ledger/export-payload/v1" || encodeLedgerCbor(exportPayload))` → `bstr(32)`.
  * `exportId`: `SHA-256("chronolog-ledger/export-core/v1" || encodeLedgerCbor(CertifiedExportCore))` → `bstr(32)`.
  * `settlementCommitPreimage`: `SHA-256("chronolog-ledger/qc-commit/v1" || encodeLedgerCbor(CommitSignable))` → `bstr(32)`.
  * `settlementReadinessPreimage`: `SHA-256("chronolog-ledger/qc-readiness/v1" || encodeLedgerCbor(ReadinessSignable))` → `bstr(32)`.
  * `executionAttestationPreimage`: `SHA-256("chronolog-ledger/qc-exec/v1" || encodeLedgerCbor(ExecutionSignable))` → `bstr(32)`.
  * `CRL` AST CAS node: hashed via Chronolog's canonical CAS node hash (`C/packages/records/src/cas.ts`: includes links + CAS node domain framing), **never** raw content SHA-256.

### 2.3 Strict Ledger CBOR Profile (`encodeLedgerCbor` / `decodeLedgerCbor`)

Because `C/packages/kernel/src/cbor-helper.ts` supports tagged floats, decodes small bigints to JS `number`, and stringifies map keys, all ledger canonical structures (`IntentBody`, `VersionedObject`, `DomainHeader`, `LedgerTopicState`, `ClaimBundle`, `CertifiedExport`, settlement QCs, `CRL` ASTs) MUST use a closed **Strict Ledger CBOR** profile:

* **RFC 8949 Deterministic CBOR**: definite lengths only, shortest integer encodings, unique sorted map keys (canonical bytewise order), canonical round-trip re-encode equality check on decode, strict max depth (`32`) and byte caps.
* **Zero floats:** Major type 7 floats (`f16`/`f32`/`f64`) and tagged float representations are rejected deterministically.
* **Exact integer decoding:** Never coerce between JS `number` and `bigint` based on magnitude; schema decoders explicitly decode every `U64` as `bigint` (0..2⁶⁴−1) and every `U256` as **`bstr(32)` unsigned big-endian** (zero leading-zero stripping, exact 32 bytes everywhere across Specs `01`–`06`!).
* **Binary primitives:**
  * `PrincipalId` / digests / `ObjectId` / `ResourceId`: `bstr(32)`.
  * ML-DSA-65 public key: `bstr(1952)`; ML-DSA-65 signature: `bstr(3309)`.
  * `CasRef`: explicitly typed 2-element array `['cas', bstr(32)]` (with canonical ASCII rendering `cas:sha256-<64-hex>` for JS/JSON boundaries and explicit link extraction for `@chronolog/prolly` per Spec 05).
  * Optional fields: omitted map key (or explicit `null` only where schema declares `T | null`, never both).
  * Canonical empty prolly root: `null` (encoded as CBOR `null`, meaning 0 entries; never an empty byte string).

---

## 3. The Eight Upstream Breaking Refactors (`CR-1` – `CR-8`)

### CR-1 — Unify Runtime Architecture onto the Domain / CALM Core

* **Current state:** `chronolog` maintains two parallel stacks: legacy `ApplicationSession` / `TopicKernel` / `SettlementAdmission` / `chronolog-cas-map/v1` AND the newer Domain / CALM stack (`LogSession`, `LogApplicationSession`, `DomainFoldEngine`, `DomainSettlementTracker`, `@chronolog/datalog`, `@chronolog/prolly`, `SovereignFuelMeter`).
* **Breaking cutover & explicit capability migration matrix** (replaces abbreviated retirement plan per Pass-2 §3.1):

| Legacy Component / Consumer in `/home/werg/chronolog` | Disposition | Required Replacement & Qualification Gate |
| :--- | :--- | :--- |
| `packages/peer-session/src/application-space.ts` | **Port** | Multi-log owner leasing over `LogApplicationSession` + shared store/device. |
| `packages/peer-session/src/consensus-driver.ts` + `protocols/src/bft.rs` / `raft` | **Port** | Attach `Malachite` / `raft-rs` WASI reactors directly to `DomainSettlementTracker` + `VerifiedSettlementBatch` (`CR-4`, `CR-7`). |
| `packages/verify/src/browser-consensus.integration.ts` & `native-consensus-chaos.integration.ts` | **Port** | Re-target browser IndexedDB consensus & crash-chaos qualification onto `LogSession` + `DomainSettlementTracker`. |
| `packages/verify/src/dst.ts` | **Port** | Re-target deterministic discrete-event simulation cluster (`DstCluster`) onto `LogSession` / `DomainFoldEngine`. |
| `packages/pack/src/registry-client.ts` & `cli.ts` | **Port** | Update pack registry client & generated scaffold to emit `LogApplicationSession` apps. |
| `examples/` (`local-log.mjs`, `reservations.mjs`, `interpretation.mjs`, `admission-trace.mjs`, `inspect-reservation.mjs`, `playground/`) | **Port** | Rewrite onto `LogApplicationSession` (matching `examples/walkthrough.mjs`). |
| `packages/records/src/cas-map.ts` (`CasMissingNodeError`, `hydrateCasRead`) | **Split & Retire** | Extract `CasMissingNodeError` / `hydrateCasRead` into `packages/records/src/cas-errors.ts` (preserving `merkle-pages.ts` and `cas-objects.ts` imports); retire `CasMap` once `history.ts` moves to `@chronolog/prolly` / `LogSessionStore`. |
| `packages/materializer/src/kernel.ts` (`TopicKernel`), `settlement-admission.ts`, `ApplicationSession` | **Retire** | Delete after all ported qualification suites (fault injection, determinism, chaos, consensus, `SHARING.md`) pass on the unified Domain core. |

*(No bundle-size reduction claim is assumed until measured with actual post-retirement browser/Worker build output.)*

---

### CR-2 — Domain = Independent Execution & Commitment Boundary

* **Current state:** `TopicKernel` places all public topics in one `'public'` partition (`kernel-roots.ts`), while `LogSession` folds per domain (`DomainFoldEngine`) using notary receipt-time cuts—**not** yet authenticated committee-height-linked authority execution (`P0.3`).
* **Breaking cutover:**
  1. Every domain `d` commits an independent canonical **`DomainHeader` → `domainStateRoot(d)`** (defined in [Spec 02 §2.2](02-TEMPORAL-SEMANTICS.md)), where ledger domains store their typed `LedgerTopicState` inside `topicsRoot`.
  2. Mutating domain `A` NEVER modifies `domainStateRoot(B)`.
  3. Authority/control lives in the dedicated `authority` domain, linked by authenticated `(authorityHeight, authorityStatementHash, authorityRoot)` in `VerifiedAuthorityCut` (authenticated authority *execution*, not merely an unverified statement hash!).

---

### CR-3 — 32-Byte `principalId` in Registers, Scoped Key Directory & `@chronolog/prolly` State

* **Current state:** `DomainFoldEngine` stores flat arrays of full 1,952-byte ML-DSA-65 pubkeys in `authorLastOps` (`domain-fold.ts:443`) and exposes synchronous `ReadonlyMap` head access to QuickJS and SQLite (`quickjs-sandbox.ts:1571`, `sqlite-cas/src/driver.ts:268`), whereas `@chronolog/prolly` (`tree.ts`) is async. Meanwhile, Tendriller uses raw public keys in auth/tool contracts (`source-tools.mjs`, `agent-requests.mjs`, `hybrid-memory.mjs`, `project-hub.mjs`) and `log-session-genesis.ts` supports epoch-scoped pseudonyms for hidden senders (`P0.4`).
* **Breaking cutover (scoped cleanly per Pass-2 `P0.4`):**
  1. **Keep raw 1,952-byte ML-DSA-65 public keys** in signed authentication material, `tx.author`, and explicit key-bearing contracts—**and preserve epoch-scoped pseudonyms** on private hidden-sender domains (never force a globally public raw-key directory that breaks sender privacy!).
  2. Use strict 32-byte **`principalId = SHA-256("chronolog/principal/v1" || pubKeyBytes)`** for compact registers (`authorLastOps`, resource ownership, capability holders) with a scoped `authority` key-resolution table (per-log / per-group scope with defined registration & historical retention).
  3. **Synchronous Head-Access Seam for QuickJS / SQLite:** Because `@chronolog/prolly` reads are async while QuickJS/SQLite host callbacks are sync, `DomainFoldEngine` adopts an explicit **hydrate-and-interrupt** cycle:
     * Capture immutable `headsRoot` (`@chronolog/prolly`);
     * Hydrate known required paths (topic heads + submitting author's `principalId` + declared assumption topics) into an in-memory sync cache before invoking QuickJS/SQLite;
     * Any unhydrated lookup inside a sandbox invocation throws a typed `ProllyMissingNodeInterrupt` (caught by `DomainFoldEngine`, hydrated via `cas`, and retried identically to `CasMissingNodeError`—or surfacing `FoldInterruptedError` if unavailable);
     * Preserve `DomainFoldHeads.known` (`unknown` vs. `proven absent`); stage head updates and commit new prolly roots atomically with the fact.
  4. **Typed CAS Value Envelopes for `@chronolog/prolly` (`P0.13`):** Upstream `prollyValueLinks()` (`chunker.ts:338–358`) currently regex-scans ASCII `cas:sha256-...` strings, which misses raw binary CBOR hashes. Add a deterministic typed CBOR value envelope (`['cas', bstr(32)]` link walker) shared by `buildProllyTree`, `mutateProllyTree`, and `verifyProllyProof`.
  5. **Typed Missing-Node Errors (`P0.13`):** Replace raw string throws (`PROLLY_NODE_MISSING: <hash>`) in `packages/prolly/src/tree.ts` with structured `ProllyMissingNodeError` carrying `{ code, hash, kind: 'node' | 'value' }` so `DomainFoldEngine` translates them deterministically to `FoldInterruptedError({ reason: 'missing-content', missing: [hash] })`.
  6. **Checkpoint Cutover (`P0.5`):** Acknowledge that live upstream code currently uses `LOG_CHECKPOINT_FORMAT = 'chronolog-notary-checkpoint/v1'` (`log-session-checkpoint-format.ts:11`, JSON-in-CBOR), NOT `chronolog-checkpoint/v2`, and `log-service-runtime.ts:775–799` allows pruning arrival-ordered fact bodies. Therefore **`chronolog-checkpoint/v3`** (defined solely in [Spec 02 §5.4](02-TEMPORAL-SEMANTICS.md)) is activated via **pre-launch genesis reseed or explicit certified migration from complete histories**—never an unsafe "drop cache and assume full genesis replay is always available" fallback (if history was pruned and no valid v3 base exists, fail closed with `HISTORY_UNAVAILABLE`).

---

### CR-4 — Verified Input Adapter, Three Explicit Frontiers & Ordering Modes

* **Current state:** `log-session.ts:2250–2296` sorts by notary receipt time and folds **one fact at a time** (resetting `perStatementMaxFuel` per fact), `domain-fold.ts:721` still computes `effectiveTimeMs = fact.authorTime ?? params.statementTimeMs`, and `log-session.ts:1819` applies latest withdrawals retroactively (`P0.3`).
* **Breaking cutover:**
  1. Introduce the explicit **`VerifiedDomainInput`** boundary (`VerifiedNotaryCut | VerifiedSettlementBatch | ProvisionalOverlay`) consumed uniformly by live execution, replay, branch reconstruction, checkpoints, and stateless verification ([Spec 02 §2](02-TEMPORAL-SEMANTICS.md)). Never convert receipt time into a synthetic committee height.
  2. Enforce **batch-atomic folding** for `VerifiedSettlementBatch`: one shared `perStatementMaxFuel` across the whole batch, exact committed `(height, batchIndex)` order, committed `effectiveTimeMs = batch.effectiveTimeMs` (ignoring client-claimed `authorTime` for deadlines), and strict prohibition of retroactive withdrawal application across protected settled prefixes.
  3. Separate `InputFrontier`, `ExecutionFrontier`, and `CertifiedFrontier` cleanly (owned by Spec 02).
  4. Define explicit `DomainOrderingMode`: `'authored-crdt'` and `'settled-sequence'` active in PR-A / Phases 0–4; `'causal-object'` **explicitly reserved & inactive** until its distributed exclusivity/liveness protocol is independently qualified (`P0.9`). Explicitly retire legacy `'order-program'` (`consensus-state.ts:18`) unless needed by a specific pinned migration.

---

### CR-5 — Composable `ClaimBundle` / `VerifiedClaim` / `AcceptancePolicy` (Per-Domain API)

* **Current state:** `log-application.ts:937` derives a single `basis.state` from pending counts; `live-view.ts:85–120` uses `basis` for IndexedDB persistence & dedup; `consensus-state.ts:308` exposes `stabilityAt()`.
* **Breaking cutover (direct cutover, zero legacy shims):**
  1. Split portable `ClaimBundle` from process-local `VerifiedClaim` and `PolicyContext` ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md)).
  2. Expose **per-domain / per-topic** evidence (`view.evidenceForDomain(domainId)`, `view.evidenceForTopic(topic)`, `view.satisfiesDomain(domainId, policy, ctx)`)—**never** collapse a mixed-domain workspace into a single `view.evidence` shortcut (`§3.2`).
  3. Ensure `createLiveView` re-renders whenever `VerifiedClaim` changes *even if `domainStateRoot` is unchanged*, never deserializes IndexedDB snapshots into verified handles, and uses a versioned bigint-safe cache codec.
  4. Protect certified economic prefixes in `DomainSettlementTracker` **globally by contract policy**—retire local `markIrreversibleEffectReleased` from consensus takeover validity (`P0.17`), and exclude timed takeovers from protected economic profiles.

---

### CR-6 — Strict Float-Free WASM, Bundled Interpreter Slot & Extended `nanoda-lean4.wasm`

* **Current state:** `wasm-instrumentation.ts:558–566` inserts float scratch locals; `C/specs/lean/wasi-checker/src/main.rs:270–323` checks only that a theorem *name* exists (not its proposition!) and reads unauthenticated literal strings (`P0.16`); `verification-objects.ts:85–95` enforces a closed JS-only `chronolog-proof-cert/v1` schema.
* **Breaking cutover:**
  1. Add a **strict float-free WASM validation & instrumentation profile** (`forbidFloats: true`) validating types, imports, locals, globals, conversions, unreachable ops, and omitting float scratch locals; include the profile in instrumentation cache keys.
  2. Add a **statically bundled interpreter registry** in `DomainFoldEngine` (reusing `workerd-plugin.ts:42–68` static WASM imports and explicit build-manifest pinning, since `WebAssembly.Module` cannot be re-hashed from raw bytes at runtime).
  3. **Extend `nanoda-lean4.wasm` (`P0.16`):** Upgrade `specs/lean/wasi-checker/` to verify (a) exact pinned `CRL` semantic environment hash, (b) canonical quotation/extraction of the deployed `CRL` AST declaration from the checked export, (c) **exact required theorem propositions** supplied by the domain policy (never chosen by the certificate!), and (d) exact axiom allowlist + axiom types. Version the certificate format explicitly as **`chronolog-proof-cert/v2`** (discriminated target union).

---

### CR-7 — Dedicated Binary CBOR Settlement RPC/Attachment + Weighted Malachite Core

* **Current state:** `C/packages/kernel/src/codec.ts:625` already uses CBOR for statement bodies; `consensus-driver.ts:405–456` uses JSON for settlement messages; `log-wire.ts` uses tagged base64 JSON—which Tendriller compares via `encodeLogWire(a) !== encodeLogWire(b)` (`notary-log.ts:470`) and `log-service-runtime.ts:747,1901` hashes directly into authority roots (`§3.3`). Meanwhile `protocols/src/bft.rs:162,255,325` and `bft_wire.rs:349` hardcode unit weights and signer counts (`P0.18`).
* **Breaking cutover (narrowed safely per Pass-2 `§3.3` & `P0.18`):**
  1. **Keep `encodeLogWire` JSON intact** for ordinary page-log HTTP/WS RPCs and persisted identities so Tendriller's `notary-log.ts`, `log-forks.mjs`, `log-page.mjs`, and authority root hashing remain untouched!
  2. Introduce a **dedicated binary CBOR settlement RPC/attachment** (`application/cbor` endpoint + binary WS sub-frame) exclusively for settlement statements, post-decision commit/readiness/execution QCs, and `CertifiedExport` bundles ([Spec 06 §2](06-COMPOSITION-AND-MINIMAL-CORE.md)).
  3. Keep the participation bitmap **strictly inside the QC** (never inside the signed statement body, preventing circularity `P0.18`).
  4. Parameterize `BftHost` (`protocols/src/bft.rs`, `bft_wire.rs`, `consensus-driver.ts`, `consensus-state.ts`) for `u64` validator weights (tested with `[4, 1, 1, 1]` asymmetric quorum gate), while keeping Raft as ordinary majority-by-member CFT (`P0.18`).

---

### CR-8 — Minimal `ProofBackend` Interface (Phase 5 Qualification)

* **Current state:** `proofs/sequence/` implements a RISC Zero transparent STARK backend (`qualification.json`: ~224 KB receipts, 90–302 ms across Node/Chromium/`workerd`, explicitly lower soundness target documented in `proofs/common/README.md:25`).
* **Cutover (deferred substantive work to Phase 5 per `§3.4`):** Reserve the small `ProofBackendDescriptor` + `ProofReceipt` + `verify(receipt, expectedRelation, publicInputs, fuelMeter)` contract in `@chronolog/verify` during `PR-B`, keeping substantive PQ proof backend qualification strictly in **Phase 5** ([Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md)).

---

## 4. Verified Downstream Impact Matrix (`tendriller` & `chronolog`)

Every affected file below was verified directly against `/home/werg/tendriller` (`562a2c66`) and `/home/werg/chronolog` (`59b7c6a5`):

| Refactor | Verified Impact on `/home/werg/tendriller` | Verified Impact on `/home/werg/chronolog` | Concrete Action |
| :--- | :--- | :--- | :--- |
| **CR-1** | Zero live `ApplicationSession`/`TopicKernel` calls; benefits from single runtime. | Touches `packages/pack` (`registry-client.ts`, `cli.ts`), `verify/src/dst.ts`, `browser-consensus.integration.ts`, `native-consensus-chaos.integration.ts`, `application-space.ts`, `history.ts`, `cas-objects.ts`, `merkle-pages.ts`, and `examples/`. | Port all items in §3 `CR-1` capability matrix & verify replacement qualification suites before deleting legacy v2. |
| **CR-2** | Already uses per-domain folds & `authority` domain. | `DomainHeader` replaces flat public partition; `VerifiedAuthorityCut` authenticates authority execution. | Register new hash domains in `packages/canonical/src/hash.ts`. |
| **CR-3** | Raw keys stay in auth/`tx.author`/pseudonyms (`source-tools.mjs`, `agent-requests.mjs`, `hybrid-memory.mjs`, `project-hub.mjs`); pre-launch logs reseed cleanly onto `checkpoint/v3`. | Async-prolly hydrate/interrupt seam in `domain-fold.ts`, `quickjs-sandbox.ts`, `sqlite-cas/src/driver.ts`, `log-session-branches.ts`, `log-programs.ts`; typed value envelopes + `ProllyMissingNodeError` in `packages/prolly`; `chronolog-notary-checkpoint/v1` → `chronolog-checkpoint/v3`. | Update `page-log-fold-heads.property.test.ts` and `log-checkpoint.test.ts`; reseed disposable pre-launch Tendriller dev stores. |
| **CR-4** | Needs update where `LogApplicationSession` consumes `VerifiedDomainInput` / `LogRevision` frontiers. | `log-session.ts:2250`, `domain-fold.ts:721,825`, `log-session.ts:1819` refactored to batch-atomic `VerifiedDomainInput`. | Add `TS-01`–`TS-10` regression suite including batch fuel and late-edit invariance. |
| **CR-5** | **6 verified Tendriller files** to update directly: `contract/serverless.mjs:133`, `docs/tutorial/shared/helpers/persisted-view.mjs:53–80`, `hub-tools.mjs:247`, `scripts/test-consumer.mjs:181`, `scripts/test/current-snapshot.test.mjs:17–26`, `scripts/test/live-view-first-sync.test.mjs:31–50`. | `log-application.ts:937`, `live-view.ts:85–120`, `consensus-state.ts:297,308,477`, `effect-release.ts:197–240`. | Direct cutover to per-domain/per-topic `ClaimBundle`/`VerifiedClaim`/`AcceptancePolicy` + synced `tendriller` PR. |
| **CR-6** | Zero breakage; aligns with `workerd-plugin.ts` static WASM loading. | `wasm-instrumentation.ts:558`, `specs/lean/wasi-checker/src/main.rs:270`, `records/src/verification-objects.ts:85`, `verify/src/lean.ts`. | Ship `forbidFloats`, bundled interpreter registry, and extended `nanoda` proposition/AST checker in Phase 3 (`PR-B`). |
| **CR-7** | **Zero breakage to `log-wire`!** (`notary-log.ts`, `log-service.ts`, `log-page.mjs`, `log-forks.mjs` stay intact on JSON `log-wire`). Optional adoption of new binary CBOR settlement endpoint when hosting BFT domains. | `protocols/src/bft.rs`, `bft_wire.rs`, `consensus-driver.ts`, `consensus-state.ts`, plus new binary settlement attachment codec. | Keep `encodeLogWire` intact; add separate binary CBOR settlement RPC + `[4,1,1,1]` weighted BFT test in Phase 4 (`PR-C`). |
| **CR-8** | Zero breakage. | Minimal `ProofBackendDescriptor`/`ProofReceipt` interface in `@chronolog/verify`; full PQ backend work deferred to Phase 5. | Reserve interface in `PR-B`; qualify backends in Phase 5. |

---

## 5. Split Implementation & Upstream Cutover Sequence

Instead of one monolithic PR-A, upstream refactors and `chronolog-ledger` milestones proceed in small, independently verifiable slices synchronized with [Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md):

| Step | Repo | Scope | Exit Gate |
| :--- | :--- | :--- | :--- |
| **Phase 0 (Reference Foundation)** | `chronolog-ledger` | Independent Lean 4 + TypeScript reference evaluators, strict ledger CBOR codec, and the **18 golden conformance vectors** ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)). | Bit-identical bytes, `txId`, roots, rejections, and release evidence across Lean & TS on all 18 vectors (including *two escrows, one payout → rejected* and *locked beneficiary output → rejected*). |
| **PR-A1** | `chronolog` | `CR-2` + `CR-3` core: register hash domains, 32-byte `principalId` heads + sync hydrate/interrupt seam, typed prolly CAS value envelopes, `ProllyMissingNodeError`, `DomainHeader`. | Full and sparse execution parity; `ProllyMissingNodeError` → `FoldInterruptedError` tests green. |
| **PR-A2** | `chronolog` | `CR-4` + `CR-5`: `VerifiedDomainInput`, batch-atomic `DomainFoldEngine`, 3 explicit frontiers, `ClaimBundle`/`VerifiedClaim`/`AcceptancePolicy` + synced 6-file `tendriller` update. | Live, branch, and replay parity; `tendriller` test suite green via `pnpm dev:sync-downstream`. |
| **PR-A3** | `chronolog` | `chronolog-checkpoint/v3` cutover + coordinated pre-launch profile activation. | Restore, pruning (`HISTORY_UNAVAILABLE`), fault interruption, and cold-read tail tests green. |
| **Phase 1–2** | `chronolog-ledger` | Restricted ordered resource kernel + `escrow_v1` (Phase 1) + mixed collaborative & settled workspace demo with durable effects (Phase 2). | Conservation, unique consumption, document-digest invariance, restore, and effect durability verified. |
| **PR-B + Phase 3** | `chronolog` + `chronolog-ledger` | `CR-6` (`forbidFloats`, bundled `crl-interpreter.wasm` slot, extended `nanoda` proposition/AST checker, `chronolog-proof-cert/v2`) + minimal `CR-8` interface + stateless `TransitionWitness` (`verifyStep`). | Cross-runtime parity across Node 24, Chromium, and `workerd` + measured witness budgets. |
| **PR-C + Phase 4** | `chronolog` + `chronolog-ledger` | `CR-7` (dedicated binary CBOR settlement QC RPC, weighted `Malachite` on `DomainSettlementTracker`) + Carol offline verification (Option A replay + Option B execution QC). | Fixed-committee (`n = 4, 7, 13`, plus `[4,1,1,1]`) end-to-end Minimal Core demo green. |
| **PR-D** | `chronolog` | Complete `CR-1` legacy retirement (`ApplicationSession`, `TopicKernel`, `SettlementAdmission`, `CasMap`) after all ported suites in §3 pass. | `pnpm verify:all` green in `chronolog` and `tendriller`. |
| **Phases 5–7** | `chronolog-ledger` | `CR-8` PQ proof backend experiments (Phase 5) → economic consensus (Phase 6) → mesh & rollups (Phase 7), pulling selectively from `docs/candidates/`. | Independent security & benchmark decision gate per phase. |
