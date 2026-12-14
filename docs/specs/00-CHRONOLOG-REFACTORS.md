# 00 — Chronolog Integration, Codec Registry & Upstream Refactors

**Status:** Active Foundational Specification (Pass 3, 2026-12-14). This pass realigns the spec with Chronolog main after the no-notary, authored-order and ApplicationSpace removals.
**Target upstream:** Chronolog `main` at `a20f857a`. Every upstream reference below was checked against that revision (checkout `~/chronolog-worktrees/batch2`).
**Reconciliation plan:** the port of `CR-1`–`CR-8` onto main is planned in Chronolog `docs/LEDGER_PORT.md` (branch `feat/ledger-cr1-cr8`, worktree `~/chronolog-worktrees/ledger-cr`). Its verdicts (*port*, *redesign*, *refuse*, *defer*) apply, with one owner override (2026-12-14): the proof-backend registry, the interpreter registry and an anchor finality certificate are **kept, in main-native form** (§3 `CR-6`–`CR-8`). The remaining open questions are listed in §6.
**Executable parity:** `conformance/chronolog-main-parity.test.ts` checks the ledger against the pinned revision bit for bit (§2.4).

---

## 1. Purpose and Firm Invariants

`chronolog-ledger` is a downstream repository on top of Chronolog:

* **Path A (architecture):** Chronolog is the distributed computing runtime. Each computation declares and verifies the agreement, availability, disclosure and computational evidence it needs.
* **Path B (economic core):** a versioned capability-object / extended-UTXO resource model with transaction-level composition and a predicate-independent Universal Conservation Checker. Economic domains execute on the **final-prefix lane** (§2.5), which this repository calls `'settled-sequence'`. Distributed `'causal-object'` ownership certification stays reserved until its own qualification gate.
* **Path C (deployment):** a public settlement hub, built from the same certified exports and anchor finality as everything else.

Nothing is publicly launched, so breaking cuts are preferred to compatibility shims, and there is one way of doing each thing.

### Firm invariants

1. **Apps never wait for finality in normal paths.** A write is folded locally and shown at once (the provisional overlay); peers see it when it arrives. Finality is an opt-in hook for specific transactions: `op.finalized()`, `app.whenFinal(domain)`, `session.queryFinal(domain, topic, input)` and `factStatus`. A ledger's settlement (an escrow payout exported to an outsider, an offline verifier's check) is such an opt-in. Ordinary ledger flows, examples and templates do not wait. A later refusal (`late`) is handled as an ordinary rejection.
2. **No dependency on a trusted notary.** Finality comes from signers named in genesis (§2.5). A Tendriller page uses the host's debounced notary by default (`notaryPolicy(hostKey)`), but neither Chronolog nor the ledger depends on it.
3. **Pages are peer-to-peer on Chronolog primitives.** Facts and anchors travel over the existing peer and fact paths. The ledger adds no host-relayed data path and no parallel settlement RPC.
4. **Pure post-quantum baseline:** ML-DSA-65 (FIPS 204), ML-KEM-768 (FIPS 203), SHA-256. ML-DSA-65 is Chronolog's zero-import wasm module (`@chronolog/protocol`, `mldsa65.wasm`), used everywhere; runtimes that cannot compile wasm at run time call `installMLDSA65Module` before the first signature.
5. **Tier-1 determinism:** verification, folding and proof verification give bit-identical results across Node.js, browsers and `workerd`, with no host-native addons on the verification path.
6. **Device faults never decide facts:** missing content or host faults interrupt folding (`FoldInterruptedError` / `HostFaultError`); they never become deterministic rejections.
7. **zk proofs are kept and developed.** Chronolog has one unified zk sequence verifier (`proofs/sequence/verifier`, "Chronolog's one receipt verifier"). The proof-backend registry (§3 `CR-8`) registers that verifier; it is not a second proof path, and no proof or observation is deleted as unused.

---

## 2. Schema Ownership, Hashing, Ledger CBOR and Upstream Primitives

Every canonical type has exactly one owning specification; the others import it. Wire tags freeze only after the independent Lean 4 and TypeScript evaluators pass the golden conformance vectors ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).

### 2.1 Single-owner schema registry

| Owning spec | Types and schemas owned |
| :--- | :--- |
| **Spec 00** | `principalId`, the hash preimage registry (§2.2), the Strict Ledger CBOR profile (§2.3), the Chronolog primitives the ledger consumes (§2.4–§2.5), and the refactor plan (§3). |
| **Spec 01** | `ClaimBundle`, `VerifiedClaim`, `PolicyContext`, `AvailabilityClaim`, `AcceptancePolicy`, closed vs. local policy evaluation. |
| **Spec 02** | `InputFrontier`, `ExecutionFrontier`, `DomainHeader`, `CertifiedFrontier`, `VerifiedDomainInput` (`VerifiedFinalPrefix \| ProvisionalOverlay`), `DomainOrderingMode`, the ledger's use of `chronolog-checkpoint/v3`. |
| **Spec 03** | `ResourceId`, `ObjectRef`, `VersionedObject`, `LedgerTopicState`, `IntentBody`, `ProposedIdentity`, `TransitionIntent`, `EscrowDatum`, `EscrowRedeemer`, `SettledAllowanceState`, the Universal Conservation Checker and execution pipeline. |
| **Spec 04** | `CRL` AST and types, the Lean evaluator, cost semantics, the `crl-interpreter.wasm` ABI, the extended `nanoda-lean4.wasm` checker, `chronolog-proof-cert/v2`, `escrow_v1`. |
| **Spec 05** | `@chronolog/prolly` ledger table encodings, typed CAS links, the 2-layer `TransitionWitness`, `verifyStep`, scaling targets. |
| **Spec 06** | `CertifiedExport`, how an export carries a `chronolog-anchor-cert/v1` finality certificate (§3 `CR-7`), the Sharpest Minimal Core demo, the Phase 0–7 roadmap, the golden conformance vectors. |

### 2.2 Hash preimage registry

Two primitives are in use. Every ledger digest states which one it uses.

* **Framed `hashDomain(key, payload)`** = `SHA-256(uint32be(len(tag)) ‖ utf8(tag) ‖ 0x00 ‖ payload)`, Chronolog's `domainSeparatedBytes` (`packages/canonical/src/hash.ts`). Keys:
  * `domainHeader` → `chronolog/domain-header/v1` (`DomainHeader` CBOR → `domainStateRoot`). Ported upstream with PR-A1.
  * `executionFrontier` → `chronolog/execution-frontier/v1`; `inputFrontier` → `chronolog/input-frontier/v1`. Ported upstream inside the checkpoint (§3 `CR-4`).
  * `ledgerTopic` → `chronolog-ledger/topic-state/v1`; `stateTable` → `chronolog-ledger/state-table/v1`. **Ledger-owned.** Chronolog does not register them until a Chronolog program hashes `LedgerTopicState` (LEDGER_PORT verdict *refuse here*).
* **ASCII-prefixed SHA-256** = `SHA-256(asciiTag ‖ payload)`. This is identical in Lean 4, Rust `no_std` and TypeScript. Every variable-length field is length-framed or self-delimiting CBOR. All 29 tags in use were checked to be prefix-free.
  * `principalId` = `SHA-256("chronolog/principal/v1" ‖ mldsa65PublicKey[1952])`. Chronolog main identifies principals by public-key hex today. PR-A1 ports `principalIdSync` with this formula (ledger-cr `386dad76`).
  * `ResourceId`, `txId`, fresh `ObjectId`, `sigPayload`, `requestKey`, `agreementDigest`, `effectId`, `effectPayloadDigest`, `exportPayloadDigest` and `exportId` use the `chronolog-ledger/*/v1` tags in `packages/core/src/sha256.ts` and `types.ts`.
  * **Retired with the `CR-7` redesign:** `chronolog-ledger/committee/v1`, `qc-commit/v1`, `qc-readiness/v1` and `qc-exec/v1`. They belong to the ledger-defined `SettlementQC`, which anchor finality replaces (§3 `CR-7`). The code still carries them until the committee demo is migrated.
* **Chronolog-owned preimages the ledger reads** (§2.4): the anchor statement (`chronolog/anchor/v1`), the fact signature payload (`chronolog/fact/v1`), `computeFactId` = `SHA-256(payload ‖ signature)`, and the FIPS 204 ML-DSA context `chronolog/ML-DSA-65/v1`.
* A `CRL` AST CAS node is hashed with Chronolog's canonical CAS node hash, never raw content SHA-256.

### 2.3 Strict Ledger CBOR profile

Chronolog's kernel CBOR accepts floats and decodes small integers to JS numbers. Ledger canonical structures (`IntentBody`, `VersionedObject`, `DomainHeader`, `LedgerTopicState`, `ClaimBundle`, `CertifiedExport`, `CRL` ASTs) therefore use a closed profile:

* RFC 8949 deterministic CBOR: definite lengths, shortest integer heads, unique map keys in bytewise order of their encodings, and a re-encode equality check on decode. Maximum depth 32, with byte caps.
* No floats, simple values other than `false`, `true` and `null`, negative integers or tags.
* Every `U64` decodes to `bigint`. Every `U256` is `bstr(32)`, unsigned big-endian.
* `PrincipalId`, digests, `ObjectId` and `ResourceId` are `bstr(32)`. An ML-DSA-65 key is `bstr(1952)` and a signature is `bstr(3309)`. `CasRef` = `['cas', bstr(32)]`. An empty prolly root is `null`.

For the arrays, text, unsigned integers and `null` that anchor statements use, this profile and Chronolog's kernel CBOR give identical bytes. The parity suite checks this on every anchor it hashes.

### 2.4 Chronolog main primitives the ledger consumes

| Primitive | Chronolog main (`a20f857a`) | Ledger use | Parity check |
| :--- | :--- | :--- | :--- |
| **Page fact** | `UnsignedFact` (`kernel/src/codec.ts:61`), with record version `v: 1`, an ML-DSA-65 `author` key, a signed `authorTime`, `target` and `label`. Signature over `chronolog/fact/v1 ‖ payload`. `factId` = `SHA-256(payload ‖ signature)`. These are the "v3 page facts" of the page-log design; there are no receipt heights. | A ledger fact carries one `TransitionIntent` as a command part. Its `factId` and signed `authorTime` are the ones Chronolog computes. | — |
| **Authored order** | `compareAuthored`: `authorTime`, then `factId` (`peer-session/src/log-entries.ts:10`). Used by every domain, the authority domain included. Arrival order is gone. | `orderAuthoredFacts` (TS) and `authoredOrder` (Lean) use the same key. | 300 facts with forced ties |
| **Anchor statement** | `AnchorStatement` `{v:1, logId, domain, signer, seq, prev, atMs, covers, signature}`, signed over `chronolog/anchor/v1 ‖ CBOR([logId, domain, signer, seq, prev, atMs, covers])`. The hash is SHA-256 of the same bytes. Statements are hash-chained per signer and domain, and `AnchorBook` detects equivocation (`peer-session/src/log-anchors.ts`). | `packages/core/src/anchors.ts` reads anchors offline: preimage, hash, field checks, signature, and chain links. | preimages, hashes, 7 tamperings, 14 malformed fields, chains |
| **Settlement policy** | `SettlementPolicy = 'none' \| {signers:{roles?, keys?}, quorum?, slackMs?, intervalMs?, maxFutureSkewMs?}` in genesis `settlement`, overridable per domain. Constructors are `notaryPolicy(key)` and `committeePolicy(keys, quorum)`. The default is owners and admins, majority, slack 10 min. Quorums count signers; there are no weights yet (§3 `CR-7`). | Each economic domain names its policy in genesis (§2.5). | — |
| **Final cut** | `decideDomain`: a fact is accepted with ≥ q listings and refused once n − q + 1 signers fail to list it by their first statement dated ≥ `authorTime + slackMs`. The cut stops before the first undecided fact. An application domain's cut is capped at the authority domain's cut. Votes never change once cast, so the final prefix never moves back (`specs/tla/AnchorFinality.tla`). | The ledger executes only the final prefix (§2.5). | — |
| **Late refusal** | `refusalOf(factId)` → `{code: 'late', reason: 'authored before a closed window'}` (`log-session.ts:2112`). | A refused ledger fact is an ordinary rejection of the provisional transaction. | — |
| **Opt-in finality** | `LogOperation.finalized()`, `LogApplicationSession.whenFinal(domain)` and `.finality(domain)`, `LogSession.queryFinal(domain, topic, input)` → `{kind:'final', value, binding, cut}` or `{kind:'pending'}`, and `factStatus`. | Settlement and export only (§1 invariant 1). | — |
| **ML-DSA-65** | `signMLDSA65Sync`, `verifyMLDSA65Sync`, `mldsa65PublicKeyFromSeedSync` (`protocol/src/primitives.ts`), backed by the embedded `mldsa65.wasm`. | `@chronolog-ledger/core` re-exports the wasm module from the vendored `@chronolog/peer-session` package built at the pinned revision (`vendor/chronolog/`). Ledger tests sign with real ML-DSA-65 keys; only the Lean-parity golden vectors use a labelled SHA-256 double, because the Lean oracle has no ML-DSA. | vendored provenance and `mldsa65.wasm` digest; 120 signatures against the source module |
| **WASM instrumentation** | `instrumentWasmModule(bytes, {memoryMaxBytes, …})` adds fuel and depth globals and canonicalizes NaNs. There is no `forbidFloats`: it declares an unused `f32` and `f64` scratch local in every function and accepts float modules. | The ledger runs the pinned, uninstrumented `crl_interpreter.wasm` behind its own float gate until `CR-6` lands. | results byte for byte, fuel trap, divergence pinned |
| **zk** | One sequence verifier (`chronolog_zk_verify(receipt, journal)`), journal formats `chronolog-sequence-*/v1`, `chronolog-page-*/v1`, `chronolog-wasi-process-run/v2`. `packages/verify` has no `ProofBackend` interface yet. | Validity evidence names a backend registered in the main-native proof-backend registry, whose first entry is main's pinned verifier (§3 `CR-8`). | — |
| **Checkpoint** | `chronolog-log-checkpoint/v2`: a final fold through `throughMs`. | Readers that install one record `checkpoint-trusted` evidence (Spec 01). `chronolog-checkpoint/v3` is the redesigned successor (§3 `CR-3`). | — |

Not on main, and not to be reintroduced: `ApplicationSpace`, `LogApplicationSpace`, `NotaryCut` / `VerifiedNotaryCut`, `SettlementQC`, settlement RPCs, `WeightedBftCommittee`. Not on main yet, and kept in main-native form by owner decision: the interpreter registry, the proof-backend registry and the anchor finality certificate (§3). Legacy pieces still on main that `CR-1` deletes: `ApplicationSession`, `TopicKernel`, `SettlementAdmission`, `chronolog-cas-map/v1`, `consensus-driver.ts`, `protocols/` and `DomainSettlementTracker`.

### 2.5 The final-prefix lane (`'settled-sequence'`)

An economic domain folds the **final prefix** of its facts in authored order. A ledger replica also runs the same facts provisionally, so a user sees a transfer or escrow step immediately; the final fold confirms or refuses it later.

* **Policy.** The domain's genesis `settlement` names its signers: `notaryPolicy(key)`, a committee, owners and admins, or `'none'`. With `'none'` nothing becomes final, so no ledger settlement or certified export is possible; the domain is purely provisional.
* **Effective time.** Each transaction's effective time is its fact's signed `authorTime`. Anchor finality bounds it: a fact authored more than `slackMs` before the signers list it is refused as `late`, and one dated more than `maxFutureSkewMs` ahead is held. A time-bound predicate such as an escrow deadline is therefore exact on the authored clock, and the clock's honesty is bounded by `slackMs`. Contracts must choose their deadlines with that margin.
* **Batches.** Each advance of the final cut appends the facts between the previous and the new cut, in authored order. One shared statement fuel budget covers each advance. A batch has no separate height or time.
* **Authority.** Authority state is read at the fact's authored time from the authority domain, whose cut caps the application cut.

---

## 3. The Upstream Refactors (`CR-1` – `CR-8`) on Main

Verdicts follow Chronolog `docs/LEDGER_PORT.md`.

### CR-1 — One runtime: the log session and domain folds

* **Disposition:** delete `TopicKernel`, `SettlementAdmission`, `ApplicationSession`, `CasMap`, `consensus-driver.ts`, the `protocols/` Malachite/Raft crate and `DomainSettlementTracker` (owner question 1). ApplicationSpace is already gone (`9151d96b`); nothing replaces it, and `LogApplicationSpace` is refused. Callers use `LogSession` / `LogApplicationSession` directly.
* **Migration:** `cas-errors.ts` (`CasMissingNodeError`, `hydrateCasRead`) is split out of `cas-map.ts` first. `dst.ts`, the `pack` registry client and scaffold, and `examples/` move onto the log session. Consensus qualification (`browser-consensus`, `native-consensus-chaos`) moves to anchor finality (`log-chaos`, `AnchorFinality.tla`); no BFT engine is left to qualify.

### CR-2 — Domain = independent execution and commitment boundary

* **Port.** Each domain commits a canonical `DomainHeader` → `domainStateRoot` (Spec 02 §2.2). Mutating domain A never changes `domainStateRoot(B)`. Ledger domains store `LedgerTopicState` under `topicsRoot`. On main the header becomes the checkpoint's state commitment.
* Authority lives in the `authority` domain. Its final cut caps every application domain's cut, so authority state at an authored time is a function of the final authority prefix.

### CR-3 — `principalId`, one register, typed prolly links, checkpoint v3

* **Port:** `principalIdSync` (§2.2), typed CBOR `['cas', bstr(32)]` links in `prollyValueLinks`, and `ProllyMissingNodeError` (`kind: node | value`), which the fold maps to `FoldInterruptedError` `missing-content`.
* **Redesign:** one principal-keyed author register (not two). Raw keys stay in signed material, and epoch-scoped pseudonyms on hidden-sender domains are preserved.
* **Defer:** the hydrate-and-interrupt seam for persistent prolly heads, until a session keeps heads in prolly.
* **`chronolog-checkpoint/v3`, redesigned on anchors:**
  * The header is canonical CBOR and the claim signs `sha256(header bytes)`. Decoding is strict, and the base is reverified on reopen.
  * The header commits `domainStateRoot` and both frontier hashes.
  * `withdrawn` counts withdrawals at the cut.
  * A pruned history without an acceptable checkpoint fails closed with `HISTORY_UNAVAILABLE:<domain>`.
  * There is no `lastAuthorKey`, because anchor finality makes the final prefix immutable. The ledger dropped it from its own header too.

### CR-4 — Verified input and three frontiers

* **Refuse** `VerifiedNotaryCut`: there is no notary. The fold input is the final prefix up to an anchor cut (`VerifiedFinalPrefix`, Spec 02).
* **Defer** `VerifiedSettlementBatch` and its batch cursor until a producer exists (owner question 2). §2.5 defines the final-prefix lane that replaces it. The ledger's reference code still uses the batch adapter, and migrating it is open work.
* **Already on main:** the provisional overlay; `effectiveTimeMs = authorTime`.
* **Port, inside the checkpoint:** `InputFrontier` = `(logId, domain, final throughMs, fact count, rolling commitment over the final prefix's fact ids, authority cut)` and `ExecutionFrontier` = `(inputFrontierHash, domainStateRoot, fuel)`. Port the at-cut withdrawal count with a regression test.
* `DomainOrderingMode`: `'authored-crdt'` (collaborative domains, provisional and final) and `'settled-sequence'` (the final-prefix lane). `'causal-object'` stays reserved.

### CR-5 — Per-domain evidence, reduced

* **Redesign, reduced** (owner question 3). Chronolog exposes only the evidence it can source on main, as `view.evidenceForDomain(domain)`:
  * ordering: `provisional`, `final` through the anchor cut, or `refused`;
  * computation: `local-replay` or `checkpoint-trusted`;
  * availability: `history-complete` or `checkpoint`.
* It reports the same decisions as `factStatus`, `whenFinal`, `queryFinal` and `op.finalized()`, so it never becomes a second finality API. `basis.state` goes. The live view re-renders on evidence change.
* The portable `ClaimBundle` / `AcceptancePolicy` framework stays ledger-owned (Spec 01). It grows upstream only as the ledger consumes it.

### CR-6 — Float-free WASM and the extended Lean checker

* **Port `forbidFloats`:** validation and an instrumentation profile without float scratch locals, part of the instrumentation cache key. The parity suite pins the current divergence: main declares an unused `f32` and `f64` local in each of the 81 functions of `crl_interpreter.wasm`, and it accepts float modules.
* **Port, cut over:** extend `nanoda-lean4.wasm` to check the pinned semantic environment hash, exact required propositions chosen by the domain policy, and an axiom allowlist with types. Certificates become `chronolog-proof-cert/v2`, replacing v1, and the checker gets a reproducible build with a pinned digest. CRL AST quotation waits for the interpreter (owner question 4).
* **Keep, main-native (owner decision):** an interpreter registry in `DomainFoldEngine`, populated by static imports pinned by digest (workerd cannot re-hash a `WebAssembly.Module`). Its first entry is `crl_interpreter.wasm` (`CRL_INTERPRETER_SHA256`). A domain names its interpreter by digest, and the registry refuses unknown digests deterministically.

### CR-7 — Weighted committee as an anchor settlement policy

* **Redesign.** `committeePolicy` takes `{ key, weight }` signers. `decideDomain` accepts a fact once the weight of the signers listing it reaches `q`, and refuses it once the weight of vetoing signers exceeds `W − q`. Weights are positive u64, `W < 2^64`, and keys are distinct.
  * Choosing `q` with `2q > W + f`, where `f` is the tolerated faulty weight, keeps any two quorums overlapping in honest weight, so every replica decides the same.
  * `AnchorFinality.tla` gains weights (the `[4,1,1,1]` case) and mutations for a non-intersecting quorum and for counting vetoes by member.
* **Refuse:**
  * the binary CBOR `SettlementQC` (one preimage co-signed under a bitmap), because each committee signer signs its own hash-chained statement;
  * the `application/cbor` settlement RPC, because it is a parallel server path;
  * weighted Malachite and the tracker weights, because they have no consumer after `CR-1`.
* **Portable finality evidence: kept, main-native (owner decision).** The proof that a fact is final is the set of anchor statements that decide it under the domain's policy. Chronolog packages it as a canonical CBOR **anchor finality certificate**, `chronolog-anchor-cert/v1`, holding the policy roster hash and, for each deciding signer, its statement chain up to the deciding statement. Verification is pure: check every chain (`verifyAnchorChain`), recompute the decision with `decideDomain`'s rule, and compare. The ledger's offline reader (`packages/core/src/anchors.ts`) already checks the statements and chains; certificate decoding and the decision rule join it once the format lands upstream. Carol's offline check (Spec 06) consumes this certificate.
* **Ledger migration (open):** the ledger's `SettlementQC`, its committee demo and the settlement CBOR frames still implement the refused design. They move to anchor statements, and Carol's offline check (Spec 06) then verifies deciding anchors instead of a QC.

### CR-8 — A main-native proof-backend registry

* **Keep, main-native (owner decision).** `@chronolog/verify` gains a small registry of `ProofBackendDescriptor`s, each `(backendId, relationId, verifierDigest, imageDigest, soundnessModel)`. Its first and default entry is main's unified sequence verifier (`SEQUENCE_VERIFIER_CAS_REF`, its image ids and journal formats), so there is still one verifier implementation. A domain pins the descriptors it accepts. An unregistered or mismatched backend is refused deterministically, never trusted by name.
* The ledger runtime's `LedgerProofBackendRegistry` is the ledger-side mirror of that registry. When the upstream registry lands, it becomes a thin adapter over it, and the test-only reference step backend stays a labelled qualification double. Proof work continues; nothing is deleted as unused.

---

## 4. Downstream Impact on Main

| Refactor | Chronolog main | Tendriller | Ledger |
| :--- | :--- | :--- | :--- |
| CR-1 | Deletes the v2 stack listed above and ports `dst`, `pack` and examples. | No live `ApplicationSession` use. | None. |
| CR-2/3 | Hash domains, `principalIdSync`, `DomainHeader`, typed links, `ProllyMissingNodeError`, one principal register, checkpoint v3. | Pre-launch dev stores reseed onto checkpoint v3. | Already models `DomainHeader` and `principalId`. |
| CR-4/5 | Frontier hashes in the checkpoint; reduced per-domain evidence. | Views that read `basis.state` move to `evidenceForDomain`. | Replace `VerifiedNotaryCut` / `VerifiedSettlementBatch` with the final-prefix input (open). |
| CR-6 | `forbidFloats`; a static interpreter registry; `nanoda` v2 with a reproducible build. | None. | Keeps its own float gate until then; registers `crl_interpreter.wasm` by digest. |
| CR-7 | Weighted `committeePolicy` in `decideDomain`, plus TLA+. | A page may choose a committee instead of the host notary. | Migrate `SettlementQC` and the committee demo to anchors (open). |
| CR-8 | Main-native proof-backend registry, with the unified verifier as its first entry. | None. | Make `LedgerProofBackendRegistry` an adapter over it (open). |

---

## 5. Cutover Sequence

1. **Chronolog `feat/ledger-cr1-cr8`, rebuilt on main** (LEDGER_PORT order):
   1. canonical and prolly (hash domains, `principalId`, typed errors and links, `DomainHeader`);
   2. one principal-keyed register;
   3. `cas-errors.ts`;
   4. `CR-1` deletion and ports;
   5. checkpoint v3 with TLA+ and mutations;
   6. the weighted committee policy with TLA+ and mutations, and `chronolog-anchor-cert/v1`;
   7. reduced per-domain evidence;
   8. `forbidFloats` and the static interpreter registry;
   9. `chronolog-proof-cert/v2` and the proof-backend registry.
2. **Ledger, in step:**
   * re-pin `chronolog-main-parity.test.ts` to each Chronolog revision it adopts;
   * when `forbidFloats` lands, flip the pinned instrumentation divergence into an equality check;
   * when weighted committees land, add a parity check of `decideDomain` decisions against a ledger reader of deciding anchors;
   * replace the batch adapter with the final-prefix input and the `SettlementQC` with anchor evidence;
   * refresh `vendor/chronolog/` with the re-pin.
3. **Phases 3–7** proceed per [Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md), with Phase 4's fixed-committee demo rebased onto the weighted anchor policy.

---

## 6. Owner Decisions and Open Questions

Decided (2026-12-14): keep the proof-backend registry, the interpreter registry and an anchor finality certificate, each in main-native form (§3).

Open, from LEDGER_PORT:

1. Delete `DomainSettlementTracker`, `consensus-driver.ts`, the `protocols/` crate and their native tests with `CR-1`? Recommended: yes.
2. Is the ledger lane the final-prefix lane, opted into per domain with apps never waiting, rather than a sequencer-ordered lane with batch-atomic folding? Recommended, and assumed by §2.5: the final-prefix lane.
3. Port reduced per-domain evidence only, or the whole `ClaimBundle` / `AcceptancePolicy` framework? Recommended: reduced.
4. CRL AST quotation in the Lean checker now, or later? Recommended: later.
