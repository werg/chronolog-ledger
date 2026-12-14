# 06 — Composition Across Sovereign Authorities, The Sharpest Minimal Core & Authoritative Roadmap

**Status:** Active Foundational Specification (Working Draft — Pass 2, addressing all P0/P1/P2 findings from [2026-12-13-gpt-astra-6.3-review-pass2.md](../reviews/2026-12-13-gpt-astra-6.3-review-pass2.md))  
**Central Question:** *Under what conditions may one authority rely on another, what is the exact binary settlement QC transcript, what is the sound Minimal Core demonstration, and what is the authoritative Phase 0–7 roadmap + Phase 0 golden vector suite?*  
**Companion Specifications:** [`00-CHRONOLOG-REFACTORS.md`](00-CHRONOLOG-REFACTORS.md) · [`01-COMPUTATION-AND-EVIDENCE.md`](01-COMPUTATION-AND-EVIDENCE.md) · [`02-TEMPORAL-SEMANTICS.md`](02-TEMPORAL-SEMANTICS.md) · [`03-RESOURCES-AND-AUTHORITY.md`](03-RESOURCES-AND-AUTHORITY.md) · [`04-EXECUTABLE-TRANSITION-SEMANTICS.md`](04-EXECUTABLE-TRANSITION-SEMANTICS.md) · [`05-AUTHENTICATED-STATE-AND-WITNESSES.md`](05-AUTHENTICATED-STATE-AND-WITNESSES.md)  
**Upstream Foundations:** [SHARING.md](file:///home/werg/chronolog/docs/SHARING.md) · [FINALITY_DESIGN.md](file:///home/werg/chronolog/docs/FINALITY_DESIGN.md) · [proofs/sequence/README.md](file:///home/werg/chronolog/proofs/sequence/README.md) · [protocols/src/bft.rs](file:///home/werg/chronolog/protocols/src/bft.rs) · [packages/prolly/src/proof.ts](file:///home/werg/chronolog/packages/prolly/src/proof.ts) · [packages/peer-session/src/effect-release.ts](file:///home/werg/chronolog/packages/peer-session/src/effect-release.ts)

> **Sole Canonical Ownership ([Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):** This document is the **sole authoritative owner** of `BilateralAgreementCore`, `CertifiedExportCore`, `CertifiedExport`, the post-decision binary CBOR settlement QC transcript (`CommitSignable`, `ReadinessSignable`, `ExecutionSignable`, `SettlementQC`, `committeeConfigHash`), the Sharpest Minimal Core 6-step demonstration, the **authoritative Phase 0–7 roadmap** (resolving all cross-spec phase contradictions), the **18 Phase 0 golden conformance vectors (§5)**, and the canonical `/home/werg/chronolog-ledger` directory layout (§6).
>
> **Imported Canonical Schemas (Never Redefined Here):** `DomainHeader`, `InputFrontier`, `ExecutionFrontier`, `CertifiedFrontier`, `VerifiedDomainInput`, `VerifiedSettlementBatch`, `VerifiedAuthorityCut`, `BatchInterruptionCursor`, and `chronolog-checkpoint/v3` are imported verbatim from [Spec 02](02-TEMPORAL-SEMANTICS.md). `EscrowDatum`, `EscrowRedeemer`, `OutboxRecord`, `LedgerTopicState`, `VersionedObject`, `OwnershipGuard`, `IntentBody`, `TransitionIntent`, `MigrationDirective`, and the 6-stage pipeline are imported verbatim from [Spec 03](03-RESOURCES-AND-AUTHORITY.md). `ClaimBundle`, `VerifiedClaim`, `PolicyContext`, `AvailabilityClaim`, and `AcceptancePolicy` are imported verbatim from [Spec 01](01-COMPUTATION-AND-EVIDENCE.md). `CRL`, `crl-interpreter.wasm`, `nanoda-lean4.wasm`, `chronolog-proof-cert/v2`, and `escrow_v1` are imported verbatim from [Spec 04](04-EXECUTABLE-TRANSITION-SEMANTICS.md). `TransitionWitness` and `verifyStep` are imported verbatim from [Spec 05](05-AUTHENTICATED-STATE-AND-WITNESSES.md).
>
> **Codec & Freeze Discipline ([Spec 00 §2.2–§2.3](00-CHRONOLOG-REFACTORS.md)):** All canonical structures below use the **Strict Ledger CBOR** profile (`encodeLedgerCbor` / `decodeLedgerCbor`: RFC 8949 definite lengths, unique sorted keys, zero floats, `bstr(32)` digests, `U64` exact `bigint`, `U256` exact `bstr(32)` unsigned big-endian, typed `CasRef = ['cas', bstr(32)]`, `null` for empty Prolly roots) and the Normative Hash Preimage Registry. No wire tag freezes until independent Lean 4 and TypeScript reference evaluators pass all **18 Phase 0 golden conformance vectors (§5)**.

---

## 1. Composition Across Sovereign Authorities — The Narrow `CertifiedExport` Model

### 1.1 Why Narrow Certified Exports Beat General Foreign-State Interpretation

Chronolog's verified sharing architecture ([SHARING.md](file:///home/werg/chronolog/docs/SHARING.md)) establishes four enduring cross-log principles:

1. **Receiver-selected verification:** A consumer never trusts a publisher to compute a result; it verifies exact inputs, pinned code, or a qualified proof.
2. **Explicit coverage:** Every shared claim binds the exact authenticated cut over which it was derived, surfacing incomparable cuts as `reconciling` rather than picking a timestamp winner.
3. **Independent disclosure policy:** Source governance controls what is disclosed and to whom; target governance decides what rights—if any—those facts confer.
4. **Provisional vs. settled truth:** Computation correctness is orthogonal to whether unseen source facts may still arrive.

Extending verified sharing to economic ledgers exposes why **general foreign-state interpretation** (allowing arbitrary reducers in log `B` to synchronously read or interpret arbitrary state trees of log `A`) is the wrong abstraction:

| Failure Mode of General Foreign-State Interpretation | Resolution via Narrow `CertifiedExport` |
| :--- | :--- |
| **Execution-engine coupling:** Log `B` must host log `A`'s reducer runtime, fuel rules, and schema versions to interpret `A`'s state. | Log `B` verifies only a small, fixed-format `CertifiedExport`, an exact commitment opening chain (`DomainHeader` → `LedgerTopicState` → `ProllyProof`), and a `ClaimBundle`—zero foreign reducer execution. |
| **Witness & disclosure bloat:** Proving an arbitrary foreign query often discloses complete history or unrelated topics. | A source exports one narrow, self-contained statement with an exact `ProllyProof` over one `hash-keyed` table entry. |
| **Prefix-stability violation:** Ambient foreign observations mutate asynchronously after a consuming domain settles. | Closed settled domains admit exports solely as explicit authenticated input facts, keeping execution self-contained forever. |
| **Blurred authority:** Implicit foreign reads obscure whose governance, availability, or recovery rules the consumer just trusted. | Every relied-upon export is gated by an explicit destination `AcceptancePolicy` evaluated strictly under either closed on-log admission or local verification (§1.4). |

Representative narrow certified statements include:

* `escrow-funded` — *"Escrow object `E` was funded with exact `(resourceId, amount)` bound to `agreementDigest`."*
* `escrow-released` / `escrow-refunded` — *"Durable `OutboxRecord` committing settlement of escrow `E` to unencumbered `ownedByPrincipal(beneficiary)` at `settledHeight`."*
* `resource-locked` — *"Resource object `O` (version `v`, quantity `q` of `R`) was locked for destination `(targetLogId, targetDomainId)` under unlock policy `U` (`singleUse: true`)."*
* `transition-accepted` — *"Transition `txId` committed at `InputFrontier` height `h`, epoch `e`, producing canonical state record at `stateKey`."*

---

### 1.2 Canonical `CertifiedExport` Schema & Four Distinct Digests (`P0.12`)

To prevent digest conflation (`P0.12`), `CertifiedExport` separates **four distinct cryptographic identifiers** and authenticates the **complete `CertifiedExportCore`**—including `targetAudience`, `expiresAtMs`, and `singleUse`—inside the source domain's committed state record:

| Identifier | Exact Normative Formula ([Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)) | Meaning & Scope |
| :--- | :--- | :--- |
| **`documentDigest`** | Optional `bstr(32)` — SHA-256 of raw canonical external/collaborative document bytes | Identifies the underlying document content (e.g., `doc_v1`) independently of CAS links or export framing. |
| **`documentRef`** | Optional `CasRef = ['cas', bstr(32)]` (ASCII `cas:sha256-<64-hex>`) | Identifies the Chronolog CAS node (content + CAS links) storing the document for optional provenance retrieval. |
| **`payloadDigest`** | `SHA-256("chronolog-ledger/export-payload/v1" \|\| encodeLedgerCbor(payload))` | Commits strictly to the canonical Strict Ledger CBOR claim `payload` bytes. |
| **`exportId`** | `SHA-256("chronolog-ledger/export-core/v1" \|\| encodeLedgerCbor(CertifiedExportCore))` | Unique, complete export identity binding source, claim type, `payloadDigest`, `documentDigest`/`documentRef`, `targetAudience`, `expiresAtMs`, `stateKey`, and `singleUse`. |

```ts
export type Bytes32 = Uint8Array                  // CBOR bstr(32)
export type CasRef = readonly ['cas', Bytes32]    // Spec 00 §2.3 typed CAS reference
export type U64 = bigint                          // Exact unsigned 64-bit integer

export interface ExportAudience {
  readonly targetLogId: Bytes32 | null            // Required destination logId, or null for any log
  readonly targetDomainId: string | null          // Required destination domainId, or null for any domain
}

/**
 * Complete authenticated core of a narrow CertifiedExport (Strict Ledger CBOR).
 * Every field below enters `exportId` AND MUST be bound by the authenticated
 * source record opened at `stateKey` (preventing unsigned tampering with
 * audience, expiry, or single-use restrictions).
 */
export interface CertifiedExportCore {
  readonly format: 'chronolog-certified-export/v1' // working tag; frozen at Phase 0
  readonly sourceLogId: Bytes32                    // genesis or branch hash of source log
  readonly sourceDomainId: string                  // isolated domain within sourceLogId (CR-2)
  readonly sourceTopic: string                     // topic key inside DomainHeader.topicsRoot (e.g. 'ledger')
  readonly sourceTable: 'objects' | 'outbox'       // exact LedgerTopicState table opened by stateProof
  readonly claimType:
    | 'escrow-funded'
    | 'escrow-released'
    | 'escrow-refunded'
    | 'resource-locked'
    | 'transition-accepted'
    | (string & {})                                // namespaced custom claim URI
  readonly documentDigest: Bytes32 | null          // optional raw canonical document digest
  readonly documentRef: CasRef | null              // optional CAS node reference for document provenance
  readonly payloadDigest: Bytes32                  // SHA-256("chronolog-ledger/export-payload/v1" || encodeLedgerCbor(payload))
  readonly targetAudience: ExportAudience | null   // optional recipient binding (SHARING.md)
  readonly expiresAtMs: U64 | null                 // optional expiry compared strictly against committed effectiveTimeMs
  readonly stateKey: Uint8Array                    // exact unhashed @chronolog/prolly key opened in sourceTable
  readonly singleUse: boolean                      // true for single-use exported economic rights (requires destination consumed marker)
}

/**
 * Complete cryptographic commitment opening chain from ExecutionFrontier.domainStateRoot
 * down to the exact canonical VersionedObject or OutboxRecord binding `exportId`.
 */
export interface ExportCommitmentOpening {
  /** Full 9-element DomainHeader (Spec 02 §2.3) hashing to ExecutionFrontier.domainStateRoot. */
  readonly domainHeader: DomainHeader
  /** Inclusion proof opening `core.sourceTopic -> ledgerTopicDigest` inside `domainHeader.topicsRoot`. */
  readonly topicProof: ProllyProof
  /** Full 7-element LedgerTopicState (Spec 03 §1.3) hashing to `ledgerTopicDigest`. */
  readonly ledgerTopicState: LedgerTopicState
  /** Inclusion proof (kind === 'inclusion' for positive claims) opening `core.stateKey` inside objectsRoot or outboxRoot. */
  readonly stateProof: ProllyProof
}

export interface CertifiedExport {
  readonly core: CertifiedExportCore
  /** SHA-256("chronolog-ledger/export-core/v1" || encodeLedgerCbor(core)). */
  readonly exportId: Bytes32
  /** Optional inline Strict Ledger CBOR payload (<= 16 KiB) matching `core.payloadDigest`. */
  readonly payload: Uint8Array | null
  /** Complete authenticated opening chain from ExecutionFrontier.domainStateRoot to the canonical source record. */
  readonly opening: ExportCommitmentOpening
  /** Portable Spec 01 ClaimBundle authenticating source InputFrontier + ExecutionFrontier (never process-local observations). */
  readonly claimBundle: ClaimBundle
}
```

---

### 1.3 Complete Authenticated Commitment Opening Chain & Exact `verifyProllyProof` Contract (`P0.12`)

Upstream [`verifyProllyProof`](file:///home/werg/chronolog/packages/prolly/src/proof.ts#L543-L547) has the exact parameter order **`verifyProllyProof(expectedTableRoot, proof, options)`** (root hash first, proof second, options third — **never** `(proof, root)`), and operates on a single `@chronolog/prolly` table root rather than an aggregate `domainStateRoot` (nor does `ClaimSubject` directly carry `domainStateRoot`).

Every positive `CertifiedExport` MUST verify the **complete five-level commitment opening chain**:

```text
1. Authenticated ExecutionFrontier (verified from ClaimBundle -> VerifiedClaim)
       │  check: executionFrontier.domainStateRoot === hashDomain('domainHeader', encodeLedgerCbor(opening.domainHeader))
       │  check: opening.domainHeader.logId === core.sourceLogId && opening.domainHeader.domainId === core.sourceDomainId
       ▼
2. DomainHeader.topicsRoot (Spec 02 §2.3)
       │  call: verifyProllyProof(hex32(opening.domainHeader.topicsRoot), opening.topicProof, {
       │          expectedKeyMode: 'hash-keyed',
       │          expectedDomain: 'domain/topics/v1',
       │          expectedKey: utf8(core.sourceTopic),
       │        })
       │  check: opening.topicProof.kind === 'inclusion'
       │  decode: topicCommitment = decodeLedgerCbor(opening.topicProof.valueBytes)
       ▼
3. LedgerTopicState (Spec 03 §1.3: [objectsRoot, consumedRoot, resourceDefinitionsRoot, supplyRoot, allowancesRoot, mintedNftsRoot, outboxRoot])
       │  check: hashDomain('ledgerTopic', encodeLedgerCbor(opening.ledgerTopicState)) === topicCommitment
       │  select: expectedTableRoot = (core.sourceTable === 'objects')
       │            ? opening.ledgerTopicState.objectsRoot
       │            : opening.ledgerTopicState.outboxRoot
       │  check: expectedTableRoot !== null (canonical empty root cannot open a positive claim)
       ▼
4. Exact Table ProllyProof (`objectsRoot` or `outboxRoot`)
       │  expectedProllyDomain = (core.sourceTable === 'objects') ? 'ledger/objects/v1' : 'ledger/outbox/v1'
       │  call: verifyProllyProof(hex32(expectedTableRoot), opening.stateProof, {
       │          expectedKeyMode: 'hash-keyed',
       │          expectedDomain: expectedProllyDomain,
       │          expectedKey: core.stateKey,
       │        })
       │  check: opening.stateProof.kind === 'inclusion'  // absence proofs MUST be rejected for positive claims!
       ▼
5. Exact Decoded Canonical Value (`VersionedObject` or `OutboxRecord`)
       │  decode: record = decodeLedgerCbor(opening.stateProof.valueBytes)
       │  check: canonical round-trip equality & schema conformance (Spec 03 §1.3 / §1.4)
       │  check: record cryptographically binds `exportId` (i.e. commits `core.claimType`, `core.payloadDigest`,
       │         `core.documentDigest`, `core.documentRef`, `core.targetAudience`, `core.expiresAtMs`, `core.singleUse`)
```

#### Deterministic Verification Procedure (`verifyCertifiedExport`)

Given `(exportObj, destinationPolicy, evaluationEnv)`:

1. **Canonical & core integrity checks:** Validate Strict Ledger CBOR (definite lengths, unique sorted keys, zero floats, bounded depth/bytes), recompute `exportId = SHA-256("chronolog-ledger/export-core/v1" || encodeLedgerCbor(core))`, and if `payload !== null` verify `SHA-256("chronolog-ledger/export-payload/v1" || payload) === core.payloadDigest`. Reject mismatches with `export:invalid_core_hash` or `export:invalid_payload_hash`.
2. **Audience & expiry checks:**
   * If `core.targetAudience !== null`, enforce exact match against destination `targetLogId` (if non-null) and `targetDomainId` (if non-null); reject otherwise with `export:audience_mismatch`.
   * If `core.expiresAtMs !== null`, compare strictly against `evaluationEnv.referenceTimeMs` (which MUST be committed batch `effectiveTimeMs` in closed on-log admission, and `policyCtx.verifierClock` in local verification); reject if `referenceTimeMs >= core.expiresAtMs` (`export:expired`).
3. **Portable `ClaimBundle` verification (`Spec 01`):** Independently verify `exportObj.claimBundle` against pinned trust anchors (checking exact `sourceLogId`, `sourceDomainId`, `InputFrontier`, `ExecutionFrontier`, and cryptographic artifacts such as replay closure, `ExecutionQC`, or `ProofBackend` receipt). Reject invalid evidence with `export:invalid_claim_bundle`.
4. **Complete five-level commitment opening:** Execute steps 1–5 above, calling `verifyProllyProof(expectedTableRoot, proof, options)` in exact upstream argument order, requiring `proof.kind === 'inclusion'` for positive claims, verifying exact `stateKey`, and confirming that the decoded canonical `VersionedObject` or `OutboxRecord` binds `exportId` (all fields of `CertifiedExportCore`). Reject failures with `export:bad_opening_chain`, `export:bad_prolly_proof`, `export:wrong_proof_kind`, or `export:core_binding_mismatch`.
5. **Destination `AcceptancePolicy` gate:** Evaluate `destinationPolicy` over the verified claim under the strict environment discipline in §1.4; reject policy mismatches with `export:policy_rejected`.
6. **Fault vs. Rejection discipline:** Missing optional CAS payload/document bytes or unconfigured local verifier assets raise `FoldInterruptedError` / `HostFaultError` (never deterministic rejections). Cryptographic, structural, opening, expiry, audience, consumption, or policy failures return deterministic rejection codes.

---

### 1.4 Consumed-Export Markers & Closed On-Log Admission vs. Local Verification (`P0.11`, `P0.12`)

#### Consumed-Export Marker for Single-Use Exported Economic Rights (`P0.12`)

Whenever a `CertifiedExport` represents a single-use exported economic right (`core.singleUse === true` — such as claiming locked resources, redeeming a cross-domain voucher, or finalizing a one-time foreign claim), verifying `exportObj` alone does **not** prevent replay in the destination domain. Therefore:

1. The destination domain maintains a dedicated `hash-keyed` `@chronolog/prolly` table **`consumedExportsRoot`** (committed inside the destination domain's state and preserved across Authorized Migrations in `MigrationDirective.carriedState.carriedConsumedExportsRoot`, [Spec 03 §4.3](03-RESOURCES-AND-AUTHORITY.md)).
2. During Stage 2 / Stage 5 admission of a `TransitionIntent` exercising a `singleUse: true` export:
   * The kernel checks that `exportId` is **absent** from `consumedExportsRoot` (if already present, reject deterministically with `export:already_consumed`);
   * The kernel enforces that no `TransitionIntent` references the same `singleUse` `exportId` twice (`export:duplicate_in_tx`);
   * Upon Stage 6 atomic commit, the kernel inserts `exportId -> { consumedTxId, settledHeight, sourceLogId, sourceDomainId }` into `consumedExportsRoot`.
3. Multi-use informational exports (`core.singleUse === false`, e.g., an immutable reference rate or verified document anchor) do not record consumption markers unless explicitly requested by the destination predicate.

#### Strict Separation of Two Verification Environments (`P0.11`, `P0.12`)

Consistent with [Spec 01](01-COMPUTATION-AND-EVIDENCE.md) and [FINALITY_DESIGN.md](file:///home/werg/chronolog/docs/FINALITY_DESIGN.md#L93-L115), `verifyCertifiedExport` operates under **two strictly disjoint evaluation environments** that MUST NEVER be mixed:

| Property | Closed On-Log Admission (`closedEnvironment: true`) | Local Verification (`createLiveView` / Offline Verifier) |
| :--- | :--- | :--- |
| **Where it runs** | Inside `DomainFoldEngine` / 6-stage ledger pipeline when folding a `VerifiedSettlementBatch` (`TransitionIntent` carries explicit `CertifiedExport` bytes). | Locally on a user device, workspace UI, fulfillment sink, or Carol's standalone offline verifier. |
| **Permitted inputs** | **ONLY:** (1) signed `CertifiedExport` + `ClaimBundle` bytes settled in the batch, (2) pinned destination `AcceptancePolicy` & source trust anchors from the consuming domain's verified `authorityCut` (`authorityHeight`, `authorityRoot`), (3) committed `batch.effectiveTimeMs` and settled `height`, and (4) deterministic `SovereignFuelMeter` + verifier config. | `VerifiedClaim` + `PolicyContext` (`expectedSubject`, `trustAnchors`, optional `verifierClock`), local `AvailabilityClaim` (`history-complete`, `continuation-complete`, `claim-witness-complete`, `externally-retained`), freshness windows, and local read barriers. |
| **Forbidden inputs** | `Date.now()` / `observedAtVerifierMs`, ambient network queries, `ctx.observe()`, local CAS cache presence heuristics, local dispatch state, or unpinned runtime registries. | May inspect local caches/clocks, but MUST NEVER persist a local cached snapshot as a verified handle or feed local observations back into closed settled execution. |
| **Long-term replay property** | Exact `CertifiedExport` bytes stay in the consuming domain's CAS closure; cold replay years later yields the **bit-identical** `ExecutionFrontier` with zero network access to the source log (`stability: 'prefix'`). | Re-evaluates honestly as local clocks, availability, or trust anchors evolve. |

---

### 1.5 Taxonomy of Cross-Authority Trust Relationships

Shared codecs (`CertifiedExport`, `@chronolog/prolly`, `ClaimBundle`) do **not** collapse distinct trust architectures into one model. Every cross-authority integration MUST explicitly classify which relationship applies across the four independent boundaries (Governance, Execution, Agreement, Disclosure):

| Relationship | Ultimate Settlement Authority | Governance / Execution / Agreement / Disclosure | Data Availability Obligation | Economic Recognition & Recovery |
| :--- | :--- | :--- | :--- | :--- |
| **Sovereign Peer** | The peer's own accepted governance & consensus contract. | All 4 boundaries independent of the consumer. | Consumer needs the `CertifiedExport` bytes + verified execution evidence; source history retention is source's responsibility. | Consumer accepts peer claims strictly via destination `AcceptancePolicy`; single-use rights require destination `consumedExportsRoot` markers. |
| **Rollup** *(Phase 7)* | **Parent-enforced** transition validity, ordering, and settlement rules. | Child governance/execution constrained by parent verifier; parent enforces agreement & exit. | Complete child batch data published on parent (full public reconstruction). | Publishing a checkpoint to a parent creates only an *anchor*; rollup status requires parent-enforced validity/dispute & unilateral exit. |
| **Validium** *(Phase 7)* | Parent-enforced transition validity + **external DA** assumptions. | Parent enforces validity proofs; DA & disclosure stay off-parent. | External DA committee or local possession; users cannot exit if DA fails. | Explicitly carries external DA dependency in `AvailabilityClaim` (`externally-retained`); weaker exit guarantee than a rollup. |
| **Private Side Log** | The side log's encrypted authority & key-group consensus model. | Strict confidentiality boundary (`privateLog` / encrypted key-group domains). | Encrypted group members retain private history; public peers see only disclosed exports. | Interacts with public domains via selective-disclosure `CertifiedExport`s or pre-funded `EscrowAllowance`s; never leaks private history. |
| **Application / Audit Fork** | Independent successor genesis governance (unrestricted child rewrite per `FORKS.md`). | Shared authenticated ancestry up to fork cut; divergent governance & execution afterward. | Fork origin pins exact source history manifest. | **No automatic economic recognition.** Reproducing a balance sheet in a fork never duplicates externally redeemable claims ([Spec 03 §4.4](03-RESOURCES-AND-AUTHORITY.md)). |
| **Recognized Economic Authority** | Designated issuance / redemption / migration authority pinned in resource policy ([Spec 03 §4.2](03-RESOURCES-AND-AUTHORITY.md)). | Explicit separation of `ResourceId`, `IssuanceAuthority`, `RedemptionAuthority`, and `RecognizedSettlementHistory`. | Must retain verifiable lineage back to recognized issuance or authorized migration. | Economic authority moves across logs/forks **only** via an explicit `MigrationDirective` preserving consumed-claim, redemption, and obligation continuity ([Spec 03 §4.3](03-RESOURCES-AND-AUTHORITY.md)). |
| **Replica** | Same `logId`, same pinned rules, same settlement contract. | Identical across all 4 boundaries. | Local full (`history-complete`) or checkpoint-tailed (`continuation-complete`) copy of the same domain. | Not cross-authority composition; independent verification of the exact same authority. |

---

## 2. Fixed-Committee ML-DSA-65 Settlement, Binary CBOR QC Transcript & Weighted BFT (`CR-7`, `P0.18`)

### 2.1 Three Separate Wire Layers & Narrow `CR-7` Scope (`§3.3`, `P0.18`)

Upstream Chronolog currently has **three distinct serialization layers** that MUST NOT be conflated:

1. **Kernel settlement statement bodies ([`codec.ts:625–674`](file:///home/werg/chronolog/packages/kernel/src/codec.ts#L625-L674)):** Already encoded in canonical binary CBOR.
2. **Generic page-log HTTP/WS RPC & persistence ([`log-wire.ts:1–51`](file:///home/werg/chronolog/packages/peer-session/src/log-wire.ts#L1-L51)):** Uses tagged base64 JSON with repeated-byte deduplication—which Tendriller relies on for string equality (`encodeLogWire(a) !== encodeLogWire(b)` at `T/server/src/notary-log.ts:470`), text WebSocket frames, persisted identities, and `log-service-runtime.ts:747,1901` authority root hashing.
3. **Legacy consensus driver settlement messages ([`consensus-driver.ts:405–456`](file:///home/werg/chronolog/packages/peer-session/src/consensus-driver.ts#L405-L456)):** JSON-oriented settlement messages.

**`CR-7` Narrow Cutover Rule (`§3.3`):**
* **Keep `encodeLogWire` JSON intact** for ordinary page-log HTTP/WS RPCs and persisted records—zero breakage to Tendriller's `notary-log.ts`, `log-service.ts`, `log-page.mjs`, or `log-forks.mjs`.
* Introduce a **dedicated binary CBOR settlement RPC / attachment** (`Content-Type: application/cbor` HTTP endpoint + binary WebSocket sub-frame) used exclusively for settlement statements, post-decision commit/readiness/execution QCs (`SettlementQC`), and `CertifiedExport` bundles.

---

### 2.2 Post-Decision Settlement Signature Profile & Non-Circular `SettlementQC` (`P0.18`)

#### Eliminating Participation Bitmap Circularity

A validator MUST know the exact settlement statement bytes (`statementHash`) *before* signing; the actual subset of validators whose signatures form the quorum is known only *after* votes are collected. Embedding a height's own participation bitmap inside its signed settlement statement body is therefore circular (`P0.18`).

**Normative Rule:**
* The **`signerBitmap` lives strictly inside `SettlementQC`** (never inside the signed settlement statement body). `statementHash` and `InputFrontier` are completely independent of which valid quorum subset signed them.
* When Phase 6 economic consensus later requires on-log participation accounting for validator rewards or liveness tracking, height `h`'s settlement statement MAY commit an explicit **`prevHeightParticipation`** record referencing height **`h - 1`**'s already-collected QC bitmap—never height `h`'s own bitmap.

#### Separation of Internal Malachite Precommits vs. Portable Post-Decision `SettlementQC`

Internal Malachite Tendermint precommits ([`protocols/src/bft.rs`](file:///home/werg/chronolog/protocols/src/bft.rs)) operate on round-indexed consensus protocol wire messages during BFT agreement. For portable, round-independent verification across light clients, checkpoints, and `CertifiedExport`s, `CR-7` retains and formalizes a **separate post-decision settlement signature profile** (generalizing [`consensus-driver.ts:405–456, 569–600`](file:///home/werg/chronolog/packages/peer-session/src/consensus-driver.ts#L405-L456)).

#### Canonical Committee Configuration Hash (`committeeConfigHash`)

Every epoch fixes an immutable, strictly sorted committee roster:

```ts
export interface CommitteeMember {
  readonly principalId: Bytes32     // SHA-256("chronolog/principal/v1" || pubKey) — strictly sorted ascending, unique
  readonly pubKey: Uint8Array       // Exact ML-DSA-65 public key: bstr(1952)
  readonly weight: U64              // Strictly > 0n (defaults to 1n per member in equal-weight Phases 0–4)
}

export interface CommitteeConfig {
  readonly members: readonly CommitteeMember[] // Non-empty, strictly sorted by principalId, unique
}
```

```text
committeeConfigHash = SHA-256("chronolog-ledger/committee/v1" || encodeLedgerCbor(committeeConfig))
```

#### Exact Preimages for All Three Post-Decision QC Types ([Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md))

Every signature in a `SettlementQC` is an ML-DSA-65 (FIPS 204) signature verified via upstream `verifyMLDSA65Sync` over the exact 32-byte preimage below:

1. **Commit QC (`qcKind: 'commit'`) — Authenticates `InputFrontier` (Settled Batch Order, Zero Execution Claim):**
   ```ts
   export interface CommitSignable {
     readonly logId: Bytes32
     readonly domainId: string
     readonly contractHash: Bytes32
     readonly committeeConfigHash: Bytes32
     readonly epoch: U64
     readonly height: U64
     readonly statementHash: Bytes32
     readonly inputFrontierHash: Bytes32       // hashDomain('inputFrontier', encodeLedgerCbor(inputFrontier))
     readonly predecessorHash: Bytes32 | null
   }
   ```
   ```text
   settlementCommitPreimage = SHA-256("chronolog-ledger/qc-commit/v1" || encodeLedgerCbor(CommitSignable))
   ```

2. **Successor Readiness QC (`qcKind: 'readiness'`) — Authenticates Scheduled Epoch Rollover / Fenced Handoff Activation:**
   ```ts
   export interface ReadinessSignable {
     readonly logId: Bytes32
     readonly domainId: string
     readonly predecessorContractHash: Bytes32
     readonly successorContractHash: Bytes32
     readonly successorCommitteeConfigHash: Bytes32
     readonly successorEpoch: U64
     readonly activationHeight: U64
     readonly transitionStatementHash: Bytes32
   }
   ```
   ```text
   settlementReadinessPreimage = SHA-256("chronolog-ledger/qc-readiness/v1" || encodeLedgerCbor(ReadinessSignable))
   ```

3. **Execution Attestation QC (`qcKind: 'execution'`) — Authenticates Committee-Signed `ExecutionFrontier` (`atInputHeight <= signedAtHeight`):**
   ```ts
   export interface ExecutionSignable {
     readonly logId: Bytes32
     readonly domainId: string
     readonly contractHash: Bytes32
     readonly committeeConfigHash: Bytes32
     readonly epoch: U64
     readonly atInputHeight: U64               // Height of executedInputFrontier being attested
     readonly signedAtHeight: U64              // Consensus height at which attestation is signed (>= atInputHeight)
     readonly executedInputFrontierHash: Bytes32 // Exact hash of executedInputFrontier (Spec 02 §2.4)
     readonly executionFrontierHash: Bytes32   // hashDomain('executionFrontier', encodeLedgerCbor(executionFrontier))
     readonly domainStateRoot: Bytes32         // executionFrontier.domainStateRoot
   }
   ```
   ```text
   executionAttestationPreimage = SHA-256("chronolog-ledger/qc-exec/v1" || encodeLedgerCbor(ExecutionSignable))
   ```

#### Canonical `SettlementQC` Structure & Verification Rules

```ts
export interface SettlementQC {
  readonly format: 'chronolog-settlement-qc/v1' // working tag; frozen at Phase 0
  readonly qcKind: 'commit' | 'readiness' | 'execution'
  readonly committeeConfigHash: Bytes32         // MUST equal expected epoch committeeConfigHash
  /**
   * Compact participation bitmap (LSB-first): member i occupies byte (i >> 3), bit (i & 7).
   * Exact byte length: Math.ceil(committee.members.length / 8).
   * All trailing unused high bits (>= committee.members.length) MUST be 0.
   */
  readonly signerBitmap: Uint8Array
  /**
   * Raw ML-DSA-65 signatures (each exact bstr(3309)), ordered strictly by ascending
   * sorted member index `i` for every set bit in `signerBitmap`.
   * Exact length MUST equal popcount(signerBitmap).
   */
  readonly signatures: readonly Uint8Array[]
}
```

**Normative `verifySettlementQC(signable, qc, expectedCommittee, expectedContext)` Checks:**

1. **Context binding:** Confirm `signable.logId`, `signable.domainId`, `signable.contractHash` (or `successorContractHash`), `signable.epoch` (or `successorEpoch`), and `signable.height` match `expectedContext`, and `qc.committeeConfigHash === signable.committeeConfigHash === hash(expectedCommittee)`.
2. **Bitmap well-formedness:** Confirm `qc.signerBitmap.length === Math.ceil(n / 8)` where `n = expectedCommittee.members.length > 0`. Confirm every pad bit `j >= n` in the final byte is `0` (reject non-zero padding with `qc:nonzero_bitmap_padding`).
3. **Exact signature count & length:** Extract ascending sorted indices `I = [i_0 < i_1 < ... < i_{k-1}]` of set bits in `qc.signerBitmap`. Confirm `qc.signatures.length === I.length` (`qc:sig_count_mismatch`) and every `qc.signatures[m].length === 3309` (`qc:invalid_sig_length`).
4. **Exact `u128` weighted BFT threshold arithmetic (zero floating point, zero overflow):**
   ```text
   totalWeight  = Σ_{i = 0 .. n-1} u128(committee.members[i].weight)
   signedWeight = Σ_{i ∈ I}        u128(committee.members[i].weight)
   require: signedWeight * 3n > totalWeight * 2n
   ```
   Reject insufficient weight with `qc:insufficient_weight`. *(Note: honest-observation round-skipping inside Malachite uses strictly `signedWeight * 3n > totalWeight`, kept disjoint from commit/readiness/execution QCs.)*
5. **Cryptographic verification:** Compute the exact 32-byte preimage for `qc.qcKind` (`settlementCommitPreimage`, `settlementReadinessPreimage`, or `executionAttestationPreimage`) and verify every `(expectedCommittee.members[I[m]].pubKey, preimage, qc.signatures[m])` with `verifyMLDSA65Sync`. Reject any failure with `qc:invalid_signature`.

#### Explicit Reconfiguration, Crash Recovery & Dispatch-Independent Prefix Protection (`P0.17`)

1. **Scheduled Epoch Rollover:** Transition statement embeds the complete successor `SettlementContract` (including `successorCommitteeConfigHash`). Activation requires **both** a valid `commit` QC from the outgoing committee AND a valid `readiness` QC from the successor committee over the exact same `transitionStatementHash`.
2. **Crash & State-Transfer Recovery:** Restarting validators recover from durable `BftDecisionAnchor` certificates (original signed proposal + `> 2/3` weighted precommits, never a bare `decided` boolean) and `chronolog-checkpoint/v3` domain checkpoints ([Spec 02 §5.3](02-TEMPORAL-SEMANTICS.md)).
3. **Protected Economic Prefixes & Dispatch Independence (`P0.17`, importing [Spec 02 §5.1](02-TEMPORAL-SEMANTICS.md)):**
   * Economic resource domains MUST set `prefixProtection: 'all-certified-prefixes'` globally in contract policy, which **protects every certified settlement prefix** and **excludes timed standby takeovers entirely**.
   * A recovery transition on a protected economic domain requires a unique authenticated fenced handoff (`handoffFenceQc`) extending the protected prefix and fencing the outgoing authority; if that safety condition cannot be established, the domain halts or requires an explicit economic `MigrationDirective` ([Spec 03 §4.3](03-RESOURCES-AND-AUTHORITY.md)).
   * Local effect-dispatch state (`markIrreversibleEffectReleased` retired from consensus takeover validity) NEVER enters `DomainSettlementTracker` validity checks.

---

### 2.3 Weighted BFT Upstream Scope, Mandatory `[4, 1, 1, 1]` Test Vector & Raft CFT Separation (`P0.18`)

Supporting arbitrary `u64` validator weights in `CR-7` requires coordinated updates across five upstream locations (where unit weights and signer-count comparisons are currently hardcoded):

* [`protocols/src/bft.rs`](file:///home/werg/chronolog/protocols/src/bft.rs#L162-L164) (`162–164`, `255–257`, `325–335`: allow `u64` voting power `> 0`, replace exact precommit count checks and quorum-count truncation with cumulative `u128` weight accounting);
* [`protocols/src/bft_wire.rs`](file:///home/werg/chronolog/protocols/src/bft_wire.rs#L349-L372) (serialize and return real `u64` validator weights and `totalWeight`, not hardcoded `1` and member count);
* [`packages/peer-session/src/consensus-driver.ts`](file:///home/werg/chronolog/packages/peer-session/src/consensus-driver.ts#L448-L511) (replace share-count comparisons with `u128` weight threshold checks over `SettlementQC`);
* [`packages/kernel/src/consensus-state.ts`](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts#L578-L581) (replace signer-count checks with weighted `verifySettlementQC` verification);
* Durable `BftDecisionAnchor` serialization and crash-recovery validation (persisting weighted committee config + bitmap).

#### Mandatory Asymmetric Weighted BFT Conformance Vector (`[4, 1, 1, 1]`)

Every `BftHost`, `DomainSettlementTracker`, and `verifySettlementQC` implementation MUST pass the following asymmetric committee vector before closing `CR-7` / Phase 4:

| Committee Weights | `totalWeight` | Strict BFT Quorum (`3 * w > 2 * 7 = 14`) | Signer Subset | `signedWeight` | `3 * signedWeight > 14`? | Mandatory Result |
| :--- | ---: | ---: | :--- | ---: | :--- | :--- |
| `[4n, 1n, 1n, 1n]` | `7n` | `>= 5n` | Three `1`-weight validators (`{1, 2, 3}`) | `3n` | `9 > 14` (false) | **MUST REJECT (`qc:insufficient_weight`)** |
| `[4n, 1n, 1n, 1n]` | `7n` | `>= 5n` | Single `4`-weight validator (`{0}`) | `4n` | `12 > 14` (false) | **MUST REJECT (`qc:insufficient_weight`)** |
| `[4n, 1n, 1n, 1n]` | `7n` | `>= 5n` | One `4`-weight + one `1`-weight (`{0, 1}`) | `5n` | `15 > 14` (true) | **MUST ACCEPT** |
| `[4n, 1n, 1n, 1n]` | `7n` | `>= 5n` | Same `{0, 1}` with non-zero bitmap pad bit (`0x13`) | `5n` | — | **MUST REJECT (`qc:nonzero_bitmap_padding`)** |

#### Explicit Separation of Raft CFT (`P0.18`)

**Raft remains ordinary majority-by-member CFT (`2 * count > n`)**—never "weighted Raft". Parameterizing `Malachite` BFT with `u64` validator weights does **not** extend to `raft-rs`; any future weighted CFT mode would require its own separate protocol specification, leader-election/log-commit proof, and qualification suite.

---

### 2.4 Raw Signature-Byte Arithmetic vs. Measured Transport Frames & Deferred Proof Compression (`CR-8`, `§3.4`)

#### Signature-Byte Arithmetic Only (Not Complete Transport Frame Measurements)

Each raw ML-DSA-65 (FIPS 204) signature is **3,309 bytes** (`3,312` bytes as a CBOR `bstr` with a 3-byte length header). Because `SettlementQC` uses a `signerBitmap` rather than repeating 1,952-byte public keys, the **raw signature-payload arithmetic** for an equal-weight quorum of $k = \lfloor 2n/3 \rfloor + 1$ signers is strictly $3{,}312 \times k + \lceil n/8 \rceil$ bytes:

| Validators (`n`) | Faults (`f`) | Equal-Weight Quorum (`k`) | Raw Binary CBOR Sig Bytes Only (`k * 3,312 + ⌈n/8⌉`) | Dual Rollover Raw Sig Bytes Only (`2 * k * 3,312`) | Notes on Full Transport Frames |
| ---: | ---: | ---: | ---: | ---: | :--- |
| **4** *(Minimal Core)* | 1 | 3 | 9,937 B (~9.7 KiB) | 19,874 B (~19.4 KiB) | Complete wire frames additionally include statement headers, batch facts, frontier hashes, committee anchors, and HTTP/WS framing — **to be measured in Phase 4**. |
| **7** *(Phase 4)* | 2 | 5 | 16,561 B (~16.2 KiB) | 33,122 B (~32.3 KiB) | Same; Phase 4 benchmark records actual end-to-end bytes. |
| **13** *(Phase 4)* | 4 | 9 | 29,810 B (~29.1 KiB) | 59,620 B (~58.2 KiB) | Same; Phase 4 benchmark records actual end-to-end bytes. |
| 16 | 5 | 11 | 36,434 B (~35.6 KiB) | 72,868 B (~71.2 KiB) | Same. |
| 64 | 21 | 43 | 142,424 B (~139.1 KiB) | 284,848 B (~278.2 KiB) | Same. |
| 128 | 42 | 86 | 284,848 B (~278.2 KiB) | 569,696 B (~556.3 KiB) | Same. |
| 256 | 85 | 171 | 566,384 B (~553.1 KiB) | 1,132,768 B (~1,106.2 KiB) | Fits under Chronolog's 2 MiB message budget (unlike legacy hex-JSON ~2.3 MB from Pass-1 §17, which measured hex-JSON rather than active `log-wire.ts` base64 JSON). |

*Do NOT treat the raw signature-byte arithmetic above as measured end-to-end transport sizes.* **Phase 4 Benchmark Requirement:** Before closing Phase 4, the benchmark harness MUST measure complete end-to-end transport frames (statement + receipt delta + `SettlementQC` + HTTP/WS framing), ML-DSA-65 QC verification CPU time on Node.js, Chromium, and `workerd`, storage amplification over 10,000 settled heights, and full epoch-reconfiguration + crash-recovery traffic.

#### Explicit Post-Quantum Posture & Small `CR-8` `ProofBackend` Interface (`§3.4`)

| Role | Phases 0–4 Baseline | Phase 5+ Evolution Path |
| :--- | :--- | :--- |
| Long-lived identities & authority | ML-DSA-65 (FIPS 204), compact 32-byte `principalId` registers (`CR-3`) | Retained as root identity baseline |
| User `TransitionIntent` auth | Raw ML-DSA-65 | Retained; optional client-side ZK in Phase 5+ |
| Validator consensus voting | Raw ML-DSA-65 in binary CBOR `SettlementQC` (`CR-7`) | Raw votes per height + optional periodic compressed checkpoints |
| Checkpoint & export certification | Replay closure, `chronolog-checkpoint/v3`, or `ExecutionQC` + `@chronolog/prolly` opening | Optional transparent PQ validity proof via `ProofBackend` (`CR-8`) |
| Confidentiality / private domains | ML-KEM-768 (FIPS 203) + `hkdf-aes-256-gcm` (Key-Tagged TreeKEM) | Retained |
| Proof-system commitments | **Not on value-bearing critical path** (small interface reserved in `PR-B`) | Pluggable `ProofBackend` qualified in Phase 5 |

Upstream already ships a qualified transparent STARK reference pipeline in [proofs/sequence/README.md](file:///home/werg/chronolog/proofs/sequence/README.md) ([`proofs/sequence/qualification.json`](file:///home/werg/chronolog/proofs/sequence/qualification.json)):

| Recorded Metric (`proofs/sequence/qualification.json`) | Existing Upstream Baseline |
| :--- | ---: |
| Authentication receipt size | 223,765 B (~218.5 KiB) |
| Projection receipt size | 224,537 B (~219.3 KiB) |
| Warm Node.js verification | 302 ms |
| Warm Chromium verification | 126 ms |
| Warm Cloudflare `workerd` verification | 90 ms |
| Cold Cloudflare `workerd` verification | 239 ms |

*Important distinction (`§3.4`):* A `proofs/sequence/` receipt proves a **sequence projection relation**—it is **not** a compressed committee quorum certificate, and no equivalent measured QC verification workload is assumed prior to Phase 4/5 benchmarks. Accordingly, this specification makes **no unmeasured QC-vs-STARK performance crossover claim**; Phase 5 benchmarks will measure actual `CRL` transition proving/verification and QC verification side by side on Node.js, Chromium, and `workerd`.

During `PR-B`, `@chronolog/verify` reserves only the minimal `CR-8` interface (leaving all substantive backend qualification to Phase 5):

```ts
export interface ProofBackendDescriptor {
  readonly backendId: string
  readonly securityProfile: SecurityProfile  // explicit soundness/PQ metadata; never silently promoted
  readonly relationId: Bytes32               // exact relation proven
  readonly verifierDigest: Bytes32           // pinned verifier artifact digest
  readonly imageDigest: Bytes32              // pinned guest/circuit image digest
}

export interface ProofReceipt {
  readonly backendId: string
  readonly publicJournalDigest: Bytes32      // binds exact public inputs & claimed output
  readonly receiptDigest: Bytes32
  readonly receiptBytes: Uint8Array
}
```

#### Mandatory Cryptographic Admission Gate for Phase 5 Proof Backends

1. **No silent security promotion:** Upstream [`proofs/common/README.md:25`](file:///home/werg/chronolog/proofs/common/README.md#L25) explicitly documents a soundness target lower than ML-DSA-65's security category; `ProofBackendDescriptor.securityProfile` records this honestly and NEVER silently promotes it to 128-bit PQ.
2. **Reviewed QROM + BHT security argument required before value movement:** Before any transparent STARK/IOP backend (Plonky3, WHIR, or custom bounded `CRL` transition prover) may authorize economic value movement or cross-authority settlement, it MUST pass an independently reviewed concrete security analysis for one fixed parameter set separating:
   * Interactive IOP soundness error,
   * Classical non-interactive Fiat–Shamir soundness,
   * **Quantum Random Oracle Model (QROM)** Fiat–Shamir soundness,
   * **Brassard–Høyer–Tapp (BHT)** quantum collision bounds on hash-based commitments ($O(2^{n/3})$ quantum collision vs. $O(2^{n/2})$ classical),
   * Knowledge soundness, recursive composition error, and (if shielding witnesses) zero-knowledge hiding.

---

## 3. The Sharpest Minimal Core (Defining End-to-End Demonstration)

The Sharpest Minimal Core validates our entire architectural thesis—**Path A (universal local-first runtime) + Path B (resource-oriented ordered selective-consensus core + directly-interpreted Lean-verified `CRL`)**—with zero premature blockchain machinery and sound end-to-end cryptographic verification.

### 3.1 Exact Scope Boundary

| Included in the Minimal Core (Phases 0–4) | Explicitly Excluded |
| :--- | :--- |
| Two independently governed domains (demonstrable on two sovereign logs or two isolated domains via `CR-2`) | Economic PoS, staking, inflation, or correlated slashing |
| Domain 1 (`collab`): `'authored-crdt'` offline collaborative workspace (QuickJS-NG + SQLite-CAS) providing drafting & provenance | Native currency / EIP-1559 fee markets / storage rent |
| Domain 2 (`escrow`): strictly **`'settled-sequence'`** resource domain executing Spec 03's 6-stage pipeline + `escrow_v1` in `crl-interpreter.wasm` | **`'causal-object'`** ownership certification (explicitly reserved & inactive past Phase 4 per Spec 02 §3.3 / Spec 03 §3.1) |
| One `U256` fungible test resource (`TEST_USD`), restricted single-escrow `escrow_v1` (`Init \| Release \| Refund`), independent Universal Conservation Checker, & durable `OutboxRecord` in `LedgerTopicState.outboxRoot` | NFTs, generalized `DelegateCap`, allowance bond underwriting, & synchronous reentrant contract calls |
| Fixed 4-validator ML-DSA-65 Malachite committee with post-decision binary CBOR `SettlementQC`s (`CR-7`) and `prefixProtection: 'all-certified-prefixes'` (timed takeovers excluded) | Threshold-encrypted mempools & FOCIL |
| `@chronolog/prolly` authenticated state + immutable signed `BilateralAgreementCore` + `CertifiedExport` + `ClaimBundle` / `VerifiedClaim` / `AcceptancePolicy` (`CR-5`) | General contract compilers (dual Lean/Rust toolchains) |
| `createLiveView` per-domain mixed-evidence UI (`evidenceForDomain`, `satisfiesDomain`) + `bindLogEffects` / `effect-release.ts` / `effect-delivery.ts` over durable `OutboxRecord` | General zkVMs, shielded pools, & optimistic bisection games |
| Third-party offline verification by Carol (**Option A: Independent Execution Replay `R₀ → R₁ → R₂`**, preferred; or **Option B: explicit `ExecutionQC` under a dedicated `committee-attested` policy**) on Node.js, Chromium, and `workerd` | Arbitrary cross-log token bridges & Constitutional Mainnet launch configuration |

---

### 3.2 End-to-End Architecture & Sequence

```mermaid
sequenceDiagram
    participant Alice as "Alice (Offline Device)"
    participant Bob as "Bob (Offline Device)"
    participant Collab as "Domain 1: collab (authored-crdt)"
    participant Escrow as "Domain 2: escrow (4-val ML-DSA-65 BFT, settled-sequence)"
    participant Sink as "External Fulfillment Sink"
    participant Carol as "Carol (Offline 3rd-Party Verifier)"

    Note over Alice,Collab: Step 1 — Offline drafting (provenance) + bilateral signed agreement core
    Alice->>Collab: Offline edits -> converge on doc_v1 (documentDigest, documentRef)
    Bob->>Collab: Offline edits -> converge on doc_v1
    Alice->>Bob: Both sign immutable BilateralAgreementCore -> agreementDigest (ML-DSA-65)

    Note over Alice,Escrow: Step 2 — Canonical Escrow Init (Spec 03 6-stage pipeline, closedEnvironment: true)
    Alice->>Escrow: TransitionIntent(consume O_alice, readOnly BilateralAgreementRecord, Init O_escrow)
    Escrow->>Escrow: Malachite 3/4 ML-DSA-65 settle h_1 (CommitQC) -> 6-stage pipeline + escrow_v1(Init) -> R_1

    Note over Alice,Bob: Step 3 — Per-domain mixed-evidence UI (createLiveView + AcceptancePolicy)
    Collab-->>Bob: view.evidenceForDomain('collab') -> POLICY_DRAFT_LOCAL (doc_v1)
    Escrow-->>Bob: view.evidenceForDomain('escrow') -> POLICY_FINAL_PREFIX (R_1, O_escrow -> agreementDigest)

    Note over Bob,Escrow: Step 4 — Late offline collaborative edit leaves escrow bit-for-bit invariant
    Bob->>Collab: Offline edit -> suffix rewind -> documentDigest' != documentDigest
    Note right of Escrow: domainStateRoot('escrow') stays R_1; O_escrow still binds exact agreementDigest

    Note over Alice,Sink: Step 5 — Authorized Release (effectiveTimeMs < deadlineMs) & durable OutboxRecord
    Alice->>Escrow: TransitionIntent(consume O_escrow, Release -> unencumbered ownedByPrincipal(bob) O_bob)
    Escrow->>Escrow: Malachite 3/4 ML-DSA-65 settle h_2 (CommitQC) -> 6-stage pipeline -> R_2 + OutboxRecord in outboxRoot
    Escrow->>Sink: bindLogEffects / effect-release.ts (POLICY_SETTLED_EFFECT) -> effect-delivery.ts dispatch

    Note over Escrow,Carol: Step 6 — Carol's sound offline verification (Option A Replay preferred; Option B ExecutionQC)
    Escrow-->>Carol: Option A: pinned R_0 + batches (h_1, h_2) + CommitQCs + authority cuts + escrow_v1 AST (opt. ProofCert v2)
    Carol->>Carol: Verify CommitQCs & authority cuts, deterministically replay R_0 -> R_1 -> R_2, verify O_bob & OutboxRecord
```

---

### 3.3 Step-by-Step Protocol Trace

#### Step 1 — Offline Collaborative Drafting & Immutable Signed `BilateralAgreementCore` (`P0.12`)

* Alice (`principalA`) and Bob (`principalB`) draft and revise a purchase agreement while disconnected on local devices running `LogApplicationSession` / `DomainFoldEngine` in Domain 1 (`collab`, `orderingMode: 'authored-crdt'`, `faultModel: { kind: 'none', revisable: true }`).
* When their devices reconnect, edits merge deterministically under `(effectiveTimeMs, principalId, factId)` and converge on document revision `doc_v1` with canonical `documentDigest = SHA-256(canonicalDocV1Bytes)` and optional provenance reference `documentRef = casRef(doc_v1)`.
* **Why `collab` does NOT export `POLICY_FOREIGN_EXPORT` prefix stability (`P0.12`):** Because `collab` is a revisable `'authored-crdt'` workspace (`stability: 'provisional'`), manufacturing prefix stability for a live CRDT document would violate Spec 01 and Spec 02. Instead, `collab` supplies collaborative drafting and optional `documentRef` provenance, while economic binding uses an **immutable bilaterally signed agreement core**:

```ts
/** Sole canonical owner: Spec 06 (imported by Spec 03 & Spec 04 for EscrowDatum.agreementDigest). */
export interface BilateralAgreementCore {
  readonly documentDigest: Bytes32          // SHA-256 of canonical agreement document doc_v1
  readonly documentRef: CasRef | null       // Optional CAS provenance reference to doc_v1 in collab
  readonly buyer: Bytes32                   // PrincipalId (principalA)
  readonly seller: Bytes32                  // PrincipalId (principalB)
  readonly arbiter: Bytes32 | null          // Optional dispute arbiter PrincipalId (e.g., principalC)
  readonly targetLogId: Bytes32             // Exact target escrow logId (prevents cross-log/fork replay)
  readonly targetDomainId: string           // Exact target domainId ('escrow')
  readonly authorityHeight: U64             // Pinned authority cut for resolving buyer/seller keys
  readonly resourceId: Bytes32              // Exact TEST_USD ResourceId (Spec 03 §1.2)
  readonly amount: U256                     // Exact 100 TEST_USD (bstr(32) unsigned big-endian)
  readonly deadlineMs: U64                  // Consensus effectiveTimeMs deadline for Release vs Refund
}

export interface SignedBilateralAgreement {
  readonly core: BilateralAgreementCore
  /** SHA-256("chronolog-ledger/agreement/v1" || encodeLedgerCbor(core)) (Spec 00 §2.2). */
  readonly agreementDigest: Bytes32
  readonly buyerSig: Uint8Array             // ML-DSA-65 signature (bstr(3309)) by buyer over agreementDigest
  readonly sellerSig: Uint8Array            // ML-DSA-65 signature (bstr(3309)) by seller over agreementDigest
}
```

Both Alice and Bob sign `agreementDigest` directly with ML-DSA-65. Because `SignedBilateralAgreement` is an immutable signed artifact (verifiable against `escrow`'s pinned `authorityCut`), later edits to `collab` can never invalidate or rewrite it.

---

#### Step 2 — Settled Digest-Bound Escrow Funding (`Init`) (`P0.6`, `P0.7`, `P0.12`)

* Domain 2 (`escrow`) runs strictly with `orderingMode: 'settled-sequence'`, `closedEnvironment: true`, `prefixProtection: 'all-certified-prefixes'` (timed takeovers excluded), a fixed 4-validator ML-DSA-65 Malachite `SettlementContract` (`totalWeight = 4n`, quorum `>= 3n`), and the canonical `CRL` predicate **`escrow_v1`** (whose AST CAS hash is pinned and, in Phase 3+, accompanied by a `chronolog-proof-cert/v2` checked by extended `nanoda-lean4.wasm`).
* Alice submits a signed `TransitionIntent` (constructed non-circularly from `IntentBody` per [Spec 03 §2.1](03-RESOURCES-AND-AUTHORITY.md)) to `escrow`:
  * **`requiredSigners`:** `[principalA]`
  * **`consumedInputs`:** `[O_alice]` (`ownership: { kind: 'ownedByPrincipal', principalId: principalA }`, `resources: [{ resourceId: TEST_USD, fungibleAmount: 100 }]`)
  * **`readOnlyRefs`:** `[{ kind: 'object', objectRef: bilateralAgreementObj }]` (an `immutable` object carrying `SignedBilateralAgreement`, or supplied as verified immutable agreement input checked directly by `escrow_v1`)
  * **`proposedOutputs`:**
    * `output[0]`: `identity: { kind: 'fresh' }`, `ownership: { kind: 'sharedByPredicate', domainId: 'escrow', predicateRef: escrow_v1, paramsDigest }`, `resources: [{ resourceId: TEST_USD, fungibleAmount: 100 }]`, `capability: null`, and canonical [Spec 03 §2.4](03-RESOURCES-AND-AUTHORITY.md) **`EscrowDatum`**:
      `{ agreementDigest, buyer: principalA, seller: principalB, arbiter: principalC, resourceId: TEST_USD, amount: 100, deadlineMs }`
    * *(Optional `output[1]`: immutable receipt referencing `{ kind: 'outputOrdinal', index: 0 }` — resolved post-`txId` with zero circularity.)*
  * **`redeemersByTarget`:** `[{ target: { kind: 'output', index: 0 }, redeemer: { kind: 'Init' }, fuelLimit }]` (matching the kernel-derived required init predicate for `sharedByPredicate` output `0`).
* The 4-validator Malachite committee settles batch `h_1` (`effectiveTimeMs = T_1 < deadlineMs`), emits a post-decision binary CBOR **Commit QC** (`qcKind: 'commit'`, `settlementCommitPreimage`), and advances `InputFrontier('escrow')`.
* Each replica folds `VerifiedSettlementBatch(h_1)` atomically through **Spec 03 §2.2's authoritative 6-stage pipeline**:
  * **Stage 1–2:** Strict Ledger CBOR check, Phase 0–1 profile check, bounds/fuel check, `'settled-sequence'` check, exact live existence & non-consumption of `O_alice`.
  * **Stage 3:** Resolve `principalA` (and `principalB` for the bilateral agreement) at `batch.authorityCut` (`authorityHeight`, `authorityRoot`), verify Alice's ML-DSA-65 signature over `sigPayload`.
  * **Stage 4 (Universal Conservation Checker):** Checked `U256` conservation (`100 TEST_USD consumed === 100 TEST_USD created`, zero dust, zero mints/burns).
  * **Stage 5 (State-Derived Predicate):** Materialize non-circular `txId` and `escrowObjectId = SHA-256("chronolog-ledger/obj/v1" || txId || uint32be(0))`; run `escrow_v1` in `Init` mode inside `crl-interpreter.wasm` under `SovereignFuelMeter`, verifying `deadlineMs > batch.effectiveTimeMs`, exact locked `(resourceId, amount)`, `buyer ∈ requiredSigners`, and **both Alice's and Bob's ML-DSA-65 signatures over `agreementDigest`**.
  * **Stage 6 (Atomic Commit):** Update `LedgerTopicState` (`objectsRoot`, `consumedRoot`) inside `DomainHeader.topicsRoot`, yielding `ExecutionFrontier('escrow')` with `domainStateRoot = R_1`.

---

#### Step 3 — Mixed-Evidence Workspace UI (`createLiveView` Per-Domain API, `CR-5`)

* Consistent with [Spec 00 `CR-5`](00-CHRONOLOG-REFACTORS.md) and Pass-2 `§3.2`, the workspace UI **never** collapses mixed domains into a single `view.evidence` verdict. Instead it inspects per-domain evidence explicitly:
  * **Document pane (`view.evidenceForDomain('collab')` / `view.satisfiesDomain('collab', POLICY_DRAFT_LOCAL, ctx)`):** Renders live collaborative document `doc_v1` with its honest `VerifiedClaim` badge (*Local / Eventual · Revisable · Current `documentDigest`*).
  * **Escrow pane (`view.evidenceForDomain('escrow')` / `view.satisfiesDomain('escrow', POLICY_FINAL_PREFIX, ctx)`):** Renders `O_escrow` (`100 TEST_USD` locked for `principalB`, deadline `deadlineMs`), compares `BilateralAgreementCore.documentDigest === currentDocDigest` (displaying *Matches Settled Agreement*), and surfaces inspectable committee evidence (epoch, height `h_1`, 3/4 weighted ML-DSA-65 Commit QC, `domainStateRoot('escrow') = R_1`).
* `createLiveView` re-renders whenever a domain's `VerifiedClaim` changes even if `domainStateRoot` is unchanged, never deserializes IndexedDB snapshots into verified handles, and uses a versioned bigint-safe cache codec.

---

#### Step 4 — Invariance Under Late Offline Collaborative Edits

* Bob goes offline, edits the purchase agreement text in `collab`, and later reconnects.
* `collab` deterministically rewinds and re-folds its `'authored-crdt'` suffix: its live document digest becomes `documentDigest' ≠ documentDigest` and `domainStateRoot('collab')` changes.
* **Verified Invariance (`FM-5`, `TS-05`, `GV-16`):**
  * `domainStateRoot('escrow')` remains **bit-for-bit `R_1`** (guaranteed by `CR-2` domain commitment isolation and `closedEnvironment: true`).
  * `O_escrow` still commits the exact original `agreementDigest` (bound to `doc_v1`'s `documentDigest`).
  * The workspace UI immediately flags the divergence: *Live draft (`documentDigest'`) differs from settled escrow agreement (`documentDigest`)*.

---

#### Step 5 — Authorized Release (`effectiveTimeMs < deadlineMs`) & Durable Authenticated `OutboxRecord` (`P0.6`, `P0.17`)

* Upon delivery under agreement `doc_v1`, Alice (with `principalA ∈ requiredSigners`, or mutual `principalA + principalB`, or `principalC` as arbiter) submits a signed `TransitionIntent` to `escrow` with `EscrowRedeemer = { kind: 'Release', agreementSignedByBoth: true }`:
  * **`consumedInputs`:** `[O_escrow]` (**exactly 1 consumed input**, zero additional value-bearing inputs — Phase 0–1 restricted single-escrow shape, [Spec 03 §2.4](03-RESOURCES-AND-AUTHORITY.md)).
  * **`resourceDeltas`:** `[]` (zero mints, zero burns).
  * **`proposedOutputs`:** `[O_bob]` (**exactly 1 proposed output**), with strictly unencumbered `ownership: { kind: 'ownedByPrincipal', principalId: principalB }` (no predicate, no `immutable`, no `sharedByPredicate`), `resources: [{ resourceId: TEST_USD, fungibleAmount: 100 }]`, `capability: null`.
  * **`redeemersByTarget`:** `[{ target: { kind: 'input', index: 0 }, redeemer: { kind: 'Release', agreementSignedByBoth: true }, fuelLimit }]`.
* The 4-validator Malachite committee settles batch `h_2` at `effectiveTimeMs = T_2` (`T_2 < datum.deadlineMs`) with a post-decision binary CBOR **Commit QC** (`qcKind: 'commit'`).
* The 6-stage pipeline executes atomically:
  * Stage 4 verifies `U256` conservation (`100 === 100`);
  * Stage 5c executes `escrow_v1` verifying `T_2 < datum.deadlineMs` and buyer/arbiter authorization;
  * Stage 5d enforces the restricted single-escrow shape and strictly unencumbered `ownedByPrincipal(principalB)` payout (rejecting multi-escrow double-satisfaction with `escrow:restricted_shape_violation` and encumbered beneficiary outputs with `escrow:encumbered_payout_rejected`);
  * **Stage 6 atomically writes a deterministic, kernel-derived durable `OutboxRecord`** ([Spec 03 §1.3](03-RESOURCES-AND-AUTHORITY.md)) into **`LedgerTopicState.outboxRoot`**:
    ```text
    OutboxRecord {
      effectId: SHA-256("chronolog-ledger/effect/v1" || txId || uint32be(0)),
      txId, logId, domainId: 'escrow', settledHeight: h_2, batchIndex, effectiveTimeMs: T_2,
      effectKind: 'escrow.released',
      payload: encodeLedgerCbor({ escrowObjectId, agreementDigest, beneficiary: principalB, resourceId: TEST_USD, amount: 100 }),
      payloadDigest: SHA-256("chronolog-ledger/effect-payload/v1" || payload)
    }
    ```
    advancing `domainStateRoot('escrow')` to `R_2`. Because `outboxRoot` is part of `LedgerTopicState`, it survives checkpoints (`chronolog-checkpoint/v3`), stateless witnesses, and offline verification.
* **Effect Release & Dispatch Independence (`P0.17`):** `bindLogEffects` / [`effect-release.ts`](file:///home/werg/chronolog/packages/peer-session/src/effect-release.ts#L197-L240) reads the settled durable `OutboxRecord` under **`POLICY_SETTLED_EFFECT`** and dispatches it to the external fulfillment sink via [`effect-delivery.ts`](file:///home/werg/chronolog/packages/peer-session/src/effect-delivery.ts#L139-L175) (preserving idempotency keys and uncertain-outcome retry semantics; a local crash-safe cursor alone never claims magical exactly-once external delivery). **Crucially**, local dispatch state lives strictly outside `LedgerTopicState`, `ExecutionFrontier`, and `DomainSettlementTracker`—consensus validity never depends on whether any replica has locally dispatched the webhook (`escrow` enforces `prefixProtection: 'all-certified-prefixes'` globally by contract policy).

---

#### Step 6 — Carol's Independent Offline Verification (Sound Post-State `R₂`!) (`P0.12`)

##### Why Input QC + Program Theorem + Prolly Proof Alone Is Unsound

An earlier draft gave Carol only an input Commit QC, a Lean `nanoda` theorem for `escrow_v1`, and a `ProllyProof` against `R_2`. That combination is **unsound**:

```text
Authenticated input order (CommitQC)
  + Conditional program theorem (nanoda ProofCert)
  + Membership proof relative to a claimed root R_2 (ProllyProof)
  ─────────────────────────────────────────────────────────────────
  DOES NOT ESTABLISH that executing inputs (h_1, h_2) produced R_2!
```

A malicious prover could substitute an unrelated state root `R_fake` containing a fabricated `O_bob`, attach a valid `ProllyProof` against `R_fake`, and pair it with valid Commit QCs for `h_1, h_2` (`GV-18` in §5 explicitly tests that Carol **rejects** this attack!).

##### Two Sound Offline Verification Options for Carol

To verify `R_2` soundly without network access—running the exact same Tier-1 pure JS + statically precompiled WASM verifier on **Node.js, Chromium, and Cloudflare `workerd`**—Carol uses one of two explicit, honest verification paths:

* **Option A (Preferred for Minimal Core — Independent Execution Replay, `computation: 'local-replay'`):**
  1. **Carol's pinned trust anchor:** Carol holds the independently recognized `escrow` genesis hash, initial state root `R_0`, and epoch `CommitteeConfig` (`committeeConfigHash`).
  2. **Verification package supplied to Carol:**
     * Signed `VerifiedSettlementBatch`es for `h_1` and `h_2` (containing the Funding `Init` and Release `TransitionIntent`s, `SignedBilateralAgreement`, and initial `O_alice` state / pre-state witness),
     * Both post-decision binary CBOR **Commit QCs** (`qcKind: 'commit'`, `settlementCommitPreimage`) for `h_1` and `h_2`,
     * Required `VerifiedAuthorityCut`s (resolving `principalA`, `principalB`, `principalC`, and active committee keys),
     * `escrow_v1` canonical `CRL` AST CAS node (plus optional `chronolog-proof-cert/v2` if Carol additionally checks `escrow_v1`'s Lean theorems with `nanoda-lean4.wasm`).
  3. **Carol's deterministic offline verification steps:**
     * Verify `h_1` and `h_2` Commit QCs against `committeeConfigHash` (`signedWeight * 3n > totalWeight * 2n`, canonical zero-padded bitmap, `verifyMLDSA65Sync`) and chain continuity (`h_2.predecessorHash === h_1.statementHash`);
     * Verify `VerifiedAuthorityCut` bindings;
     * Deterministically replay `R_0 → R_1 → R_2` through Spec 03's 6-stage pipeline + `crl-interpreter.wasm` (Phase 3+; or TypeScript/Lean reference evaluator in Phase 0–2);
     * Directly verify in the replayed post-state `R_2`: `O_escrow` is recorded in `consumedRoot`, `O_bob` (`ownedByPrincipal(principalB)`, `100 TEST_USD`) exists in `objectsRoot`, and the exact `OutboxRecord` (`effectKind: 'escrow.released'`, binding `agreementDigest`) exists in `outboxRoot`;
     * Evaluate her `AcceptancePolicy` (e.g., `POLICY_FINAL_PREFIX`) over the resulting `VerifiedClaim` (`computation: 'local-replay'`, `stability: 'prefix'`).

* **Option B (Committee Execution Attestation, `computation: 'committee-attested'`):**
  1. **Verification package supplied to Carol:**
     * A `CertifiedExport` (`claimType: 'escrow-released'`) whose `claimBundle` carries a post-decision binary CBOR **Execution QC** (`qcKind: 'execution'`, `executionAttestationPreimage`, binding `executedInputFrontierHash`, `executionFrontierHash`, and `domainStateRoot = R_2`), alongside `h_2`'s Commit QC (and `tipAncestry` if lagging, [Spec 02 §2.4](02-TEMPORAL-SEMANTICS.md));
     * The complete five-level `ExportCommitmentOpening` (§1.3: `DomainHeader` → `topicProof` → `LedgerTopicState` → `ProllyProof`s over `objectsRoot` / `consumedRoot` / `outboxRoot`).
  2. **Carol's deterministic offline verification steps:**
     * Verify the Execution QC against `committeeConfigHash` (`verifySettlementQC`);
     * Execute the full five-level commitment opening chain (§1.3), calling `verifyProllyProof(expectedTableRoot, proof, options)` in exact upstream argument order and checking `proof.kind === 'inclusion'` + exact `exportId` binding;
     * Evaluate under a **dedicated `AcceptancePolicy` that explicitly permits `committee-attested` computation** (for example `POLICY_COMMITTEE_ATTESTED`). *Note:* `POLICY_FINAL_PREFIX` and `POLICY_FOREIGN_EXPORT` do **not** silently accept `committee-attested` without an explicit policy grant, preserving honest trust classification (`Spec 01`).

##### Honest Verifier Artifact Size Separation (Unsupported `30–45 KB` Bundle Claim Deleted)

No self-contained offline bundle size is claimed prior to Phase 3–4 end-to-end measurement. Specifications and benchmarks MUST separate three distinct artifact tiers:

| Artifact Tier | Contents | Installation Cadence | Measured Reference Context |
| :--- | :--- | :--- | :--- |
| **1. Preinstalled Verifier Runtime Assets** | `crl-interpreter.wasm`, extended `nanoda-lean4.wasm`, Tier-1 pure JS verifier bundle (`@chronolog/canonical`, `@chronolog/prolly`, `verifyMLDSA65Sync`, `verifySettlementQC`) | Installed once per verifier app / browser / Cloudflare Worker deployment (static WASM import on `workerd`). | Measured in Phase 3 cross-runtime CI. |
| **2. Preinstalled Program Proof Packages** | Canonical `escrow_v1` `CRL` AST CAS node + Lean 4 export package referenced by `chronolog-proof-cert/v2` | Installed/cached once per deployed `CRL` program (NOT re-shipped per transaction!). | Upstream comparison fixtures (not a lower bound for `CRL`, per Pass-2 `P0.12`): `C/specs/lean/ledger-v1.export` = **1,234,093 B** (~1.23 MB), `ledger-v2.export` = **1,234,099 B**, `chronolog-core.export` = **2,343,374 B**. |
| **3. Incremental Per-Transaction / Per-Batch Evidence** | Option A: signed `VerifiedSettlementBatch`es + Commit QCs + authority cuts/witnesses; Option B: `CertifiedExport` + `ExecutionQC` + `ExportCommitmentOpening` | Transmitted per verified settlement/export. | Raw signature-byte floor for `n = 4` (`k = 3`) is 9,937 B per QC; **complete measured transport bytes deferred to Phase 3–4 benchmarks**. |

---

## 4. Authoritative Evidence-Gated Phase 0–7 Roadmap, Formal Milestones & Deferred Non-Goals

### 4.1 Roadmap Authority & Cross-Spec Reconciliation (`§5`)

**This section (§4) is the sole authoritative implementation schedule across all seven specifications (`00`–`06`).** Any earlier phase assignment in an individual companion spec is superseded by the canonical assignment below:

| Capability / Obligation | Earlier Conflicting Reference | Authoritative Phase (Spec 06 §4) | Upstream PR Hook (Spec 00 §5) |
| :--- | :--- | :--- | :--- |
| **18 Golden Conformance Vectors + Lean 4 & TS Reference Evaluators** | Scattered across Specs 00–05 | **Phase 0** (small, independently implementable exit gate) | Pre-PR-A foundation |
| **Restricted Ordered Resource Kernel + `escrow_v1` (`U256`, single-escrow)** | Specs 03, 04 | **Phase 1** | `PR-A1` (`CR-2`, `CR-3`) |
| **Policy Lean Proofs, `ClaimBundle`/`VerifiedClaim`/`AcceptancePolicy` Integration, Mixed Workspace, Durable Outbox, `checkpoint/v3`, `EscrowAllowance`** | Spec 01 (`01:675–717` had Phase 0) | **Phase 2** | `PR-A2` (`CR-4`, `CR-5`), `PR-A3` (`checkpoint/v3`) |
| **Float-free `crl-interpreter.wasm`, Extended `nanoda-lean4.wasm` (`chronolog-proof-cert/v2`), & Stateless `TransitionWitness` (`verifyStep`)** | Spec 04 (`04:8,639` had Phase 0–1); Spec 05 (`05:385` had Phase 1) | **Phase 3** | `PR-B` (`CR-6` + small `CR-8` interface) |
| **Fixed-Committee Weighted BFT (`n = 4, 7, 13` + `[4,1,1,1]`), Binary CBOR `SettlementQC` RPC, Carol Offline Verification (Option A & B), Legacy `CR-1` Retirement** | Spec 03 (`03:561` mixed Phase 1 & 4) | **Phase 4** | `PR-C` (`CR-7`), `PR-D` (`CR-1` retirement) |
| **Substantive `CR-8` PQ `ProofBackend` Qualification & Benchmarks** | Spec 00 (`00:159` had PR-B) | **Phase 5** *(minimal interface reserved in `PR-B`; zero substantive backend work before Phase 5)* | Post-`PR-D` |
| **Stake-Weighted Economic Consensus, Fee Markets, Prior-Height Participation Accounting, Slashing** | `docs/candidates/` | **Phase 6** | — |
| **Mesh, Shared Sequencer, Parent-Enforced Rollups, Validiums (Path C)** | `docs/candidates/` | **Phase 7** | — |
| **Distributed `'causal-object'` Ownership Certification, NFTs, Generalized `DelegateCap`, Allowance Bonds** | Earlier drafts | **Explicitly Deferred** *(inactive in Phases 0–4; gated by independent protocol specs & qualification suites)* | — |

---

### 4.2 Phase 0–7 Delivery Plan, Split Upstream PR Cutover & Measurable Decision Gates (`§3.5`)

Every phase produces a standalone, usable engineering artifact and advances **only** when its measurable decision gate passes. Upstream refactors (`CR-1`–`CR-8`, [Spec 00 §5](00-CHRONOLOG-REFACTORS.md)) land in reviewable, split slices synchronized with these phases:

| Phase | Core Deliverables (`chronolog-ledger`) | Synchronized Upstream Slice (`/home/werg/chronolog`) | Formal Milestones | Measurable Decision Gate |
| :--- | :--- | :--- | :--- | :--- |
| **Phase 0 — Reference Foundation** | Independent Lean 4 (`formal/lean/`) + pure TS (`packages/core`, `packages/crl-ref`) reference evaluators for Strict Ledger CBOR, canonical hashing, frontiers, ordering modes, restricted `U256` resources, `CRL` AST/cost semantics, and `escrow_v1`; **all 18 golden conformance vectors (§5)**. | — *(foundation precedes upstream cutover)* | Spec model + 18 vectors | Independent Lean 4 and TypeScript reference evaluators produce **100% bit-identical** bytes, `txId`, roots, rejections, and release evidence across all **18 golden vectors (§5)** (including `GV-11` two-escrows-one-payout rejected, `GV-12` locked beneficiary output rejected, and `GV-18` unrelated execution root rejected). Wire tags freeze only after this gate passes. |
| **Phase 1 — Restricted Ordered Resource Prototype** | Strictly ordered (`'settled-sequence'`) resource kernel, `U256` fungible transfers, single-level capabilities (`delegationDepth = 0`, aggregate `totalUsedInTx`), canonical `escrow_v1` (`Init \| Release \| Refund`, restricted single-escrow unencumbered payout + durable `OutboxRecord`), Universal Conservation Checker, deterministic rollback. | **`PR-A1`** (`CR-2` + `CR-3`: register hash domains, 32-byte `principalId` heads + sync hydrate/interrupt seam, typed Prolly CAS value envelopes, `ProllyMissingNodeError`, `DomainHeader`). | `FM-1` *(restricted)*, `FM-2a` *(local)*, `FM-3` *(restricted)*, `FM-4` | Zero-`sorry` Lean 4 proofs for restricted `FM-1`/`FM-2a`/`FM-3`/`FM-4`; full and sparse execution parity; `ProllyMissingNodeError` → `FoldInterruptedError` tests green. |
| **Phase 2 — Mixed-Consensus & Policy Integration** | Collaborative `'authored-crdt'` `collab` + settled `'settled-sequence'` `escrow` on `LogApplicationSession`; per-domain `ClaimBundle`/`VerifiedClaim`/`AcceptancePolicy` + Policy Lean proofs; `createLiveView` mixed-evidence UI; `bindLogEffects` / `effect-release.ts` / `effect-delivery.ts` over durable `OutboxRecord`; `chronolog-checkpoint/v3` restore & `HISTORY_UNAVAILABLE` tests; multi-escrow payout allocation & `SettledAllowanceState` suffix reconciliation. | **`PR-A2`** (`CR-4` + `CR-5`: `VerifiedDomainInput`, batch-atomic `DomainFoldEngine`, 3 frontiers, `ClaimBundle`/`VerifiedClaim`/`AcceptancePolicy` + synced 6-file `tendriller` update) + **`PR-A3`** (`chronolog-checkpoint/v3` cutover). | `FM-1`/`FM-3` *(general)*, `FM-5`, `FM-6`, Policy & Allowance theorems | Late offline edits (`TS-05`/`GV-16`), `FoldInterruptedError` + `BatchInterruptionCursor` (`TS-10`/`GV-15`), `chronolog-checkpoint/v3` cold restores (`TS-09`/`GV-17`, preserving `log-checkpoint.test.ts` separate signature counters), and two-replica dispatch-independent recovery TLA+ (`TS-08`) all green; `tendriller` suite green via `pnpm dev:sync-downstream`. |
| **Phase 3 — Portable WASM, Extended `nanoda` & Stateless Witnesses** | Float-free `#![no_std]` Rust **`crates/crl-interpreter/`** (`crl-interpreter.wasm`); 2-layer `TransitionWitness` (`verifyStep`, Spec 05); `chronolog-proof-cert/v2` verified by extended `nanoda-lean4.wasm` (pinned semantic env + canonical AST extraction + policy-supplied theorem propositions + allowed axiom types); static WASM CI on Node 24, Chromium, and real Cloudflare `workerd`. | **`PR-B`** (`CR-6`: `forbidFloats`, bundled interpreter registry, extended `nanoda-lean4.wasm` + `chronolog-proof-cert/v2`, plus minimal `CR-8` `ProofBackendDescriptor`/`ProofReceipt` interface only). | `FM-7` | Bit-identical execution and proof checking across Node 24, Chromium, and real `workerd`; `FM-7` 3-way differential parity (Lean 4 vs TS ref vs `crl-interpreter.wasm`) across ≥100k fuzz cases; measured `@chronolog/prolly` witness distributions (min/p50/p95/max) recorded on the 100k-object / 10k-principal workload against the Phase 3 optimization target (Pass-2 `P0.14`). |
| **Phase 4 — Independent Fixed-Committee Settlement & Minimal Core Demo** | Fixed-committee (`n = 4, 7, 13` plus asymmetric `[4, 1, 1, 1]`) weighted ML-DSA-65 Malachite BFT on `DomainSettlementTracker`; dedicated binary CBOR `SettlementQC` RPC; scheduled dual-quorum epoch rollover + fenced economic recovery; `CertifiedExport` + destination `consumedExportsRoot`; complete **Escrow Demo** + Carol offline verifier (Option A replay + Option B `ExecutionQC`). | **`PR-C`** (`CR-7`: dedicated binary CBOR settlement RPC keeping `encodeLogWire` intact + weighted `Malachite` across `bft.rs`/`bft_wire.rs`/`consensus-driver.ts`/`consensus-state.ts`, Raft kept ordinary CFT) + **`PR-D`** (`CR-1`: complete legacy v2 retirement after all ported qualification suites pass). | `FM-2b` *(distributed BFT)*, `FM-8` *(all 8 complete)* | `[4, 1, 1, 1]` asymmetric weighted BFT gate green; fault-injection, equivocation, rollover, and two-replica recovery tests green; real end-to-end wire/CPU/storage benchmarks recorded (10k heights); Carol verifies offline across Node/Chromium/`workerd` (Option A & B, rejecting `GV-18`); `pnpm verify:all` green in `chronolog` & `tendriller`. |
| **Phase 5 — PQ Proof Experiments (`CR-8`)** | Implement pluggable `ProofBackend` for one tiny bounded `CRL` resource transition; benchmark prover/verifier latency, receipt bytes, and memory on Node/Chromium/`workerd` vs. upstream `proofs/sequence/` baseline (~224 KB, 90–302 ms); evaluate Plonky3 / WHIR and periodic quorum compression. | Post-`PR-D` `CR-8` backend packages | Circuit soundness spec | Practical verifier latency/memory on all 3 runtimes **AND** an independently reviewed QROM + BHT concrete security argument for one fixed parameter set before authorizing value movement. |
| **Phase 6 — Economic Consensus** | Stake-weighted epochs (activating `CR-7`'s `u64` weights & `prevHeightParticipation` accounting), fee policies, objective slashing accounting, weak-subjectivity light-client model, governed validator lifecycle. | — | Epoch & weak-subjectivity TLA+ | Independent economic + security audit and formal liveness/safety review of epoch transitions, fee separation, and weak-subjectivity bounds. |
| **Phase 7 — Mesh, Shared Sequencer & Rollups (Path C)** | Explicit cross-domain value movement protocols, parent-enforced rollup transition verification, public batch DA obligations, unilateral exit/redemption enforcement, optional validium profiles. | — | Cross-domain conservation & exit proofs | Complete, formally stated availability, validity/dispute, and unilateral user-exit obligations verified end-to-end without trusted bridge operators. |

---

### 4.3 The Eight Formal Milestones (`FM-1` – `FM-8`) — Restricted Phase 0–1 vs. General Phase 2+ Split (`§4.7`)

Phases 0–4 target eight concrete, machine-checked theorems. To keep Phase 0–1 tractable and honest, each milestone explicitly separates its **Phase 0–1 restricted profile obligation** from its **Phase 2+ general extension**:

| ID | Formal Milestone | Tooling | Phase | Phase 0–1 Restricted Obligation | Phase 2+ General Obligation |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`FM-1`** | **Universal conservation** | Lean 4 | Ph 1 (restr.) / Ph 2+ (gen.) | Exact checked `U256` fungible conservation `C(a) + M(a) = O(a) + B(a)` across **all** `CRL` predicates (predicate-independent), zero dust, and capability residual conservation (`delegationDepth = 0`). *(NFTs deferred.)* | Multi-escrow / allowance budget conservation, `SettledAllowanceState` reconciliation + reclaim exactness (`settledPayouts + reclaimed = originalBudget`), and future NFT 1-to-1 preservation upon NFT activation. |
| **`FM-2`** | **Unique resource consumption** | Lean 4 + TLA+ | Ph 1 (`FM-2a`) / Ph 4 (`FM-2b`) | **`FM-2a` (Lean 4, Phase 1):** Local `'settled-sequence'` trace uniqueness — no `(ObjectId, version)` consumed twice; no `immutable` object ever consumed. | **`FM-2b` (TLA+, Phase 4):** Distributed weighted BFT `'settled-sequence'` exclusivity under `f < W/3` (`CR-7`). *(Distributed `'causal-object'` exclusivity is explicitly deferred past Phase 4 pending its 8-point qualification gate.)* |
| **`FM-3`** | **Authorization & sound escrow allocation** | Lean 4 | Ph 1 (restr.) / Ph 2 (gen.) | State-derived `RequiredPredicates(S, tx)` bijection (zero caller-selected predicates), unified `OwnershipGuard`, aggregate `totalUsedInTx(capId)` bounds, and **restricted single-escrow `escrow_v1` soundness** (`Init` bilateral sigs, `Release` `effectiveTimeMs < deadlineMs` + 1 unencumbered `ownedByPrincipal(seller)` output + `OutboxRecord`, `Refund` `effectiveTimeMs >= deadlineMs` or seller auth; provably rejecting *two escrows one payout* and *locked beneficiary output*). | General multi-escrow composition via injective output assignment / aggregated unencumbered `PayoutObligation` inequality (`Spec 03 §2.4`), plus closed vs. local `AcceptancePolicy` soundness and monotonic positive policy fragment (`Spec 01`). |
| **`FM-4`** | **Deterministic rejection, rollback & fault isolation** | Lean 4 | Ph 1 | Pure total 6-stage `step` with canonical rejection precedence: every `.err code` leaves `LedgerTopicState` bit-for-bit unchanged; missing CAS/Prolly nodes raise `FoldInterruptedError` strictly outside `step` and never produce `.err code`. | Exact mid-batch interruption/resume equivalence (`BatchInterruptionCursor`, `TS-10`/`GV-15`) preserving cumulative `statementFuelUsed`. |
| **`FM-5`** | **Prefix stability & dispatch-independent recovery** | TLA+ + Lean 4 | Ph 2 | *(Single-domain `'settled-sequence'` prefix stability proved in Phase 1.)* | Mixed-domain non-interference (`collab` rewind never alters `escrow`, `TS-05`/`GV-16`) + **two-replica dispatch-independent recovery** (`TwoReplicaRecoveryAndPrefixSafety.tla`, `P0.17`: `prefixProtection: 'all-certified-prefixes'` excludes timed takeovers and protects all certified prefixes regardless of local webhook dispatch history). |
| **`FM-6`** | **Checkpoint continuation equivalence** | Lean 4 | Ph 2 | — | Installing verified `chronolog-checkpoint/v3` at height `h` and folding tail `(h, h']` yields bit-identical `ExecutionFrontier` as replaying from genesis (`TS-09`/`GV-17`), with honest `checkpoint-trusted` / `continuation-complete` classification. |
| **`FM-7`** | **3-way execution equivalence** | Lean 4 + Differential CI | Ph 3 | *(2-way Lean 4 ↔ TS reference parity on 18 vectors in Phase 0.)* | `crates/crl-interpreter` (`crl-interpreter.wasm` on Node 24, Chromium, `workerd`) and `@chronolog-ledger/crl-ref` match Lean 4 `CRL.evalProgram` and exact cumulative cost semantics on all golden vectors + ≥100k fuzz cases; extended `nanoda-lean4.wasm` verifies pinned semantics + extracted AST + policy-supplied propositions. |
| **`FM-8`** | **Fork non-redemption & migration continuity** | Lean 4 | Ph 4 *(core theorem in Ph 2)* | — | Unrestricted fork (`branchId ≠ parentId`) never satisfies a parent `RedemptionAuthority` policy without a verified `MigrationDirective` transferring recognition at `cutoffFrontier` while preserving `carriedConsumedRoot`, `carriedConsumedExportsRoot`, open escrows, allowances, and `carriedOutboxRoot`. |

---

### 4.4 Explicit Non-Goals (Intentionally Deferred to `docs/candidates/`)

Everything below is **explicitly excluded** from Phases 0–4 and preserved as candidate research in [`docs/candidates/`](../candidates/README.md) until its listed prerequisite gate passes:

| Deferred Feature | Archived Candidate Spec | Prerequisite Gate Before Reconsidering |
| :--- | :--- | :--- |
| Five parallel implementation tracks | `docs/candidates/00-ARCHITECTURE.md` | Replaced permanently by sequential evidence-gated Phases 0–7. |
| Distributed `'causal-object'` ownership certification | Spec 02 §3.3 / Spec 03 §3.1 | Dedicated protocol spec + 8-point distributed safety/liveness qualification gate (conflict footprints, cross-lane exclusion, split-vote progress, epoch lock transfer, confluent metadata). |
| Non-fungible tokens (`non-fungible`), generalized `DelegateCap`, & allowance bond underwriting | Spec 03 §1.2, §1.5, §3.3 | Formal attenuation lattice (for `DelegateCap`), shared depletion/priority accounting (for bonds), and dedicated post-Phase-1 profile activation. |
| Weighted Raft CFT | — | Ordinary majority-by-member Raft CFT retained; weighted CFT requires its own separate specification & proof. |
| Economic PoS, native tokenomics, & automatic correlated slashing | `03-CONSENSUS-AND-CENSORSHIP.md`, `06-MAINNET-AND-DX.md` | Phase 4 fixed-committee qualification + Phase 6 economic audit. |
| EIP-1559 fee markets & state storage rent | `02-LEDGER-VM.md`, `06-MAINNET-AND-DX.md` | Phase 6 economic consensus design. |
| FOCIL (inclusion-list consensus) | `03-CONSENSUS-AND-CENSORSHIP.md` | Phase 4 + independent liveness & accountability proof under Tendermint rounds. |
| Threshold-encrypted mempools | `03-CONSENSUS-AND-CENSORSHIP.md` | Phase 4 + separate confidential reveal/execution frontier specification. |
| Dual Lean + Rust contract compilers & synchronous reentrant VM | `01-TOTAL-CONTRACTS.md`, `02-LEDGER-VM.md` | Superseded for the core by directly interpreted `CRL`; optional Rust-to-`CRL` frontend only post-Phase 4. |
| General-purpose RISC-V zkVM & three production STARK circuits | `05-PQ-ZK-LAYER.md` | Phase 5 bounded `CRL` transition benchmarks + reviewed QROM/BHT security argument. |
| Optimistic bisection fraud-proof games & erasure-coded DA sampling | `04-MESH-L2-BRIDGES.md` | Phase 4 bounded transition language + Phase 7 full public-DA rollup baseline. |
| Arbitrary cross-log asset routing & shielded privacy pools | `04-MESH-L2-BRIDGES.md`, `05-PQ-ZK-LAYER.md` | Phase 5 zero-knowledge hiding proofs + Phase 7 parent-enforced exit rules. |
| Constitutional Mainnet launch configuration | `06-MAINNET-AND-DX.md` | All gates in Phases 0–6 green + external audit. |

---

## 5. Phase 0 Golden Conformance Vectors (Mandatory 18-Vector Suite)

No wire tag, CBOR schema, preimage tag, or opcode numbering across Specs `00`–`06` freezes until **both independent Phase 0 reference evaluators** (Lean 4 in `formal/lean/` and pure TypeScript in `packages/core` + `packages/crl-ref`, joined in Phase 3 by `crates/crl-interpreter` on Node 24, Chromium, and `workerd`) produce **bit-identical** canonical bytes, digests, frontiers, outcomes, and rejection codes on all **18 mandatory golden vectors**:

| ID | Golden Vector | Scenario / Input | Mandatory Required Behavior |
| :--- | :--- | :--- | :--- |
| **`GV-01`** | **Principal derivation** | Fixed 1,952-byte ML-DSA-65 public key | Exact expected 32-byte digest `SHA-256("chronolog/principal/v1" \|\| pubKey[1952])` (`bstr(32)`). |
| **`GV-02`** | **Canonical transaction** | Non-circular `IntentBody` with `requiredSigners`, `ProposedIdentity`, `outputOrdinal` ref, and `U256` `bstr(32)` amounts | Identical Strict Ledger CBOR bytes, identical `txId`, identical `sigPayload`, and identical post-hash materialized output `ObjectId`s (float/non-canonical CBOR rejected). |
| **`GV-03`** | **Authored tie** | Two `'authored-crdt'` facts with identical `effectiveTimeMs` and distinct authors/IDs | Identical deterministic ordering `(effectiveTimeMs, principalId, factId)` across all evaluators. |
| **`GV-04`** | **Settled permutation** | `'settled-sequence'` batch `[F_later (authorTime=500), F_earlier (authorTime=100)]` + permuted copy `[F_earlier, F_later]` | Exact committed `(height, batchIndex)` execution order (`F_later` strictly before `F_earlier`, zero chronological re-sort); permuted batch fails `inputCommitment`. |
| **`GV-05`** | **Late authored transfer** | Valid transfer authored offline at `authorTime = 100n`, settled at `h = 2n` (`batch.effectiveTimeMs = 300n`) after `h = 1n` (`200n`) | Accepted (never dropped for early `authorTime`); committed `batch.effectiveTimeMs = 300n` governs acceptance and deadlines. |
| **`GV-06`** | **Authority revocation** | Batch `h = 1n` links `authorityCut@1n` (Alice authorized); Alice revoked at `authorityCut@2n`; batch `h = 2n` links `authorityCut@2n` | `h = 1n` stays accepted on replay (mismatched `authorityRoot` fails `AUTHORITY_EXECUTION_ROOT_MISMATCH`; retroactive withdrawal rejected); `h = 2n` deterministically rejects Alice. |
| **`GV-07`** | **Valid transfer** | Transfer consuming `ownedByPrincipal(alice)` `100 TEST_USD` creating `ownedByPrincipal(bob)` `70` + `ownedByPrincipal(alice)` `30` | Exact checked `U256` conservation (`100 === 70 + 30`), exact post-hash fresh/successor `ObjectId`s and versions, updated `objectsRoot` & `consumedRoot`. |
| **`GV-08`** | **Duplicate consumption** | Second `TransitionIntent` attempting to consume an `(objectId, version)` already present in `consumedRoot` | Deterministic rejection (`object:already_consumed`) with bit-identical pre/post `LedgerTopicState` (zero mutation). |
| **`GV-09`** | **Escrow initialization** | Funding `TransitionIntent` creating `sharedByPredicate('escrow', escrow_v1)` with `EscrowRedeemer.Init` and `SignedBilateralAgreement` | Verifies both Alice & Bob ML-DSA-65 signatures over `agreementDigest`, `deadlineMs > effectiveTimeMs`, exact locked `(TEST_USD, 100)`, and commits `O_escrow` under `objectsRoot`. |
| **`GV-10`** | **Authorized release** | `EscrowRedeemer.Release` with buyer/arbiter signature at `effectiveTimeMs < deadlineMs` creating 1 unencumbered `ownedByPrincipal(bob)` `100 TEST_USD` output | Accepted: `O_escrow` consumed, exact `O_bob` (`ownedByPrincipal(bob)`) created, and deterministic `OutboxRecord` (`effectKind: 'escrow.released'`) committed into `LedgerTopicState.outboxRoot`. |
| **`GV-11`** | **Two escrows, one payout → Rejected** | Double-satisfaction intent consuming two `100 TEST_USD` escrows payable to Bob while creating one `100 TEST_USD` output to Bob + `100 TEST_USD` to attacker (`P0.6`) | **Deterministically rejected** (`escrow:restricted_shape_violation` in Phase 0–1 restricted profile; `allocation:insufficient_unencumbered_payout` in general Phase 2+ composition) with zero state mutation. |
| **`GV-12`** | **Locked beneficiary output → Rejected** | `Release` (or `Refund`) paying `100 TEST_USD` into a predicate-encumbered (`ownedByPredicate` / `sharedByPredicate`) or `immutable` output instead of `ownedByPrincipal(beneficiary)` (`P0.6`) | **Deterministically rejected** (`escrow:encumbered_payout_rejected`) with zero state mutation. |
| **`GV-13`** | **Timeout refund** | Boundary test at `effectiveTimeMs = deadlineMs - 1n`, `deadlineMs`, and `deadlineMs + 1n` | At `effectiveTimeMs === deadlineMs`: `Release` rejected (`effectiveTimeMs < deadlineMs` strictly required) and `Refund` accepted (`effectiveTimeMs >= deadlineMs`), paying `ownedByPrincipal(buyer)` + `OutboxRecord`; at `deadlineMs - 1n` without seller auth: `Refund` rejected. |
| **`GV-14`** | **Missing CAS dependency** | Folding a valid transition when a required CAS or `@chronolog/prolly` node is absent from local store | Raises structured `FoldInterruptedError` (`reason: 'missing-content'`, exact missing hash) with **zero committed transition** and **never** a deterministic rejection. |
| **`GV-15`** | **Mid-batch interruption** | 6-fact settled batch under tight `perStatementMaxFuel` interrupted by missing CAS/Prolly node at `batchOffset = 3`, then hydrated and resumed via `BatchInterruptionCursor` | Facts `0..2` staged, `3..5` uncommitted, `settledHeight` unchanged during fault; after resume, bit-identical `DomainHeader`, `ExecutionFrontier`, and cumulative `statementFuelUsed` vs. uninterrupted fold. |
| **`GV-16`** | **Late collaborative edit** | Multi-domain log (`collab` `'authored-crdt'` + `escrow` `'settled-sequence'`); backdated offline edit rewinds `collab` after `escrow` funded `O_escrow` bound to `agreementDigest` | `domainStateRoot('collab')` changes while `domainStateRoot('escrow')`, `ExecutionFrontier('escrow')`, and `O_escrow.datum.agreementDigest` remain bit-for-bit unchanged. |
| **`GV-17`** | **Checkpoint continuation** | Export `chronolog-checkpoint/v3` at settled height `h`, cold-boot reader from checkpoint, and fold tail `(h, h']` | Bit-identical completed `ExecutionFrontier` (`domainStateRoot`, `inputFrontierHash`, `statementFuelUsed`) compared to full replay from genesis, while preserving `checkpoint-trusted` classification. |
| **`GV-18`** | **Unrelated execution root → Offline verification rejected** | Carol receives valid `h_1`/`h_2` Commit QCs + valid `ProllyProof` against a fabricated/unrelated `domainStateRoot = R_fake` (no matching replay and no valid `ExecutionQC` under a `committee-attested` policy) (`P0.12`) | **Offline verification deterministically rejected** (`export:unauthenticated_execution_root` / `claim:execution_unverified`) across all verifiers. |

*(Phase 4 adds the mandatory `[4n, 1n, 1n, 1n]` asymmetric weighted BFT conformance vector from §2.3 alongside `TS-01`–`TS-12` from [Spec 02 §6.3](02-TEMPORAL-SEMANTICS.md).)*

---

## 6. Canonical Repository & Workspace Layout (`/home/werg/chronolog-ledger`)

### 6.1 Upstream vs. Downstream Ownership Boundary

Per [`00-CHRONOLOG-REFACTORS.md`](00-CHRONOLOG-REFACTORS.md), `chronolog-ledger` remains a **separate downstream repository** pinned to explicit upstream `chronolog` revisions:

* **Upstream (`/home/werg/chronolog`):** Generic domain commitment isolation (`CR-2`), 32-byte `principalId` + sync Prolly hydrate/interrupt seam + typed value envelopes + `ProllyMissingNodeError` + `chronolog-checkpoint/v3` (`CR-3`), `VerifiedDomainInput` + batch-atomic folding + 3 frontiers + ordering modes (`CR-4`), per-domain `ClaimBundle`/`VerifiedClaim`/`AcceptancePolicy` (`CR-5`), float-free WASM + fixed bundled interpreter registry + extended `nanoda-lean4.wasm` + `chronolog-proof-cert/v2` (`CR-6`), dedicated binary CBOR settlement QC RPC (preserving `encodeLogWire`) + weighted Malachite on `DomainSettlementTracker` (`CR-7`), minimal `ProofBackend` interface (`CR-8`), and legacy v2 retirement (`CR-1`).
* **Downstream (`/home/werg/chronolog-ledger`):** Resource-oriented object/capability/escrow/allowance semantics, Strict Ledger CBOR + normative preimages, `CRL` formal language + `crates/crl-interpreter` (`crl-interpreter.wasm`), Universal Conservation Checker, `BilateralAgreementCore` & `CertifiedExport` profiles, Lean 4 / TLA+ models (`FM-1`–`FM-8`), the 18-vector conformance harness, and the Minimal Core Escrow Demo.

### 6.2 Single Canonical Lean 4 + Rust + TypeScript Directory Layout (`§4.7`)

There is **one** canonical directory layout for `/home/werg/chronolog-ledger` (specifically adopting **`formal/lean/`** for Lean 4, **`formal/tla/`** for TLA+, **`crates/crl-interpreter/`** for the single `#![no_std]` Rust WASM interpreter—matching [Spec 04](04-EXECUTABLE-TRANSITION-SEMANTICS.md) and superseding any earlier `rust/` draft path—and **`packages/`** for TypeScript):

```text
/home/werg/chronolog-ledger/
├── README.md
├── AGENTS.md
├── package.json                        # pnpm workspace (packages/*, conformance, examples/escrow-demo)
├── Cargo.toml                          # Rust workspace (members = ["crates/crl-interpreter"])
├── rust-toolchain.toml                 # Pinned Rust + wasm32-unknown-unknown toolchain (reproducible WASM)
├── docs/
│   ├── specs/                          # Active foundational specs 00–06
│   ├── reviews/                        # Pass-1 & Pass-2 architectural reviews
│   └── candidates/                     # Deferred Phase 5–7 research drafts
├── formal/
│   ├── lean/                           # Sole canonical Lean 4 project (Phase 0 reference model & FM-1..FM-8)
│   │   ├── lean-toolchain              # Pinned Lean 4 toolchain
│   │   ├── lakefile.toml               # Lake build manifest (library ChronologLedger + exe crl-oracle)
│   │   ├── ChronologLedger/
│   │   │   ├── Cbor.lean               # Strict Ledger CBOR & Normative Preimage Registry (Spec 00)
│   │   │   ├── Frontiers.lean          # InputFrontier, DomainHeader, ExecutionFrontier, CertifiedFrontier (Spec 02)
│   │   │   ├── Evidence.lean           # ClaimBundle, VerifiedClaim, AcceptancePolicy (Spec 01)
│   │   │   ├── Resources.lean          # U256, OwnershipGuard, VersionedObject, LedgerTopicState, Conservation (Spec 03)
│   │   │   ├── CrlAst.lean             # Total bounded CRL AST, Ty (incl. OutcomeTy), static typing (Spec 04)
│   │   │   ├── CrlEval.lean            # Structurally total evaluator + exact cumulative cost semantics (Spec 04)
│   │   │   ├── EscrowV1.lean           # Canonical escrow_v1 (Init | Release | Refund) + restricted shape (Spec 03/04)
│   │   │   ├── SettlementQc.lean       # Binary CBOR SettlementQC, u128 weights, CertifiedExport opening (Spec 06)
│   │   │   └── Theorems.lean           # FM-1..FM-8 proofs (restricted Ph 0-1 + general Ph 2+) & nanoda targets
│   │   ├── Oracle/Main.lean            # `lake exe crl-oracle` CLI for 18 golden vectors & differential CI
│   │   └── scripts/export-nanoda.sh    # Deterministic Lean export builder for extended nanoda-lean4.wasm
│   └── tla/                            # Sole canonical TLA+ safety & recovery specifications
│       ├── ThreeFrontierProgression.tla
│       ├── TwoReplicaRecoveryAndPrefixSafety.tla  # Mandatory P0.17 two-replica dispatch-independence model
│       ├── MixedDomainIsolation.tla
│       └── EpochRollover.tla           # Dual-quorum rollover & weighted BFT exclusivity (FM-2b)
├── crates/
│   └── crl-interpreter/                # Sole canonical Rust crate: float-free #![no_std] WASM interpreter (Phase 3)
│       ├── Cargo.toml                  # wasm32-unknown-unknown, -C target-feature=-simd128, zero floats
│       └── src/
│           ├── lib.rs                  # Fixed ABI entrypoints for CR-6 bundled interpreter slot
│           ├── cbor.rs                 # Strict Ledger CBOR decoder (zero floats, bstr(32) U256)
│           ├── eval.rs                 # Bounded CRL evaluator matching formal/lean/ChronologLedger/CrlEval.lean
│           └── conservation.rs         # Independent Stage 4 U256 conservation & Stage 5d allocation checker
├── packages/
│   ├── core/                           # Pure Tier-1 TS: Strict Ledger CBOR, preimages, ClaimBundle/AcceptancePolicy,
│   │                                   # BilateralAgreementCore, CertifiedExport, SettlementQC verifier
│   ├── crl-ref/                        # Pure Tier-1 TS reference evaluator (@chronolog-ledger/crl-ref) for Phase 0 & FM-7
│   └── runtime/                        # Integration onto @chronolog/kernel, DomainFoldEngine, DomainSettlementTracker,
│                                       # @chronolog/prolly, bindLogEffects/effect-release/effect-delivery, extended nanoda
├── conformance/                        # Shared 18 golden vectors + 3-way differential harness & benchmarks
│   ├── vectors/                        # GV-01..GV-18 canonical CBOR fixtures + [4,1,1,1] weighted BFT vector
│   └── runners/                        # Node 24, Chromium (Playwright), and real Cloudflare workerd runners
└── examples/
    └── escrow-demo/                    # The Sharpest Minimal Core end-to-end demonstration (Phase 4)
        ├── collab-domain/              # Domain 1: offline QuickJS-NG + SQLite-CAS purchase agreement + provenance
        ├── escrow-domain/              # Domain 2: settled-sequence escrow_v1 + 4-val ML-DSA-65 Malachite
        ├── workspace-ui/               # createLiveView per-domain mixed-evidence UI + durable OutboxRecord sink
        └── carol-verifier/             # Standalone offline 3rd-party verifier (Option A replay + Option B ExecutionQC)
```
