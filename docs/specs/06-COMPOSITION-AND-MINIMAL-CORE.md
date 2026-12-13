# 06 — Composition Across Sovereign Authorities & The Sharpest Minimal Core

**Status:** Active Foundational Specification (Working Draft — pre-Phase 0)  
**Central Question:** *Under what conditions may one authority rely on another, and what is the sharpest minimal core + evidence-gated Phase 0–7 roadmap?*  
**Companion Specifications:** [`00-CHRONOLOG-REFACTORS.md`](00-CHRONOLOG-REFACTORS.md) · [`01-COMPUTATION-AND-EVIDENCE.md`](01-COMPUTATION-AND-EVIDENCE.md) · [`02-TEMPORAL-SEMANTICS.md`](02-TEMPORAL-SEMANTICS.md) · [`03-RESOURCES-AND-AUTHORITY.md`](03-RESOURCES-AND-AUTHORITY.md) · [`04-EXECUTABLE-TRANSITION-SEMANTICS.md`](04-EXECUTABLE-TRANSITION-SEMANTICS.md) · [`05-AUTHENTICATED-STATE-AND-WITNESSES.md`](05-AUTHENTICATED-STATE-AND-WITNESSES.md)  
**Upstream Foundations:** [SHARING.md](file:///home/werg/chronolog/docs/SHARING.md) · [FINALITY_DESIGN.md](file:///home/werg/chronolog/docs/FINALITY_DESIGN.md) · [proofs/sequence/README.md](file:///home/werg/chronolog/proofs/sequence/README.md) · [protocols/src/bft.rs](file:///home/werg/chronolog/protocols/src/bft.rs)

> **Working-Draft Naming Policy:** Per [`00-CHRONOLOG-REFACTORS.md`](00-CHRONOLOG-REFACTORS.md#4-shared-naming-conventions-for-specs-0106), no wire tag or binary identifier in this document is frozen until backed by executable Lean 4 + TypeScript reference semantics and golden CBOR conformance vectors (Phase 0).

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
| **Execution-engine coupling:** Log `B` must host log `A`'s reducer runtime, fuel rules, and schema versions to interpret `A`'s state. | Log `B` checks only a small, fixed-format claim, a `@chronolog/prolly` witness, and `ClaimEvidence`—zero foreign reducer execution. |
| **Witness & disclosure bloat:** Proving an arbitrary foreign query often discloses complete history or unrelated topics. | A source exports one narrow, self-contained statement (e.g., digest `D` committed, escrow `E` funded, resource `R` locked) with an O(log N) prolly inclusion witness. |
| **Prefix-stability violation:** Ambient foreign observations mutate asynchronously after a consuming domain settles. | Closed settled domains admit exports solely as explicit authenticated input facts, keeping execution self-contained forever. |
| **Blurred authority:** Implicit foreign reads obscure whose governance, availability, or recovery rules the consumer just trusted. | Every relied-upon export is gated by an explicit destination `AcceptancePolicy` over the export's `ClaimEvidence`. |

Representative narrow certified statements include:

* `agreement-committed` — *"Agreement document digest `D` was mutually signed by `{principalA, principalB}` at authority cut `H`."*
* `escrow-funded` — *"Escrow object `E` was funded with `100` units of resource `R` bound to agreement digest `D`."*
* `resource-locked` — *"Resource object `O` (version `v`, quantity `q` of `R`) was locked for destination `(targetLogId, targetDomainId)` under unlock policy `U`."*
* `transition-accepted` — *"Transition `T` was accepted and settled at `InputFrontier` height `h`, epoch `e`."*

### 1.2 Working `CertifiedExport` Schema

Every `CertifiedExport` is encoded in canonical deterministic CBOR (no floats, sorted map keys, raw `bstr` for hashes/signatures):

```ts
export type Bytes32 = Uint8Array // exact 32 bytes

export interface CertifiedExportCore {
  readonly format: 'chronolog-certified-export/v0' // working tag; frozen at Phase 0
  readonly sourceLogId: Bytes32                    // genesis or branch hash of source log
  readonly sourceDomainId: string                  // isolated domain within sourceLogId (CR-2)
  readonly claimType:
    | 'agreement-committed'
    | 'escrow-funded'
    | 'resource-locked'
    | 'transition-accepted'
    | (string & {})                                // namespaced custom claim URI
  readonly payloadDigest: Bytes32                  // SHA-256("chronolog/export-payload/v0" || cbor(payload))
  readonly targetAudience?: {                      // optional recipient binding (SHARING.md)
    readonly targetLogId?: Bytes32
    readonly targetDomainId?: string
  }
  readonly stateKey: Uint8Array                    // exact @chronolog/prolly key opened by prollyProof
  readonly expiresAtHeight?: bigint                // optional source/target validity horizon
}

export interface CertifiedExport {
  readonly core: CertifiedExportCore
  readonly exportId: Bytes32                       // SHA-256("chronolog/certified-export/v0" || cbor(core))
  readonly payload?: Uint8Array                    // optional inline canonical CBOR payload (<= 16 KiB)
  readonly prollyProof: ProllyProof                // Spec 05 @chronolog/prolly inclusion/absence witness
  readonly evidence: ClaimEvidence                 // Spec 01 8-dimensional evidence + verifiable artifacts
}
```

#### Deterministic Verification Procedure (`verifyCertifiedExport`)

Given `(exportObj, destinationPolicy, verifierCtx)`:

1. **Canonical & structural checks:** Verify canonical CBOR encoding, recompute `exportId` from `core`, check `payload` against `core.payloadDigest` if present, and enforce bounded witness depth/size (per Spec 05).
2. **Audience & context binding:** If `core.targetAudience` is present, verify `targetLogId` and/or `targetDomainId` match the consuming domain (preventing cross-application replay of an export intended for a different counterparty).
3. **Evidence verification (`ClaimEvidence`):** Independently verify `exportObj.evidence`:
   * Confirm `evidence.subject.logId === core.sourceLogId` and `evidence.subject.domainId === core.sourceDomainId`.
   * Verify the underlying cryptographic justification required by `evidence.ordering` and `evidence.computation` (e.g., verify the binary CBOR ML-DSA-65 quorum certificate against the pinned/recognized committee for `(sourceLogId, sourceDomainId, ordering.epoch)`, replay the disclosed input closure, or invoke the pinned `ProofBackend.verify`).
4. **State witness verification (`@chronolog/prolly`):** Run `verifyProllyProof(exportObj.prollyProof, evidence.subject.domainStateRoot)` to confirm that `core.stateKey` maps to a canonical record committing `(core.claimType, core.payloadDigest)` (or, for absence claims, provably has no entry).
5. **Destination `AcceptancePolicy` check:** Evaluate `destinationPolicy(exportObj.evidence, exportObj.core)`—verifying required `faultModel`, `computation` assurance, `availability`, `disclosure`, `stability`, `freshness`, and source governance trust roots.
6. **Fault vs. Rejection discipline:** Missing optional CAS payload bytes or unconfigured local verifier assets raise `HostFaultError` / `pending`; invalid signatures, bad prolly paths, mismatched digests, or policy mismatches return a deterministic rejection code (`export:invalid_signature`, `export:bad_prolly_proof`, `export:policy_rejected`, `export:audience_mismatch`).

### 1.3 Explicit Admission into Closed Settled Domains (`closedEnvironment` / `executionEnvironment: 'on-log'`)

Chronolog's [FINALITY_DESIGN.md](file:///home/werg/chronolog/docs/FINALITY_DESIGN.md#L93-L115) establishes a hard theorem: **settled membership alone cannot make computation prefix-stable if reducers can read ambient external observations.** Accordingly, `SettlementContract.closedEnvironment = true` (upstream `executionEnvironment: 'on-log'`) permanently forbids `ctx.observe()`, external mount queries, and host-provided context callbacks inside settled folds.

**Composition Rule for Closed Settled Domains:**

* Foreign `CertifiedExport`s **NEVER** enter a closed settled domain through ambient queries or background observation caches.
* To influence a closed settled domain, a `CertifiedExport` MUST be **explicitly included as authenticated input data** inside a signed operation or `TransitionIntent` (e.g., `TransitionIntent.certifiedExports: CertifiedExport[]`) settled into the consuming domain's `InputFrontier`.
* During `DomainFoldEngine` execution of that settled batch:
  1. The domain resolves its own pinned `AcceptancePolicy` and source trust anchors (e.g., recognized source `logId`, committee key set, or governance root) strictly from its local `authority` domain at the batch's `authorityHeight`.
  2. The kernel runs `verifyCertifiedExport` purely deterministically over the included bytes (using only pinned on-log trust anchors and bounded `SovereignFuelMeter` accounting).
  3. On success, the verified `(exportId, sourceLogId, sourceDomainId, claimType, payloadDigest)` tuple is passed as immutable read-only input to the `CRL` transition predicate; on failure, the `TransitionIntent` deterministically rejects.
  4. Once settled, the exact `CertifiedExport` bytes remain part of the consuming domain's CAS closure. Any replica or cold auditor replaying the domain years later reproduces the identical `ExecutionFrontier` with **zero network access to the source log**, preserving bit-for-bit `stability: 'prefix'`.

By contrast, open collaborative domains (`'authored-crdt'`) and workspace UIs (`createLiveView`) MAY read and display un-admitted `CertifiedExport`s live alongside local drafts, rendering their `ClaimEvidence` and `AcceptancePolicy` status explicitly to the user.

### 1.4 Taxonomy of Cross-Authority Trust Relationships

Shared codecs (`CertifiedExport`, `@chronolog/prolly`, `ClaimEvidence`) do **not** collapse distinct trust architectures into one model. Every cross-authority integration MUST explicitly classify which relationship applies across the four independent boundaries (Governance, Execution, Agreement, Disclosure):

| Relationship | Ultimate Settlement Authority | Governance / Execution / Agreement / Disclosure | Data Availability Obligation | Economic Recognition & Recovery |
| :--- | :--- | :--- | :--- | :--- |
| **Sovereign Peer** | The peer's own accepted governance & consensus contract. | All 4 boundaries independent of the consumer. | Consumer only needs the `CertifiedExport` bytes; source history retention is source's responsibility. | Consumer accepts peer claims strictly via local `AcceptancePolicy`; neither peer can force state transitions on the other. |
| **Rollup** *(Phase 7)* | **Parent-enforced** transition validity, ordering, and settlement rules. | Child governance/execution constrained by parent verifier; parent enforces agreement & exit. | Complete child batch data published on parent (full public reconstruction). | Publishing a checkpoint to a parent creates only an *anchor*; rollup status requires parent-enforced validity/dispute & unilateral exit. |
| **Validium** *(Phase 7)* | Parent-enforced transition validity + **external DA** assumptions. | Parent enforces validity proofs; DA & disclosure stay off-parent. | External DA committee or local possession; users cannot exit if DA fails. | Explicitly carries external DA dependency in `ClaimEvidence.availability`; weaker exit guarantee than a rollup. |
| **Private Side Log** | The side log's encrypted authority & key-group consensus model. | Strict confidentiality boundary (`privateLog` / encrypted key-group domains). | Encrypted group members retain private history; public peers see only disclosed exports. | Interacts with public domains via selective-disclosure `CertifiedExport`s or pre-funded `EscrowAllowance`s; never leaks private history. |
| **Application / Audit Fork** | Independent successor genesis governance (unrestricted child rewrite per `FORKS.md`). | Shared authenticated ancestry up to fork cut; divergent governance & execution afterward. | Fork origin pins exact source history manifest. | **No automatic economic recognition.** Reproducing a balance sheet in a fork never duplicates externally redeemable claims (see below). |
| **Recognized Economic Authority** | Designated issuance / redemption / migration authority pinned in resource policy (Spec 03). | Explicit separation of `ResourceId`, `IssuanceAuthority`, `RedemptionAuthority`, and `RecognizedSettlementHistory`. | Must retain verifiable lineage back to recognized issuance or authorized migration. | Economic authority moves across logs/forks **only** through an explicit authorized migration or pre-specified settlement recovery rule. |
| **Replica** | Same `logId`, same pinned rules, same settlement contract. | Identical across all 4 boundaries. | Local full or checkpoint-tailed copy of the same domain. | Not cross-authority composition; independent verification of the exact same authority. |

---

## 2. Fixed-Committee ML-DSA-65 Settlement & Binary CBOR Evidence (`CR-7`)

### 2.1 Fixed Committees First (`n = 4, 7, 13` on `Malachite` WASI + `DomainSettlementTracker`)

Phases 0–4 deliberately separate **Byzantine agreement engineering** from **permissionless stake economics**:

* **Starting Committee Sizes:** Fixed ML-DSA-65 committees of **`n = 4`** (`f = 1`, quorum `3`), **`n = 7`** (`f = 2`, quorum `5`), and **`n = 13`** (`f = 4`, quorum `9`).
* **Unified Attachment (`CR-1` + `CR-7`):** Attach Chronolog's existing deterministic `Malachite` Tendermint WASI reactor ([protocols/src/bft.rs](file:///home/werg/chronolog/protocols/src/bft.rs)) directly to `DomainSettlementTracker` ([consensus-state.ts](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts)), preserving:
  * Durable signing journals (`DurableBftState`) and strict durability fences before publishing votes/proposals;
  * Exact Tendermint threshold semantics: a **polka** / commit decision requires strictly `> 2/3` of voting weight (`3 * weight > 2 * totalWeight`), kept strictly distinct from the `> 1/3` honest-observation threshold used for round-skipping;
  * Structured `EquivocationEvidence` emitted directly into `DomainSettlementTracker` (`deposedEquivocations`) on conflicting same-epoch, same-height signatures.
* **Weighted Voting Hooks Ready (Zero PoS Economics Yet):** Per `CR-7`, both `BftHost` and `DomainSettlementTracker` parameterize committees with explicit integer `u64` weights (`weights: Map<PrincipalId, bigint>`, defaulting to `1n` per member in Phases 0–4) and commit a canonical **participation bitfield** in settlement statement metadata. When Phase 6 introduces stake-weighted epochs, the consensus core and binary certificate schema require zero structural rewrite.
* **Explicit Reconfiguration & Recovery:**
  1. **Scheduled Epoch Rollover:** A transition statement embeds the complete successor `SettlementContract`. Activation requires **both** a valid commit quorum from the old committee AND a separate readiness quorum from the successor committee over the exact same statement hash.
  2. **Crash & State-Transfer Recovery:** Restarting validators recover from durable `BftDecisionAnchor` certificates (original signed proposal + `> 2/3` precommits, never a bare `decided` boolean) and `chronolog-checkpoint/v3` domain checkpoints.
  3. **Recovery Fences & Takeover Clauses:** Ordinary protocol continuation is kept strictly separate from emergency governance recovery (`takeoverClause`). Settled resource domains releasing irreversible effects set `protectCertifiedPrefix: true`, forbidding any weaker governance or timed standby takeover from rewriting an already certified prefix. Timed standby takeovers are evaluated exclusively against the verifier's local clock (`nowMs - anchor.time >= timedDelayMs`).

### 2.2 Binary CBOR Quorum Certificates (`CR-7`) & Bandwidth Reality

A raw ML-DSA-65 (FIPS 204) signature is **3,309 bytes**. Serializing quorum certificates as hex strings in JSON doubles signature bytes (`6,618` ASCII bytes per signature) plus framing overhead, pushing a 256-validator dual quorum certificate to **2,295,364 bytes**—exceeding Chronolog's 2 MiB canonical message limit ([2026-12-13-gpt-astra-6.3-review.md §17](../reviews/2026-12-13-gpt-astra-6.3-review.md#L956-L973)).

Under `CR-7`, settlement statements and quorum certificates serialize in **canonical binary CBOR**:

* Signatures are raw CBOR `bstr` (3,309 bytes + 3-byte CBOR length header = **3,312 bytes**).
* Signers are identified by a compact **committee bitfield** (or 2-byte sorted member indices into the epoch's pinned `committee` list keyed by 32-byte `principalId`), eliminating repeated 1,952-byte public keys on the wire.
* Statement header, frontier hashes, and participation metadata add ~280 bytes fixed overhead.

| Validators (`n`) | Faults (`f`) | Equal-Weight Quorum (`⌊2n/3⌋+1`) | Single Binary CBOR Cert (`CR-7`) | Dual Rollover Binary CBOR (`CR-7`) | Legacy Dual Hex-JSON (Astra §17) | Wire Reduction |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **4** *(Minimal Core)* | 1 | 3 | **~10.2 KB** | **~20.4 KB** | ~40.5 KB | **~2.0×** |
| **7** *(Phase 4)* | 2 | 5 | **~16.9 KB** | **~33.7 KB** | ~67.4 KB | **~2.0×** |
| **13** *(Phase 4)* | 4 | 9 | **~30.1 KB** | **~60.2 KB** | ~121.1 KB | **~2.0×** |
| 16 | 5 | 11 | ~36.8 KB | ~73.5 KB | 147,844 B | **2.01×** |
| 64 | 21 | 43 | ~142.8 KB | ~285.5 KB | 577,348 B | **2.02×** |
| 128 | 42 | 86 | ~285.2 KB | ~570.4 KB | 1,154,494 B | **2.02×** |
| 256 | 85 | 171 | ~566.8 KB | ~1,133.6 KB | 2,295,364 B *(>2 MiB!)* | **2.02×** |

For our Phase 4 committees (`n = 4, 7, 13`), a complete binary CBOR quorum certificate is **10–30 KB**—smaller than a single compressed web image—and verifies in a few milliseconds on Node, Chromium, and `workerd` with **zero prover cluster on the consensus critical path**.

**Phase 4 Benchmark Requirement:** Before closing Phase 4, the benchmark harness MUST measure end-to-end wire sizes (statement + receipt delta + binary CBOR quorum cert), verification CPU time on Node/Chromium/`workerd`, storage amplification over 10,000 settled heights, and full epoch-reconfiguration + crash-recovery traffic.

### 2.3 Explicit Post-Quantum Posture & Deferred Proof Compression (`CR-8`)

We keep Chronolog's pure post-quantum baseline intact while separating cryptographic roles so each can evolve cleanly:

| Role | Phases 0–4 Baseline | Phase 5+ Evolution Path |
| :--- | :--- | :--- |
| Long-lived identities & authority | ML-DSA-65 (FIPS 204), indexed by 32-byte `principalId` | Retained as root identity baseline |
| User `TransitionIntent` auth | Raw ML-DSA-65 | Retained; optional client-side ZK in Phase 5+ |
| Validator consensus voting | Raw ML-DSA-65 in binary CBOR (`CR-7`) | Raw votes per height + optional periodic compressed checkpoints |
| Checkpoint & export certification | Raw ML-DSA-65 quorum cert + `@chronolog/prolly` witness | Optional transparent PQ proof via `ProofBackend` (`CR-8`) |
| Confidentiality / private domains | ML-KEM-768 (FIPS 203) + `hkdf-aes-256-gcm` | Retained (existing Chronolog Key-Tagged TreeKEM) |
| Proof-system commitments | Not on value-bearing critical path | Pluggable `ProofBackend` (Plonky3 / WHIR / custom bounded prover) |

#### Honest Baseline: Upstream `proofs/sequence/` Qualification

Chronolog already ships a qualified transparent STARK pipeline in [proofs/sequence/README.md](file:///home/werg/chronolog/proofs/sequence/README.md) (`proofs/sequence/qualification.json`) using pinned RISC Zero guest images:

| Recorded Metric | Existing Upstream `proofs/sequence/` Baseline |
| :--- | ---: |
| Authentication receipt size | 223,765 bytes (~218.5 KB) |
| Projection receipt size | 224,537 bytes (~219.3 KB) |
| Warm Node.js verification | 302 ms |
| Warm Chromium verification | 126 ms |
| Warm Cloudflare `workerd` verification | 90 ms |
| Cold Cloudflare `workerd` verification | 239 ms |

*Notice the engineering implication:* For committees up to `n = 64` (143 KB binary CBOR cert), **raw ML-DSA-65 binary CBOR quorum certificates are both smaller and faster to verify than a ~224 KB STARK receipt.** Proof compression pays off only for large committees (`n >= 128`), multi-epoch light-client chains, or privacy-preserving execution proofs—confirming that deferring STARK compression to Phase 5 behind `CR-8`'s `ProofBackend` interface is strictly optimal.

#### Mandatory Cryptographic Admission Gate for Phase 5 Proof Backends

1. **No silent security promotion:** The upstream RISC Zero sequence backend explicitly documents a soundness target lower than ML-DSA-65's security category; `ProofBackend` records `securityProfile` and `soundnessModel` explicitly and NEVER silently promotes it to 128-bit PQ.
2. **Reviewed QROM + BHT security argument required before value movement:** Before any transparent STARK/IOP backend (Plonky3, WHIR, or custom bounded `CRL` transition prover) may authorize economic value movement or cross-authority settlement, it MUST pass an independently reviewed concrete security analysis for one fixed parameter set that separates:
   * Interactive IOP soundness error,
   * Classical non-interactive Fiat–Shamir soundness,
   * **Quantum Random Oracle Model (QROM)** Fiat–Shamir soundness,
   * **Brassard–Høyer–Tapp (BHT)** quantum collision bounds on hash-based commitments ($O(2^{n/3})$ quantum collision vs. $O(2^{n/2})$ classical),
   * Knowledge soundness, recursive composition error, and (if shielding witnesses) zero-knowledge hiding.

---

## 3. The Sharpest Minimal Core (Defining End-to-End Demonstration)

The Sharpest Minimal Core validates our entire architectural thesis—**Path A (universal local-first runtime) + Path B (resource-oriented selective-consensus core + directly-interpreted Lean-verified `CRL`)**—with zero premature blockchain machinery.

### 3.1 Exact Scope Boundary

| Included in the Minimal Core (Phases 0–4) | Explicitly Excluded |
| :--- | :--- |
| Two independently governed domains (demonstrable on two sovereign logs or two isolated domains via `CR-2`) | Economic PoS, staking, inflation, or correlated slashing |
| Domain 1 (`collab`): `'authored-crdt'` offline workspace (QuickJS-NG + SQLite-CAS) | Native currency / EIP-1559 fee markets / storage rent |
| Domain 2 (`escrow`): `'settled-sequence'` / `'causal-object'` resource domain (`crl-interpreter.wasm`) | General contract compilers (dual Lean/Rust toolchains) |
| One fungible test resource (`TEST_USD`), one `CRL` escrow predicate + independent Conservation Checker | Synchronous reentrant contract calls |
| Fixed 4-validator ML-DSA-65 Malachite committee with binary CBOR quorum certs (`CR-7`) | Threshold-encrypted mempools & FOCIL |
| `@chronolog/prolly` authenticated state + `CertifiedExport` + `ClaimEvidence` / `AcceptancePolicy` | General zkVMs, shielded pools, & optimistic bisection games |
| `createLiveView` mixed-evidence UI + `bindLogEffects` durable `VerifiedEffectRelease` | Arbitrary cross-log token bridges |
| Third-party offline verification (`nanoda-lean4.wasm` + `verifyProllyProof` + CBOR quorum cert) on Node, Chromium, `workerd` | Constitutional Mainnet launch configuration |

### 3.2 End-to-End Architecture & Sequence

```mermaid
sequenceDiagram
    participant Alice as "Alice (Offline Device)"
    participant Bob as "Bob (Offline Device)"
    participant Collab as "Domain 1: collab (authored-crdt)"
    participant Escrow as "Domain 2: escrow (4-val ML-DSA-65 BFT)"
    participant Sink as "External Fulfillment Sink"
    participant Carol as "Carol (Offline 3rd-Party Verifier)"

    Note over Alice,Collab: Step 1 — Offline collaborative drafting & mutual digest D
    Alice->>Collab: Offline edits + sign approval(D)
    Bob->>Collab: Offline edits + sign approval(D)
    Collab-->>Alice: CertifiedExport(agreement-committed, D, prollyProof, ClaimEvidence)

    Note over Alice,Escrow: Step 2 — Digest-bound escrow funding (closedEnvironment: true)
    Alice->>Escrow: TransitionIntent(consume O_alice, include CertifiedExport(D), create O_escrow)
    Escrow->>Escrow: Malachite 3/4 ML-DSA-65 settle h_1 + crl-interpreter.wasm + Conservation Checker
    Escrow-->>Alice: CertifiedExport(escrow-funded, D, R_1, binary CBOR quorum cert)

    Note over Alice,Bob: Step 3 — Workspace UI (createLiveView + AcceptancePolicy)
    Collab-->>Bob: POLICY_DRAFT_LOCAL (Provisional doc D)
    Escrow-->>Bob: POLICY_BFT_PREFIX (Settled escrow 100 TEST_USD -> D)

    Note over Bob,Escrow: Step 4 — Late offline edit leaves escrow bit-for-bit invariant
    Bob->>Collab: Offline edit -> new doc digest D' != D (domainStateRoot collab changes)
    Note right of Escrow: domainStateRoot(escrow) stays R_1; O_escrow still binds exact digest D

    Note over Alice,Sink: Step 5 — Authorized release & durable VerifiedEffectRelease
    Alice->>Escrow: TransitionIntent(consume O_escrow, create O_bob, emit release effect)
    Escrow->>Escrow: Malachite 3/4 ML-DSA-65 settle h_2 -> domainStateRoot = R_2
    Escrow->>Sink: bindLogEffects + POLICY_SETTLED_EFFECT -> VerifiedEffectRelease

    Note over Escrow,Carol: Step 6 — Independent offline verification (Node / Chromium / workerd)
    Escrow-->>Carol: Bundle (~35 KB): CertifiedExport + ProllyProof + CBOR QC + nanoda ProofCert
    Carol->>Carol: Verify ML-DSA-65 QC + verifyProllyProof + nanoda-lean4.wasm (zero log history)
```

### 3.3 Step-by-Step Protocol Trace

#### Step 1 — Offline Collaborative Agreement (`collab`, `'authored-crdt'`, QuickJS-NG + SQLite-CAS)
* Alice (`principalA`) and Bob (`principalB`) draft and revise a purchase agreement while disconnected on local devices running `LogApplicationSession` / `DomainFoldEngine` with `orderingMode: 'authored-crdt'` and `faultModel: { kind: 'none', revisable: true }`.
* When their devices reconnect, facts merge deterministically under `(authorTimestampMs, principalId, factId)`. Both sign an approval fact recording canonical agreement digest:
  `D = SHA-256("chronolog/agreement/v0" || cbor(agreementDoc))` at authority cut `H_auth`.
* `collab` constructs a narrow `CertifiedExport`:
  * `claimType: 'agreement-committed'`
  * `payloadDigest: D` (inline payload: `{ agreementDigest: D, signers: [principalA, principalB], authorityHeight: H_auth }`)
  * `prollyProof`: `@chronolog/prolly` inclusion proof opening `agreements/<D>` under `domainStateRoot('collab')`
  * `evidence`: `ClaimEvidence` recording `ordering.mode = 'authored-crdt'`, `computation = 'locally-replayed'`, `stability = 'provisional'`, plus both ML-DSA-65 approval signatures.

#### Step 2 — Settled Digest-Bound Escrow Funding (`escrow`, `crl-interpreter.wasm`, Fixed 4-Validator ML-DSA-65 Malachite Committee)
* `escrow` runs with `closedEnvironment: true`, a fixed 4-validator ML-DSA-65 Malachite `SettlementContract` (`threshold = 3`, `protectCertifiedPrefix: true`), and a sealed `CRL` escrow predicate `P_escrow` (whose canonical AST CAS hash is bound to a `nanoda-lean4.wasm` proof certificate proving conservation and release authorization).
* Alice submits a signed `TransitionIntent` to `escrow`:
  * **Consumed input:** Alice's owned `VersionedObject` `O_alice` (`100 TEST_USD`, `kind: 'owned'`, `owner: principalA`, version `v1`).
  * **Explicit foreign input:** `certifiedExports: [exportAgreementD]` (admitted explicitly into the `InputFrontier`, never fetched via an ambient query).
  * **Proposed output:** Shared `VersionedObject` `O_escrow` (`100 TEST_USD`, `kind: 'shared'`, `predicateHash: hash(P_escrow)`, datum `{ agreementDigest: D, depositor: principalA, beneficiary: principalB, arbiter: principalC, status: 'funded' }`).
* The 4-validator committee settles the batch at height `h_1` via Malachite, producing a ~10.2 KB binary CBOR quorum certificate (3/4 ML-DSA-65 precommits) and advancing `InputFrontier('escrow')`.
* Each replica folds `h_1` via `DomainFoldEngine`:
  1. Verifies `exportAgreementD` deterministically against `escrow`'s pinned `AcceptancePolicy` (verifying Alice's & Bob's ML-DSA-65 approvals and `prollyProof`).
  2. Executes `P_escrow` inside the statically precompiled float-free **`crl-interpreter.wasm`** under `SovereignFuelMeter`.
  3. Runs the independent **Conservation Checker** (`sum(consumed TEST_USD) === 100 === sum(created TEST_USD)`, exclusive consumption of `O_alice`).
  4. Commits `O_escrow` into `escrow`'s `@chronolog/prolly` state tree, producing `ExecutionFrontier('escrow')` root `R_1` and `CertifiedFrontier('escrow')`.

#### Step 3 — Mixed-Evidence Workspace UI (`createLiveView` + `AcceptancePolicy`)
* The application UI binds `createLiveView` to both `collab` and `escrow` with explicit `AcceptancePolicy` gates:
  * **Document pane (`POLICY_DRAFT_LOCAL`):** Renders the live collaborative document and displays its `ClaimEvidence` badge (*Local / Eventual · Revisable · Current Digest `D`*).
  * **Escrow pane (`POLICY_BFT_PREFIX`):** Renders `O_escrow` (`100 TEST_USD` locked for `principalB`), explicitly checks `O_escrow.datum.agreementDigest === currentDocDigest` (displaying *Matches Settled Agreement `D`*), and surfaces inspectable committee evidence (epoch, height `h_1`, 3/4 ML-DSA-65 quorum, `domainStateRoot('escrow') = R_1`).

#### Step 4 — Invariance Under Late Offline Collaborative Edits
* Bob goes offline, edits the purchase agreement text (altering delivery terms), and later reconnects.
* `collab` deterministically rewinds and re-folds its `'authored-crdt'` suffix: its live document digest becomes `D' ≠ D` and `domainStateRoot('collab')` changes.
* **Verified Invariance:**
  * `domainStateRoot('escrow')` stays **bit-for-bit `R_1`** (guaranteed by `CR-2` domain commitment isolation and `closedEnvironment: true`).
  * `O_escrow` continues to commit exact agreement digest `D`, unaffected by `collab`'s rewrite.
  * `createLiveView` immediately flags the mismatch in the UI: *Live draft (`D'`) differs from settled escrow agreement (`D`)*.

#### Step 5 — Authorized Release & Durable External Effect (`bindLogEffects` + `AcceptancePolicy`)
* Upon delivery under agreement `D`, Alice (or mutual Alice+Bob / arbiter per `P_escrow`'s release clause) signs a `TransitionIntent` consuming `O_escrow` (`v1`), creating Bob's exclusively owned successor object `O_bob` (`100 TEST_USD`, `kind: 'owned'`, `owner: principalB`), and appending an effect release record (`effectId = ctx.effectId('escrow-release', 0)`, destination `'fulfillment-webhook'`, payload `{ escrowId, agreementDigest: D, beneficiary: principalB, amount: 100 }`).
* The 4-validator Malachite committee settles height `h_2`, `crl-interpreter.wasm` verifies `P_escrow` release authorization, the Conservation Checker verifies exclusive consumption of `O_escrow` and `100 == 100` value conservation, and `domainStateRoot('escrow')` advances to `R_2`.
* `bindLogEffects` / `deliverEffects` evaluates **`POLICY_SETTLED_EFFECT`** (`faultModel: 'tendermint-bft'`, `stability: 'prefix'`, `computation: 'locally-replayed'`, `availability: 'local-complete'`, release transition accepted in `h_2`) and emits a durable, idempotent **`VerifiedEffectRelease`** (`chronolog-verified-effect-release`) to the external sink, persisted with a crash-safe local delivery cursor.

#### Step 6 — Independent Third-Party Offline Verification (Carol on Node, Chromium, and `workerd`)
* Carol never joined the workspace and holds **zero prior log history**. She receives one self-contained ~30–45 KB verification bundle:
  1. `CertifiedExport` (`claimType: 'transition-accepted'` / `'escrow-released'`) referencing `O_escrow`, `O_bob`, and exact agreement digest `D`.
  2. `@chronolog/prolly` state witness (`ProllyProof`) proving `O_escrow` is consumed and `O_bob` (`100 TEST_USD`, owner `principalB`) exists under `R_2`.
  3. Binary CBOR ML-DSA-65 quorum certificate (~10.2 KB) for `h_2` + pinned `escrow` genesis/epoch committee anchor.
  4. `chronolog-proof-cert/v1` binding `P_escrow`'s canonical `CRL` AST CAS hash to its exported Lean 4 theorem (`conservation` + `authorized_release`).
* Completely offline—executing the exact same Tier-1 pure JS + statically precompiled WASM bundle on **Node.js, Chromium, and Cloudflare `workerd`**—Carol:
  1. Verifies the 3/4 ML-DSA-65 binary CBOR quorum certificate against the committee anchor;
  2. Runs `verifyProllyProof` against `R_2` to verify `O_escrow` consumption and `O_bob` ownership;
  3. Runs `nanoda-lean4.wasm` to verify that `P_escrow`'s AST hash satisfies its conservation and release-authorization theorems;
  4. Evaluates her own `AcceptancePolicy` and gets a deterministic, independently verified acceptance verdict.

---

## 4. Evidence-Gated Phase 0–7 Roadmap, Formal Milestones & Deferred Non-Goals

### 4.1 Phase 0–7 Delivery Plan & Measurable Decision Gates

Every phase produces a standalone, usable engineering artifact and advances **only** when its concrete decision gate passes. Upstream refactors (`CR-1`–`CR-8` from [`00-CHRONOLOG-REFACTORS.md`](00-CHRONOLOG-REFACTORS.md)) land incrementally alongside the phases that need them.

| Phase | Core Deliverables | Upstream Hooks | Formal Milestones | Measurable Decision Gate |
| :--- | :--- | :--- | :--- | :--- |
| **Phase 0 — Semantic Foundation** | Executable Lean 4 + TypeScript reference definitions of inputs, 3 frontiers, ordering modes, resources, `CRL` AST/evaluator, `ClaimEvidence`, `AcceptancePolicy`; golden canonical CBOR conformance vectors. | `CR-2`, `CR-3`, `CR-4` (PR-A) | Spec model setup | Independent Lean 4 and TypeScript reference implementations agree on **100%** of golden transitions, rejections, and frontiers (zero unresolved ambiguities). |
| **Phase 1 — Resource Prototype (`CRL`)** | Fungible transfer, digest-bound escrow, bounded `EscrowAllowance`, `CRL` predicates, independent Conservation Checker, deterministic rollback. | — | `FM-1`, `FM-2`, `FM-3`, `FM-4` | Conservation, exclusivity, authorization, and rollback proved in Lean 4 with zero `sorry`; realistic transfer/escrow/allowance apps expressible cleanly without synchronous reentrant calls. |
| **Phase 2 — Mixed-Consensus Integration** | Collaborative `'authored-crdt'` domain + settled resource domain on `LogApplicationSession`; `createLiveView` mixed-evidence UI; `bindLogEffects` `VerifiedEffectRelease`; `chronolog-checkpoint/v3` restore tests. | `CR-5` (PR-B part 1) | `FM-5`, `FM-6` | Late offline edits, simulated `HostFaultError` partial availability, and cold checkpoint restores preserve settled economic meaning bit-for-bit; `log-checkpoint.test.ts` O(tail) cold-read bound stays green. |
| **Phase 3 — Portable Verification & Witnesses** | Float-free `#![no_std]` Rust **`crl-interpreter.wasm`**; `@chronolog/prolly` witnesses (Spec 05); generalized `nanoda-lean4.wasm` AST proof binding; Node/Chromium/`workerd` static WASM CI. | `CR-6` (PR-B part 2) | `FM-7` | Bit-identical execution and proof verification across Node, Chromium, and real `workerd`; `FM-7` 3-way differential parity across ≥100k fuzz cases; O(log N) witness stays <64 KB at 100k objects / 10k principals. |
| **Phase 4 — Independent Settlement & Minimal Core Demo** | Fixed-committee (`n = 4, 7, 13`) ML-DSA-65 Malachite BFT on `DomainSettlementTracker`; binary CBOR quorum certs; scheduled epoch rollover + recovery fences; `CertifiedExport`; end-to-end **Escrow Demo** + Carol offline verifier. | `CR-7`, `CR-1` (PR-C & PR-D) | `FM-8` *(all 8 complete)* | Fault-injection, equivocation, reconfiguration, and recovery tests pass; real wire/CPU/storage benchmarks recorded; Carol verifies offline across Node/Chromium/`workerd`; all `FM-1`–`FM-8` green. |
| **Phase 5 — Proof Experiments** | Extract pluggable `ProofBackend`; prove one tiny bounded `CRL` resource transition; benchmark prover/verifier/memory on Node/Chromium/`workerd` vs. RISC Zero baseline (~224 KB, 90–302 ms); evaluate Plonky3/WHIR & periodic quorum compression. | `CR-8` | Circuit soundness spec | Practical verifier latency/memory on all 3 runtimes **AND** an independently reviewed QROM + BHT concrete security argument for one parameter set before authorizing value movement. |
| **Phase 6 — Economic Consensus** | Stake-weighted epochs (activating `CR-7`'s `u64` weights & participation records), fee policies, objective slashing accounting, weak-subjectivity light-client model, governed validator lifecycle. | — | Epoch & weak-subjectivity TLA+ | Independent economic + security audit and formal liveness/safety review of epoch transitions, fee separation, and weak-subjectivity bounds. |
| **Phase 7 — Mesh, Shared Sequencer & Rollups (Path C)** | Explicit cross-domain value movement protocols, parent-enforced rollup transition verification, public batch DA obligations, unilateral exit/redemption enforcement, optional validium profiles. | — | Cross-domain conservation & exit proofs | Complete, formally stated availability, validity/dispute, and unilateral user-exit obligations verified end-to-end without trusted bridge operators. |

### 4.2 The Eight Formal Milestones (`FM-1` – `FM-8`)

Phases 0–4 target eight concrete, machine-checked theorems rather than an exhaustive registry of speculative protocol identifiers ([2026-12-13-gpt-astra-6.3-review.md §25](../reviews/2026-12-13-gpt-astra-6.3-review.md#L1513-L1524)):

| ID | Formal Milestone | Tooling | Phase | Core Theorem / Invariant Obligation |
| :--- | :--- | :--- | :--- | :--- |
| **`FM-1`** | **Conservation under accepted transitions** | Lean 4 | Phase 1 | For every accepted `TransitionIntent` and every `ResourceId`, `sum(consumed) + authorizedIssuance = sum(created) + authorizedDestruction` (covering both fungible quantities and non-fungible object identities). |
| **`FM-2`** | **Unique resource consumption** | Lean 4 + TLA+ | Phase 1 | Within a domain's defined agreement model (`'settled-sequence'` or `'causal-object'`), no `(ObjectId, version)` is consumed by two distinct accepted transitions. |
| **`FM-3`** | **Authorization relative to committed policy** | Lean 4 | Phase 1 | Every accepted consumption, issuance, destruction, or capability delegation satisfies the committed `authority` domain policy at the batch's pinned `authorityHeight`. |
| **`FM-4`** | **Deterministic rejection and rollback** | Lean 4 | Phase 1 | Any rejected `TransitionIntent` leaves the resource state tree bit-for-bit unchanged and yields a deterministic rejection code strictly disjoint from `HostFaultError`. |
| **`FM-5`** | **Stability of previously certified outcomes** | TLA+ + Lean 4 | Phase 2 | For any closed settled domain (`closedEnvironment: true`, `stability: 'prefix'`), late offline edits in sibling domains or later settled heights never alter the meaning or state root of a certified prefix. |
| **`FM-6`** | **Preservation across checkpoint restoration** | Lean 4 | Phase 2 | Installing a verified `chronolog-checkpoint/v3` at height `h` and folding tail `(h, h']` produces the exact same `ExecutionFrontier` (`domainStateRoot`) as folding from genesis through `h'`. |
| **`FM-7`** | **Execution equivalence to reference semantics** | Lean 4 + Differential CI | Phase 3 | `crl-interpreter.wasm` (on Node, Chromium, `workerd`) and the TypeScript reference evaluator match the executable Lean 4 `CRL` semantics on every input, error, and fuel bound. |
| **`FM-8`** | **Separation of application forks from economic authority** | Lean 4 | Phase 4 | Forking a log changes `logId` and cannot satisfy a destination `AcceptancePolicy` pinned to the parent's `RecognizedSettlementHistory` without an explicit authorized migration certificate. |

### 4.3 Explicit Non-Goals (Intentionally Deferred to `docs/candidates/`)

Everything below is **explicitly excluded** from the Phases 0–4 roadmap and preserved as candidate research in [`docs/candidates/`](../candidates/README.md) until the listed prerequisite gate passes:

| Deferred Feature | Archived Candidate Spec | Prerequisite Gate Before Reconsidering |
| :--- | :--- | :--- |
| Five parallel implementation tracks | `docs/candidates/00-ARCHITECTURE.md` | Replaced permanently by sequential evidence-gated Phases 0–7. |
| Economic PoS, native tokenomics, & automatic correlated slashing | `03-CONSENSUS-AND-CENSORSHIP.md`, `06-MAINNET-AND-DX.md` | Phase 4 fixed-committee qualification + Phase 6 economic audit. |
| EIP-1559 fee markets & state storage rent | `02-LEDGER-VM.md`, `06-MAINNET-AND-DX.md` | Phase 6 economic consensus design. |
| FOCIL (inclusion-list consensus) | `03-CONSENSUS-AND-CENSORSHIP.md` | Phase 4 + independent liveness & accountability proof under Tendermint rounds. |
| Threshold-encrypted mempools | `03-CONSENSUS-AND-CENSORSHIP.md` | Phase 4 + separate confidential reveal/execution frontier specification. |
| Dual Lean + Rust contract compilers & synchronous reentrant VM | `01-TOTAL-CONTRACTS.md`, `02-LEDGER-VM.md` | Superseded for the core by directly interpreted `CRL`; optional extension only post-Phase 4. |
| General-purpose RISC-V zkVM & three production STARK circuits | `05-PQ-ZK-LAYER.md` | Phase 5 bounded `CRL` transition benchmarks + reviewed QROM/BHT security argument. |
| Optimistic bisection fraud-proof games & erasure-coded DA sampling | `04-MESH-L2-BRIDGES.md` | Phase 4 bounded transition language + Phase 7 full public-DA rollup baseline. |
| Arbitrary cross-log asset routing & shielded privacy pools | `04-MESH-L2-BRIDGES.md`, `05-PQ-ZK-LAYER.md` | Phase 5 zero-knowledge hiding proofs + Phase 7 parent-enforced exit rules. |
| Constitutional Mainnet launch configuration | `06-MAINNET-AND-DX.md` | All gates in Phases 0–6 green + external audit. |

---

## 5. Repository & Workspace Layout (Sized Strictly for Phases 0–4)

### 5.1 Upstream vs. Downstream Ownership Boundary

Per [`00-CHRONOLOG-REFACTORS.md`](00-CHRONOLOG-REFACTORS.md) and Astra §22, `chronolog-ledger` remains a **separate downstream repository** pinned to explicit upstream `chronolog` revisions:

* **Upstream (`/home/werg/chronolog`):** Generic domain commitment isolation (`CR-2`), 32-byte `principalId` + `@chronolog/prolly` unified state & `chronolog-checkpoint/v3` (`CR-3`), three explicit frontiers & ordering modes (`CR-4`), `ClaimEvidence` & `AcceptancePolicy` (`CR-5`), float-free WASM + fixed bundled interpreter slot + generalized `nanoda-lean4.wasm` (`CR-6`), binary CBOR settlement wire & weighted-ready Malachite/Raft on `DomainSettlementTracker` (`CR-7`), and pluggable `ProofBackend` (`CR-8`).
* **Downstream (`/home/werg/chronolog-ledger`):** Resource-oriented object/allowance semantics, `CRL` formal language + `crl-interpreter.wasm`, independent Conservation Checker, `CertifiedExport` ledger profiles, formal Lean 4 / TLA+ models (`FM-1`–`FM-8`), differential conformance harness, and the Minimal Core Escrow Demo.

### 5.2 Clean Phases 0–4 Directory Layout for `/home/werg/chronolog-ledger`

```text
/home/werg/chronolog-ledger/
├── README.md
├── AGENTS.md
├── package.json                      # pnpm workspace (core, runtime, conformance, escrow-demo)
├── Cargo.toml                        # Rust workspace (single no_std float-free crl-interpreter)
├── docs/
│   ├── specs/                        # Active foundational specs 00–06
│   ├── reviews/                      # Architectural reviews
│   └── candidates/                   # Deferred Phase 5–7 research drafts
├── formal/
│   ├── lean/                         # Lean 4 executable reference model & proofs (FM-1..FM-8)
│   │   ├── lakefile.lean
│   │   ├── ChronologLedger/
│   │   │   ├── Frontiers.lean        # InputFrontier, ExecutionFrontier, CertifiedFrontier
│   │   │   ├── Evidence.lean         # ClaimEvidence & AcceptancePolicy
│   │   │   ├── Resources.lean        # VersionedObject, Capability, EscrowAllowance, Conservation
│   │   │   ├── CrlAst.lean           # Total bounded CRL AST & type rules
│   │   │   ├── CrlEval.lean          # Directly executable reference evaluator
│   │   │   └── Theorems.lean         # FM-1..FM-8 proofs + nanoda export targets
│   │   └── scripts/export-nanoda.sh  # Deterministic export for nanoda-lean4.wasm
│   └── tla/                          # TLA+ safety & recovery specifications
│       ├── FrontiersAndStability.tla # FM-2 uniqueness & FM-5 prefix invariance
│       └── EpochRollover.tla         # Dual-quorum rollover & protectCertifiedPrefix fences
├── rust/
│   └── crl-interpreter/              # Single fixed float-free WASM interpreter (wasm32-unknown-unknown)
│       ├── Cargo.toml                # #![no_std], zero floats, pinned toolchain
│       └── src/
│           ├── lib.rs                # Fixed ABI entrypoints for CR-6 bundled interpreter slot
│           ├── eval.rs               # Bounded CRL evaluator matching Lean 4 CrlEval.lean
│           └── conservation.rs       # Independent resource conservation & exclusivity checker
├── packages/
│   ├── core/                         # Pure Tier-1 TS: codecs, ClaimEvidence, AcceptancePolicy, CertifiedExport
│   └── runtime/                      # Integration onto @chronolog/kernel, DomainFoldEngine,
│                                     # DomainSettlementTracker, @chronolog/prolly, bindLogEffects, nanoda
├── conformance/                      # Shared golden CBOR vectors + 3-way differential harness
│   ├── vectors/                      # Generated & verified across Lean 4, TS, and crl-interpreter.wasm
│   └── runners/                      # Node.js, Chromium (Playwright), and real Cloudflare workerd
└── examples/
    └── escrow-demo/                  # The Sharpest Minimal Core end-to-end demonstration
        ├── collab-domain/            # Domain 1: offline QuickJS-NG + SQLite-CAS purchase agreement
        ├── escrow-domain/            # Domain 2: CRL escrow predicate + 4-val ML-DSA-65 Malachite
        ├── workspace-ui/             # createLiveView mixed-evidence UI + VerifiedEffectRelease sink
        └── carol-verifier/           # Standalone offline 3rd-party verifier (Node / Chromium / workerd)
```
