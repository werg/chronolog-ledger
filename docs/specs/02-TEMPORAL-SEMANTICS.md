# 02 — Temporal Semantics

**Status:** Active Foundational Specification (Working Draft — Pass 2, addressing all P0/P1/P2 findings from [2026-12-13-gpt-astra-6.3-review-pass2.md](../reviews/2026-12-13-gpt-astra-6.3-review-pass2.md))  
**Upstream Baseline:** [00 — Upstream Chronolog Refactors](00-CHRONOLOG-REFACTORS.md) (`CR-1`–`CR-8`)  
**Companion Specifications:** [01 — Computation and Evidence](01-COMPUTATION-AND-EVIDENCE.md) · [03 — Resources and Authority](03-RESOURCES-AND-AUTHORITY.md) · [05 — Authenticated State and Witnesses](05-AUTHENTICATED-STATE-AND-WITNESSES.md) · [06 — Composition and Minimal Core](06-COMPOSITION-AND-MINIMAL-CORE.md)  
**Core Upstream References:** [`consensus-state.ts`](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts) · [`domain-fold.ts`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts) · [`codec.ts`](file:///home/werg/chronolog/packages/kernel/src/codec.ts) · [`log-session.ts`](file:///home/werg/chronolog/packages/peer-session/src/log-session.ts) · [`log-session-checkpoint-format.ts`](file:///home/werg/chronolog/packages/peer-session/src/log-session-checkpoint-format.ts)

> **Sole Canonical Ownership ([Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):** This document is the **sole authoritative owner** of `VerifiedDomainInput` (`VerifiedNotaryCut | VerifiedSettlementBatch | ProvisionalOverlay`), `VerifiedAuthorityCut`, `InputFrontier` (tagged variants, zero `-1` sentinel), `DomainHeader`, `ExecutionFrontier`, `CertifiedFrontier`, `DomainOrderingMode`, `BatchInterruptionCursor`, and `chronolog-checkpoint/v3` (`CheckpointHeaderV3`). Specs `01`, `03`, `05`, and `06` MUST import these definitions verbatim rather than redefining them.
>
> **Codec & Freeze Discipline ([Spec 00 §2.2–§2.3](00-CHRONOLOG-REFACTORS.md)):** Every canonical structure below uses the **Strict Ledger CBOR** profile (`encodeLedgerCbor` / `decodeLedgerCbor`: RFC 8949 definite lengths, unique sorted keys, zero floats, `bstr(32)` digests, `bigint` unsigned 64-bit integers `U64`, `null` for canonical empty Prolly roots) and the registered `hashDomain` keys in [`packages/canonical/src/hash.ts`](file:///home/werg/chronolog/packages/canonical/src/hash.ts). Wire tags freeze only after Phase 0 independent Lean 4 + TypeScript evaluators pass all 18 golden conformance vectors ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)). The Phase 0–7 schedule in [Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md) is authoritative.

---

## 0. Problem Statement, Real Upstream Gap & Core Thesis

Distributed applications fail in subtle, costly ways when they conflate different notions of time, ordering, agreement, and local observation:

1. **Authored-time admission drops settled facts:** Legacy `SettlementAdmission` ([`settlement-admission.ts`](file:///home/werg/chronolog/packages/materializer/src/settlement-admission.ts#L46-L60)) excludes an operation settled at height `h = 2` if its client-claimed `authorTimestampMs` fell before height `h = 1`'s closed watermark `throughMs`. That is appropriate for an authored-chronology CRDT horizon, and broken for offline-authored payments, delayed reveals, or ordered ledgers.
2. **Chronological re-sorting overrides consensus order:** Legacy `settlementOrder` ([`interpreter-strategy.ts`](file:///home/werg/chronolog/packages/materializer/src/interpreter-strategy.ts#L382-L404)) sorts batch facts chronologically rather than honoring the sequencer or committee's committed batch order.
3. **Active upstream `LogSession` does NOT yet implement batch-atomic committee execution (`P0.3`):** The active page-log runtime currently differs materially from the target settled-sequence architecture:
   * [`log-session.ts:2250–2296`](file:///home/werg/chronolog/packages/peer-session/src/log-session.ts#L2250-L2296) orders facts by notary receipt time (`r.receipt?.receivedAtMs ?? Infinity`) or `authorTime` and folds **one fact at a time** (`facts: [r.fact]`), which resets `perStatementMaxFuel` per fact!
   * [`domain-fold.ts:721`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L721) computes `effectiveTimeMs = fact.authorTime ?? params.statementTimeMs`, allowing untrusted client clocks to drive deadlines even on arrival-ordered domains.
   * [`domain-fold.ts:825–844`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L825-L844) accumulates `perStatementMaxFuel` per `applyBatch` invocation, making batch-vs-singleton invocation boundaries consensus-relevant.
   * [`log-authority-view.ts:4–24`](file:///home/werg/chronolog/packages/peer-session/src/log-authority-view.ts#L4-L24), [`log-notary-signatures.ts:10–19,34–40`](file:///home/werg/chronolog/packages/peer-session/src/log-notary-signatures.ts#L10-L40), and [`log-session-branches.ts:422–435`](file:///home/werg/chronolog/packages/peer-session/src/log-session-branches.ts#L422-L435) index authority by notary receipt time rather than authenticated committee height + authority execution root.
   * [`log-session.ts:1819–1820`](file:///home/werg/chronolog/packages/peer-session/src/log-session.ts#L1819-L1820) deliberately applies latest withdrawals retroactively across prior facts—which MUST be banned on protected settled prefixes.
   * [`consensus-state.ts:18`](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts#L18) still declares a legacy `'order-program'` mode, which this specification explicitly **retires** under `CR-4`.
4. **Conflated frontiers & local diagnostics break state-root verification (`P0.1`):** Mixing input settlement with execution output, embedding negative sentinel heights (`-1`), hashing optional local diagnostics (`outcomesRoot`), or omitting a lagging execution certificate's exact input cut creates incompatible commitments across specs and replicas.
5. **Local effect dispatch state cannot govern consensus validity (`P0.17`):** Upstream `DomainSettlementTracker.markIrreversibleEffectReleased` ([`consensus-state.ts:297–303,477–490`](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts#L297-L303)) allows two replicas with identical settlement histories and different local webhook dispatch histories to disagree on whether a takeover is valid.

This specification closes every gap above on top of Chronolog's unified Domain / CALM runtime (`CR-1`–`CR-5`, `CR-7`–`CR-8`): **six distinct temporal facts**, an explicit **`VerifiedDomainInput` adaptation boundary**, **three canonical independently advancing frontiers**, **one unified `DomainHeader` commitment**, **explicit `DomainOrderingMode` contracts** (with `'causal-object'` strictly reserved/inactive in PR-A and Phases 0–4), **domain-isolated authenticated authority linking**, **dispatch-independent recovery fences for protected economic prefixes**, **the sole canonical `chronolog-checkpoint/v3` schema**, and **exact mid-batch interruption continuation**.

---

## 1. Six Distinct Temporal Facts (Never Conflate Them)

Every fact, settlement statement, fold state, and read result in Chronolog and `chronolog-ledger` separates **six orthogonal temporal dimensions**:

| # | Temporal Fact | Canonical Field(s) | Authority / Producer | Trust & Semantics |
|---|---|---|---|---|
| **1** | **Authored time** | `SignedFact.authorTime` (`U64 \| null`) | Fact author (client device) | Self-reported wall-clock timestamp at signing. Optional (`null` permitted, and omitted from encrypted envelopes for author anonymity). Untrusted by consensus; may be arbitrarily skewed or offline. |
| **2** | **Receipt time** | `receivedAtMs` / `receiptWatermarkMs` (`U64`) | Receiving replica, relay, or notary | Observation time at a specific host or notary. Non-canonical across peers unless signed into a `NotaryCutInput`. **Never** converted into a synthetic committee height and **never** sufficient alone to close authored-time prefixes. |
| **3** | **Committed / settled position** | `(epoch: U64, height: U64, batchIndex: number)` | Domain settlement contract (`VerifiedSettlementBatch`) | Canonical input-agreement coordinate. Fixes *what* inputs are admitted and, in `'settled-sequence'`, their exact batch order. Makes **zero** claim about application execution or validity. |
| **4** | **Execution position** | `execIndex` (fold step) | `DomainFoldEngine` under pinned `DomainOrderingMode` | Position at which a fact is folded into domain state. Equals `(height, batchIndex)` in `'settled-sequence'`; may shift under suffix rewind in `'authored-crdt'`. |
| **5** | **Effective application time** | `DomainFoldContext.effectiveTimeMs` / SQL `op_time()` (`U64`) | Kernel (derived deterministically per `DomainOrderingMode`) | The **only** clock visible inside deterministic reducers, CRL predicates, and SQL (`datetime('now')`, `op_time()`). Strictly pinned by mode rules (§3) so all replicas compute identical deadlines, expiries, and timelocks. |
| **6** | **Irreversibility / stability** | `VerifiedClaim.verifiedOrdering.stability` (`provisional \| membership \| prefix`) + `faultModel` + recovery profile | Verifier evaluating `ClaimBundle` / `VerifiedClaim` against `AcceptancePolicy` (`CR-5`) | Not a timestamp and not a 1D finality rank. Expresses whether a fact's membership or executed meaning can still be rewound, superseded by recovery, or invalidated by unsettled dependencies. |

### 1.1 Hard Anti-Conflation Rules

Implementations MUST enforce these separation invariants unconditionally:

1. **Receipt time is never turned into a synthetic committee height (`P0.3`):** A notary receipt timestamp or arrival cursor MUST remain a `NotaryCutInput` / `VerifiedNotaryCut`. It MUST NEVER be fabricated into a `SettlementBatchInput.height`.
2. **Authored time never gates settled inclusion:** In `'settled-sequence'` domains, a valid signed fact admitted into a settled batch at height `h` MUST NOT be dropped or excluded because `authorTime` precedes an earlier batch's `effectiveTimeMs`.
3. **Client-claimed authored time never drives economic deadlines in settled domains (`P0.3`):** In `'settled-sequence'` domains, `effectiveTimeMs` MUST equal `batch.effectiveTimeMs` (consensus-committed batch time), never untrusted `SignedFact.authorTime`. An author cannot backdate or postdate a transaction to bypass an escrow expiry, auction close, or timelock.
4. **Receipt closure never implies authored-time closure:** A notary `receiptWatermarkMs` closes only the set of facts received by that notary up to `receiptWatermarkMs`. It does NOT close an `'authored-crdt'` authored-time prefix unless an explicit `authoredThroughMs` horizon is committed and enforced (§3.1).
5. **Self-signed statement time never authorizes timed takeover:** When verifying a timed takeover on a non-economic domain, `DomainSettlementTracker` MUST measure elapsed silence against the verifier's own clock (`nowMs`), never solely against the standby's self-signed `statement.time` (§5.1).
6. **Input settlement never implies execution validity:** A fact appearing at settled position `(epoch, height, batchIndex)` may deterministically fold to `status: 'rejected'` or `'fuel_exhausted'` without altering the settled `InputFrontier`.
7. **Local side-effect dispatch never governs consensus validity (`P0.17`):** Whether a replica locally dispatched an external webhook/effect MUST NEVER influence whether a settlement statement or recovery handoff is valid. Protected economic prefixes are protected globally by contract policy (§5.1).
8. **Stability is never inferred from wall-clock elapsed time alone:** Passing time does not upgrade `'provisional'` to `'prefix'` without the corresponding verified `ClaimBundle` / `AcceptancePolicy` evidence ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md)).

---

## 2. Canonical Primitives, `VerifiedDomainInput` & The Three Frontiers (`CR-4`, `P0.1`–`P0.3`)

### 2.0 Shared Primitive Types & `VerifiedDomainInput` Adaptation Boundary (`P0.3`)

All structures in this specification use exact binary and integer types from [Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md):

```ts
/** Exact 32-byte digest encoded as CBOR bstr(32). */
export type Digest32 = Uint8Array

/** Canonical 32-byte principal identifier: SHA-256("chronolog/principal/v1" || mldsa65PubKey[1952]). */
export type PrincipalId = Digest32

/** Exact unsigned 64-bit integer (0n .. 2n**64n - 1n); never coerced to JS number by schema decoders. */
export type U64 = bigint
```

To eliminate the architectural mismatch between notary page-log execution ([`log-session.ts:2250–2296`](file:///home/werg/chronolog/packages/peer-session/src/log-session.ts#L2250-L2296)) and committee-settled batch execution, `DomainFoldEngine` MUST NOT consume raw unadapted notary receipt rows or fabricate synthetic heights. Instead, **one explicit verified-input adaptation boundary (`VerifiedDomainInput`) governs live execution, full replay, branch reconstruction, checkpoint continuation, and stateless witness verification (`verifyStep` in [Spec 05](05-AUTHENTICATED-STATE-AND-WITNESSES.md))**:

```ts
/**
 * Authenticated cut of the dedicated `authority` domain (CR-2, P0.3).
 * Authenticates authority EXECUTION (`authorityRoot`), not merely an input statement hash.
 */
export interface VerifiedAuthorityCut {
  readonly authorityHeight: U64
  readonly authorityStatementHash: Digest32
  /** Verified `domainStateRoot` of the `authority` domain after executing through `authorityHeight`. */
  readonly authorityRoot: Digest32
  /** Consensus/notary timestamp of `authorityHeight` (used unconditionally for `maxLinkLagMs` checks). */
  readonly authorityTimeMs: U64
  /** How this replica authenticated `authorityRoot` (propagated into ClaimBundle/VerifiedClaim). */
  readonly authorityAssurance:
    | 'local-replay'
    | 'checkpoint-trusted'
    | 'committee-exec-cert'
    | 'validity-proof'
}

/** Committed read-only cross-domain / foreign cut dependencies referenced by an input cut. */
export interface CommittedDependencyLinks {
  readonly localViews?: Readonly<Record<string, { readonly height: U64; readonly viewRoot: Digest32 }>>
  readonly foreignImports?: Readonly<Record<string, {
    readonly logId: Digest32
    readonly domainId: string
    readonly height: U64
    readonly statementHash: Digest32
    readonly domainStateRoot: Digest32
  }>>
}

/** Verified notary receipt-time cut (for page logs / open notary domains; never a committee height). */
export interface VerifiedNotaryCut {
  readonly kind: 'notary-cut'
  readonly logId: Digest32
  readonly domainId: string
  readonly notaryId: PrincipalId
  readonly receiptWatermarkMs: U64
  /** Explicit authored-time horizon closed by policy, or null if only receipt arrival is watermarked. */
  readonly authoredThroughMs: U64 | null
  readonly statementHash: Digest32
  readonly predecessorHash: Digest32 | null
  readonly orderedFacts: readonly VerifiedFact[]
  readonly authorityCut: VerifiedAuthorityCut
  readonly dependencies: CommittedDependencyLinks
}

/** Verified committee / sequencer settled batch (consumed atomically by DomainFoldEngine). */
export interface VerifiedSettlementBatch {
  readonly kind: 'settlement-batch'
  readonly logId: Digest32
  readonly domainId: string
  readonly contractHash: Digest32
  readonly epoch: U64
  readonly height: U64
  readonly statementHash: Digest32
  readonly predecessorHash: Digest32 | null
  readonly orderedFacts: readonly VerifiedFact[]
  /** Consensus-anchored monotonic batch time; sole source of `effectiveTimeMs` in `'settled-sequence'`. */
  readonly effectiveTimeMs: U64
  /** Authored-time horizon (`null` mandatory in `'settled-sequence'`; optional in `'authored-crdt'`). */
  readonly authoredThroughMs: U64 | null
  readonly authorityCut: VerifiedAuthorityCut
  readonly dependencies: CommittedDependencyLinks
}

/** Local unsubmitted / unsettled overlay layered over an optional verified base frontier. */
export interface ProvisionalOverlay {
  readonly kind: 'provisional-overlay'
  readonly logId: Digest32
  readonly domainId: string
  /** Hash of the verified InputFrontier this overlay extends, or null if purely local from genesis. */
  readonly baseFrontierHash: Digest32 | null
  readonly overlayFacts: readonly VerifiedFact[]
  /** Local host wall-clock fallback strictly for provisional null-authorTime sorting (§3.1). */
  readonly provisionalObservedAtMs: U64
  readonly authorityCut: VerifiedAuthorityCut
  readonly dependencies: CommittedDependencyLinks
}

export type VerifiedDomainInput =
  | VerifiedNotaryCut
  | VerifiedSettlementBatch
  | ProvisionalOverlay
```

**Mandatory upstream refactors enforced by this boundary (`CR-4`, `P0.3`):**

1. **Batch-atomic folding:** `DomainFoldEngine.applyInput(input: VerifiedDomainInput)` folds the entire `VerifiedSettlementBatch.orderedFacts` atomically inside one statement fuel scope (`perStatementMaxFuel`). Calling the fold engine one fact at a time for a settled batch is forbidden.
2. **Mode-pinned clock:** In `'settled-sequence'`, `DomainFoldEngine` sets `effectiveTimeMs = batch.effectiveTimeMs` (fixing [`domain-fold.ts:721`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L721)).
3. **No retroactive withdrawals over settled prefixes:** [`log-session.ts:1819–1820`](file:///home/werg/chronolog/packages/peer-session/src/log-session.ts#L1819-L1820) MUST NOT apply later withdrawals retroactively to settled heights of `'settled-sequence'` domains (`WITHDRAWAL_SETTLED_PREFIX_FORBIDDEN`).
4. **Retirement of legacy `'order-program'`:** `'order-program'` ([`consensus-state.ts:18`](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts#L18)) is explicitly **retired** under `CR-4`. Domains select from `DomainOrderingMode` (§3).

---

### 2.1 Overview of the Three Independently Advancing Frontiers

To eliminate ambiguity about what consensus signs, what reducers produce, and what light clients or peer logs verify, `@chronolog/kernel` separates every domain `d` into **three canonical, independently advancing frontiers**:

```mermaid
flowchart LR
    VDI["VerifiedDomainInput<br/>(NotaryCut | SettlementBatch | Overlay)"] --> IF["1. InputFrontier(d)<br/>Tagged authenticated cut<br/>(zero execution claim)"]
    IF -->|"DomainFoldEngine<br/>(pinned programs + VerifiedAuthorityCut)"| EF["2. ExecutionFrontier(d)<br/>[inputFrontierHash, domainStateRoot, statementFuelUsed]<br/>(zero local diagnostics)"]
    IF -->|"Quorum cert / Notary stmt /<br/>Fenced handoff chain (CR-7)"| CF["3. CertifiedFrontier(d)<br/>Portable cryptographic evidence<br/>(lagging exec binds its own InputFrontier + ancestry)"]
    EF -->|"Replay witness / Checkpoint v3 /<br/>Committee exec cert / ProofBackend (CR-8)"| CF
    CF --> CB["ClaimBundle -&gt; VerifiedClaim -&gt; AcceptancePolicy (CR-5)"]
```

---

### 2.2 `InputFrontier` — Tagged Authenticated Input Cuts (Zero Execution Claim, Zero `-1` Sentinel) (`P0.1`, `P0.2`)

`InputFrontier` is a **discriminated tagged union** committing strictly to the authenticated input cut of domain `d`, its exact authenticated authority link, its committed dependency cut, and whether the execution environment is closed. Provisional state is represented by its own variant (`ProvisionalOverlayInput`)—**never** by a negative sentinel height such as `-1`.

```ts
/** Committed link to the `authority` domain (binds both statement hash and executed authorityRoot). */
export interface CommittedAuthorityLink {
  readonly authorityHeight: U64
  readonly authorityStatementHash: Digest32
  /** Canonical `domainStateRoot` of `authority` at `authorityHeight` (authenticated execution!). */
  readonly authorityRoot: Digest32
}

/** Variant 1: Unsettled local / provisional overlay (no settled height). */
export interface ProvisionalOverlayInput {
  readonly kind: 'provisional-overlay'
  readonly logId: Digest32
  readonly domainId: string
  readonly orderingMode: 'authored-crdt' | 'settled-sequence'
  /** Canonical hash of the settled/notary InputFrontier extended by this overlay, or null. */
  readonly baseFrontierHash: Digest32 | null
  /** Canonical Merkle root over the overlay fact set / sequence. */
  readonly inputCommitment: Digest32
  /** Total signed facts covered through this frontier (including rejected facts). */
  readonly factCount: U64
  readonly authorityLink: CommittedAuthorityLink
  readonly dependencies: CommittedDependencyLinks
  /** True iff the domain forbids ambient external reads outside declared dependencies. */
  readonly closedEnvironment: boolean
}

/** Variant 2: Authenticated notary receipt-time cut (page logs / open notary; never a committee height). */
export interface NotaryCutInput {
  readonly kind: 'notary-cut'
  readonly logId: Digest32
  readonly domainId: string
  readonly orderingMode: 'authored-crdt' | 'settled-sequence'
  readonly notaryId: PrincipalId
  /** Notary receipt-time watermark (closes receipt arrival, NOT authored-time prefixes!). */
  readonly receiptWatermarkMs: U64
  /** Explicit authored-time horizon closed by policy, or null if authored horizon is open. */
  readonly authoredThroughMs: U64 | null
  readonly statementHash: Digest32
  readonly predecessorHash: Digest32 | null
  /** Canonical commitment to the notary-admitted fact set (authored-crdt) or arrival sequence. */
  readonly inputCommitment: Digest32
  readonly factCount: U64
  readonly authorityLink: CommittedAuthorityLink
  readonly dependencies: CommittedDependencyLinks
  readonly closedEnvironment: boolean
}

/** Variant 3: Authenticated sequencer / CFT / BFT committee batch cut. */
export interface SettlementBatchInput {
  readonly kind: 'settlement-batch'
  readonly logId: Digest32
  readonly domainId: string
  readonly orderingMode: 'authored-crdt' | 'settled-sequence'
  readonly contractHash: Digest32
  readonly epoch: U64
  /** Unsigned monotonic settled height (0n, 1n, 2n, ...). */
  readonly height: U64
  readonly statementHash: Digest32
  readonly predecessorHash: Digest32 | null
  /** Ordered batch commitment (hash-chain / Merkle list over exact `(height, batchIndex) -> factId`). */
  readonly inputCommitment: Digest32
  readonly factCount: U64
  /** Monotonic consensus-anchored batch time (`effectiveTimeMs` in `'settled-sequence'`). */
  readonly effectiveTimeMs: U64
  /** Authored-time horizon closed by this height (meaningful only in `'authored-crdt'`; MUST be null in `'settled-sequence'`). */
  readonly throughMs: U64 | null
  readonly authorityLink: CommittedAuthorityLink
  readonly dependencies: CommittedDependencyLinks
  readonly closedEnvironment: boolean
}

/**
 * Variant 4: RESERVED / INACTIVE in PR-A and Phases 0–4 (P0.9).
 * Cannot be constructed or accepted until all 8 qualification gates in §3.3 pass.
 */
export interface CausalObjectCutInput {
  readonly kind: 'causal-object-cut'
  readonly status: 'reserved-inactive'
  readonly logId: Digest32
  readonly domainId: string
  readonly orderingMode: 'causal-object'
  readonly epoch: U64
  readonly sharedHeight: U64 | null
  readonly causalFrontierRoot: Digest32
  readonly factCount: U64
  readonly authorityLink: CommittedAuthorityLink
  readonly dependencies: CommittedDependencyLinks
  readonly closedEnvironment: boolean
}

export type InputFrontier =
  | ProvisionalOverlayInput
  | NotaryCutInput
  | SettlementBatchInput
  | CausalObjectCutInput
```

**Normative canonical identity ([Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)):**

```text
inputFrontierHash = hashDomain('inputFrontier', encodeLedgerCbor(inputFrontier))
```

where `'inputFrontier'` is registered in [`packages/canonical/src/hash.ts`](file:///home/werg/chronolog/packages/canonical/src/hash.ts) with domain tag `'chronolog/input-frontier/v1'` (`SHA-256(uint32be(len) || utf8(tag) || 0x00 || payload)`).

**Progress rule:** `InputFrontier` advances when `DomainSettlementTracker.applyStatement()` accepts a verified settlement statement, when a verified notary cut is accepted, or (for `ProvisionalOverlayInput`) when local unsettled facts are staged.

---

### 2.3 `DomainHeader` & `ExecutionFrontier` — Single Canonical Domain Commitment (Zero Diagnostics) (`P0.1`, `P0.2`, `CR-2`, `CR-3`)

Every piece of state affecting future execution of domain `d` has **exactly one canonical commitment**: `DomainHeader`, encoded as a canonical 9-element Strict Ledger CBOR array (where canonical empty `@chronolog/prolly` roots are encoded as CBOR `null`, never empty byte strings):

```ts
/**
 * Canonical 9-element CBOR array committing every execution-relevant component of domain `d`.
 * Wire encoding: encodeLedgerCbor([
 *   logId, domainId, paramsRoot, topicsRoot, prefixBindingsRoot,
 *   headsRoot, sealsRoot, requestRoot, receiptsRoot
 * ])
 */
export interface DomainHeader {
  readonly logId: Digest32
  readonly domainId: string
  /** Canonical commitment to immutable/governed domain execution parameters & active contract config. */
  readonly paramsRoot: Digest32 | null
  /**
   * `@chronolog/prolly` root over `topic -> TopicStateCommitment`.
   * - Ordinary reducer/SQL topics commit `[programHash, stateRoot]`.
   * - Ledger domains store their typed `LedgerTopicState` (owned by Spec 03:
   *   `[objectsRoot, consumedRoot, resourceDefinitionsRoot, supplyRoot, allowancesRoot, mintedNftsRoot]`,
   *   hashed via registered `hashDomain('ledgerTopic', encodeLedgerCbor(ledgerTopicState))`)
   *   directly inside `topicsRoot` under the ledger topic key.
   * There is ONE unified domain commitment structure across Specs 01, 02, 03, 05, and 06.
   */
  readonly topicsRoot: Digest32 | null
  /** Canonical `@chronolog/prolly` root over dynamic topic prefix bindings. */
  readonly prefixBindingsRoot: Digest32 | null
  /**
   * Canonical commitment to `DomainFoldHeads`:
   *   headsRoot = hash of `[topicLastOpsRoot, authorLastOpsRoot]`
   * where:
   *   - `topicLastOpsRoot`: `@chronolog/prolly` root over `topic -> lastAcceptedFactId`
   *   - `authorLastOpsRoot`: `@chronolog/prolly` root over 32-byte `principalId -> [factId, effectiveTimeMs]`
   *     (CR-3: 32-byte principalId, 61x smaller than raw 1,952-byte ML-DSA-65 pubkeys).
   */
  readonly headsRoot: Digest32 | null
  /** Canonical `@chronolog/prolly` root of active monotonic path seals in domain `d`. */
  readonly sealsRoot: Digest32 | null
  /** Canonical `@chronolog/prolly` root of command/request idempotency & deduplication records. */
  readonly requestRoot: Digest32 | null
  /** Canonical `@chronolog/prolly` root of deterministic receipts & authenticated effect outbox records. */
  readonly receiptsRoot: Digest32 | null
}
```

**Normative `domainStateRoot` formula ([Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)):**

```text
domainStateRoot = hashDomain('domainHeader', encodeLedgerCbor(domainHeader))
```

where `'domainHeader'` is registered in [`packages/canonical/src/hash.ts`](file:///home/werg/chronolog/packages/canonical/src/hash.ts) with domain tag `'chronolog/domain-header/v1'`.

#### Synchronous Head-Access Seam for `@chronolog/prolly` (`CR-3`, `P0.4`)

Because `@chronolog/prolly` lookups ([`packages/prolly/src/tree.ts`](file:///home/werg/chronolog/packages/prolly/src/tree.ts#L396-L407)) are asynchronous while QuickJS ([`quickjs-sandbox.ts:1571–1596`](file:///home/werg/chronolog/packages/materializer/src/quickjs-sandbox.ts#L1571-L1596)) and SQLite-CAS ([`driver.ts:268–270`](file:///home/werg/chronolog/packages/sqlite-cas/src/driver.ts#L268-L270)) host callbacks are synchronous, `DomainFoldEngine` enforces a deterministic **hydrate-and-interrupt** seam:

1. Capture immutable `headsRoot` (`topicLastOpsRoot`, `authorLastOpsRoot`) before executing a fact.
2. Pre-hydrate known required keys (target topics, submitting author's 32-byte `principalId`, declared assumption topics) into an in-memory synchronous view preserving `DomainFoldHeads.known` (`unknown` vs. `proven absent`, [`domain-fold.ts:68–81`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L68-L81)).
3. Any unhydrated lookup inside a sandbox invocation throws a typed `ProllyMissingNodeInterrupt`; `DomainFoldEngine` catches it, hydrates the missing node via CAS (or converts a missing CAS node into `FoldInterruptedError` per §5.5), and retries deterministically.
4. Stage head mutations separately and commit the updated `headsRoot` atomically with the fact.
5. Raw 1,952-byte ML-DSA-65 public keys remain in signed authentication material, `tx.author`, and explicit key-bearing contracts; epoch-scoped pseudonyms on private hidden-sender domains ([`log-session-genesis.ts:29–51`](file:///home/werg/chronolog/packages/peer-session/src/log-session-genesis.ts#L29-L51)) are preserved via scoped authority key directories ([Spec 00 `CR-3`](00-CHRONOLOG-REFACTORS.md)).

#### `ExecutionFrontier` (Zero Local Diagnostics)

`ExecutionFrontier` is a canonical **3-element Strict Ledger CBOR array** committing strictly to the exact input cut, the resulting `domainStateRoot`, and the exact statement-level fuel accounting:

```ts
/**
 * Canonical 3-element CBOR array:
 *   ExecutionFrontier = [inputFrontierHash, domainStateRoot, statementFuelUsed]
 *
 * ZERO optional local diagnostics: `outcomesRoot` is explicitly EXCLUDED from
 * `ExecutionFrontier` and MUST NEVER enter `executionFrontierHash` (P0.1).
 */
export interface ExecutionFrontier {
  /** Exact `hashDomain('inputFrontier', encodeLedgerCbor(inputFrontier))` folded to produce this state. */
  readonly inputFrontierHash: Digest32
  /** Exact `hashDomain('domainHeader', encodeLedgerCbor(domainHeader))`. */
  readonly domainStateRoot: Digest32
  /** Exact cumulative fuel accounted for the latest settled statement/batch (deterministic under resume). */
  readonly statementFuelUsed: U64
}
```

**Normative `executionFrontierHash` formula ([Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)):**

```text
executionFrontierHash = hashDomain('executionFrontier', encodeLedgerCbor(executionFrontier))
```

where `'executionFrontier'` is registered in [`packages/canonical/src/hash.ts`](file:///home/werg/chronolog/packages/canonical/src/hash.ts) with domain tag `'chronolog/execution-frontier/v1'`.

**Local diagnostics exclusion invariant (`P0.1`):** `CommandOutcomeRecord` logs, UI traces, and local outcome indices are strictly non-consensus diagnostics stored outside `DomainHeader` and `ExecutionFrontier`. Two implementations that compute identical application state MUST produce the bit-identical `domainStateRoot` and `executionFrontierHash` regardless of whether either retained diagnostic outcome records.

**Determinism invariant:** Given identical `(VerifiedDomainInput, pinnedPrograms, VerifiedAuthorityCut, referencedCasNodes)`, every Tier-1 runtime (Node.js, browser, Cloudflare `workerd`) MUST compute the bit-identical `ExecutionFrontier` (or halt cleanly with `FoldInterruptedError` if a local resource or host service faults — §5.5).

---

### 2.4 `CertifiedFrontier` — Lagging Execution Bound to Its Own Exact `InputFrontier` (`P0.1`)

`CertifiedFrontier` packages portable cryptographic evidence attesting to an `InputFrontier`, an `ExecutionFrontier`, or both.

To fix the unanchored lagging-execution flaw (`P0.1`), **any `CertifiedFrontier` carrying an `executionFrontier` MUST explicitly bind that execution frontier's own exact `executedInputFrontier: InputFrontier`** (such that `hashDomain('inputFrontier', encodeLedgerCbor(executedInputFrontier)) === executionFrontier.inputFrontierHash`). If a separately verified newer input tip (`latestInputTip`, at height `h_in > h_exec`) accompanies a lagging execution certificate, the bundle MUST include an explicit **`tipAncestry`** link authenticating that `executedInputFrontier` is a canonical ancestor of `latestInputTip`:

```ts
export type InputCertification =
  | { readonly kind: 'none' }                                     // provisional overlay only
  | { readonly kind: 'notary-statement'; readonly statementCbor: Uint8Array }
  | { readonly kind: 'sequencer-statement'; readonly statementCbor: Uint8Array }
  | {
      readonly kind: 'committee-quorum'
      readonly statementCbor: Uint8Array
      /** Binary CBOR weighted ML-DSA-65 commit QC (CR-7; bitmap lives in QC, never in statement). */
      readonly quorumCertCbor: Uint8Array
    }
  | {
      /** RESERVED / INACTIVE in PR-A and Phases 0–4 (P0.9). */
      readonly kind: 'ownership-cert-reserved'
      readonly status: 'reserved-inactive'
    }

export type ExecutionCertification =
  | { readonly kind: 'none' }                                     // input settled; execution not yet certified
  | { readonly kind: 'local-replay'; readonly verifiedAtMs: U64 } // process-local observation only, never portable
  | {
      readonly kind: 'checkpoint-claim'
      readonly checkpointFormat: 'chronolog-checkpoint/v3'
      readonly claimCbor: Uint8Array
    }
  | {
      readonly kind: 'committee-exec-cert'
      /** Height of `executedInputFrontier` whose execution is attested. */
      readonly atInputHeight: U64
      /** Consensus height at which the committee signed this execution attestation (`>= atInputHeight`). */
      readonly signedAtHeight: U64
      /** Binary CBOR weighted ML-DSA-65 execution attestation QC (Spec 00 §2.2 `executionAttestationPreimage`). */
      readonly quorumCertCbor: Uint8Array
    }
  | {
      readonly kind: 'derivation-challengeable'
      readonly derivationHash: Digest32
      readonly challengeWindowClosedAtHeight?: U64
    }
  | {
      /** Reserved minimal interface in PR-B; substantive PQ backends qualified in Phase 5 (CR-8). */
      readonly kind: 'validity-proof'
      readonly backendId: string
      readonly relationId: Digest32
      readonly verifierDigest: Digest32
      readonly imageDigest: Digest32
      readonly receiptCbor: Uint8Array
    }

/**
 * Explicit cryptographic ancestry linking a lagging `executedInputFrontier` (h_exec)
 * to a newer `latestInputTip` (h_in > h_exec) in the same domain.
 */
export interface InputAncestryProof {
  readonly fromInputFrontierHash: Digest32
  readonly toInputFrontierHash: Digest32
  /**
   * Contiguous chain of verified settlement statement headers (plus any governed handoff QCs
   * across epoch boundaries) connecting `h_exec` to `h_in`, or a succinct ancestry proof.
   */
  readonly headerChainCbor: readonly Uint8Array[]
}

export interface CertifiedFrontier {
  /** Exact InputFrontier authenticated by `inputCert` (the latest known tip if `execution` lags). */
  readonly inputFrontier: InputFrontier
  readonly inputCert: InputCertification
  /**
   * Optional certified execution state. When present, MUST carry its OWN exact
   * `executedInputFrontier` + `executedInputCert` matching `executionFrontier.inputFrontierHash`.
   */
  readonly execution?: {
    readonly executedInputFrontier: InputFrontier
    readonly executedInputCert: InputCertification
    readonly executionFrontier: ExecutionFrontier
    readonly executionCert: ExecutionCertification
    /**
     * Mandatory whenever `executedInputFrontier` differs from top-level `inputFrontier`
     * (e.g., pipelined `h_exec = 98` accompanied by `h_in = 100`).
     */
    readonly tipAncestry?: InputAncestryProof
  }
}
```

### 2.5 Asynchronous Progression Rules

The three frontiers are explicitly permitted to advance at **different rates** without losing cryptographic binding:

1. **`InputFrontier` ahead of `ExecutionFrontier`:** A replica or light client can verify consensus statements up to height `h_in = 100` while `DomainFoldEngine` is at `h_exec = 98` waiting for a missing CAS content node (`FoldInterruptedError`, §5.5). Its `CertifiedFrontier` carries `inputFrontier` at `100`, `execution.executedInputFrontier` at `98`, `execution.executionFrontier` bound to `hash(executedInputFrontier(98))`, and `execution.tipAncestry` proving `98` is an ancestor of `100`.
2. **Pipelined state commitments (`signedAtHeight = h`, `atInputHeight = h - 1`) without contradiction:** When a BFT committee executes height `h - 1` asynchronously and signs `ExecutionFrontier(h - 1)` during round `h`, `execution.executedInputFrontier` is explicitly height `h - 1`, `executionCert` carries `{ kind: 'committee-exec-cert', atInputHeight: h - 1, signedAtHeight: h }`, and `tipAncestry` links `h - 1 → h`. There is zero ambiguity between `h - 1` (pipelined commit) and `h` (synchronous commit).
3. **Checkpoints (`CR-3`) and succinct proofs (`CR-8`) lag behind live folding:** A domain may fold every height locally (`ExecutionFrontier` at `h = 1024`), publish `chronolog-checkpoint/v3` bundles every `N` heights (e.g., `N = 256`), and attach Phase 5 `ProofBackend` validity proofs every epoch (`h = 1000`). Each verifier evaluates the resulting `VerifiedClaim` against its own `AcceptancePolicy` ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md)).

---

## 3. Per-Domain Ordering Modes (`DomainOrderingMode`) (`P0.3`, `P0.9`)

Every domain `d` declares one immutable `DomainOrderingMode` in its genesis/domain contract (changing ordering mode requires an explicit governed epoch migration or fork; legacy `'order-program'` from [`consensus-state.ts:18`](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts#L18) is **retired**):

```ts
export type DomainOrderingMode =
  | 'authored-crdt'     // ACTIVE (PR-A, Phases 0–7): collaborative authored chronology with suffix rewind
  | 'settled-sequence'  // ACTIVE (PR-A, Phases 0–7): batch-atomic sequencer/committee order (zero re-sort)
  | 'causal-object'     // RESERVED / INACTIVE in PR-A and Phases 0–4 (P0.9; see 8 qualification gates in §3.3)
```

### 3.1 `'authored-crdt'` — Authored Chronology with Deterministic Suffix Rewind

Designed for offline-first collaborative documents, notebooks, comments, and eventually consistent workspaces (replacing legacy `mode: 'order-key'` default and `DomainOrderMode = 'authored'`).

* **Canonical sort key (settled / notary-cut facts):**
  ```text
  orderKey(fact) = (fact.authorTime ?? cutTimeMs, principalId, factId)
  ```
  where `cutTimeMs` is `batch.effectiveTimeMs` (for `VerifiedSettlementBatch`) or `cut.receiptWatermarkMs` / fact receipt time (for `VerifiedNotaryCut`), `principalId = SHA-256("chronolog/principal/v1" || fact.author)` (32 bytes, `CR-3`), and `factId` is the 32-byte canonical fact digest.
  * *Genesis identity note (`P0.5`):* Moving from legacy `(time, factId)` to `(time, principalId, factId)` can alter tie-breaking outcomes and changes complete genesis hashes ([`log-session-genesis.ts:54–57`](file:///home/werg/chronolog/packages/peer-session/src/log-session-genesis.ts#L54-L57)); cutover follows the pre-launch reseed / certified migration rules in §5.4.
* **Handling `authorTime === null` before settlement (`§4.3`):**
  * While a fact with `authorTime === null` exists only in a `ProvisionalOverlay`, its provisional sort key is `(overlay.provisionalObservedAtMs, principalId, factId)` and its provisional `effectiveTimeMs` is `overlay.provisionalObservedAtMs`.
  * Such a fact is strictly `provisional` and revisable: as soon as it is admitted into a `VerifiedNotaryCut` or `VerifiedSettlementBatch`, its fallback timestamp rebinds deterministically to the committed cut timestamp (`cutTimeMs`), triggering deterministic suffix rewind if its canonical position shifts.
* **Effective application time:** `effectiveTimeMs = fact.authorTime ?? cutTimeMs` (for provisional overlays: `fact.authorTime ?? overlay.provisionalObservedAtMs`).
* **Late-arriving offline edits:** When a fact arrives whose `orderKey` sorts earlier than already-folded provisional or open-horizon facts, `DomainFoldEngine` rewinds only the suffix strictly after `orderKey(fact)` and replays that suffix deterministically.
* **Receipt closure vs. authored-time closure (NEVER conflate them):**
  * **Receipt closure (`NotaryCutInput.receiptWatermarkMs`):** Proves which facts the notary *received* through `receiptWatermarkMs`. Because an offline device can still submit a valid fact with `authorTime < receiptWatermarkMs` later, **receipt closure alone NEVER establishes `'prefix'` stability in `'authored-crdt'` mode**!
  * **Authored-time closure (`authoredThroughMs` / `throughMs`):** Exists ONLY when the domain contract explicitly commits a monotonic authored-time horizon `authoredThroughMs` and rejects late-arriving facts with `(fact.authorTime ?? cutTimeMs) <= tip.authoredThroughMs` deterministically (`AUTHORED_HORIZON_CLOSED`). Only facts at or below a committed, enforced `authoredThroughMs` cannot be rewound by later offline edits.
* **Stability ceiling:**
  * `'provisional'` if unsettled (`ProvisionalOverlay`), or `authoredThroughMs === null`, or `(fact.authorTime ?? cutTimeMs) > authoredThroughMs`.
  * `'membership'` if settled/notary-cut and `(fact.authorTime ?? cutTimeMs) <= authoredThroughMs`, while execution is unverified or `closedEnvironment` dependencies are unsettled.
  * `'prefix'` ONLY once settled, `(fact.authorTime ?? cutTimeMs) <= authoredThroughMs` under an enforced authored horizon, computation is verified, and all required `closedEnvironment` dependencies are settled and verified.

---

### 3.2 `'settled-sequence'` — Batch-Atomic Sequencer / Committee Order (Zero Re-Sort) (`P0.3`)

Designed for ordered resource ledgers, escrows, contested shared objects, auctions, order books, authority domains, and durable effect release (active lane for **all** owned and shared economic resources in Phases 0–4).

* **Batch-atomic canonical execution order:**
  * `DomainFoldEngine` consumes a `VerifiedSettlementBatch` **atomically** in exact committed sequence `(height, batchIndex)` for `batchIndex = 0 .. orderedFacts.length - 1`.
  * **Zero chronological re-sort:** `DomainFoldEngine` NEVER re-sorts batch facts by `authorTime` or `factId`. `SettlementBatchInput.inputCommitment` commits to the ordered sequence (not an unordered set).
  * **Zero authored-time exclusion:** A fact authored offline at `authorTime = T_old` and admitted into batch `h` is ALWAYS executed at `(h, batchIndex)`. In `'settled-sequence'`, `throughMs` MUST be `null` (rejected with `SETTLED_SEQUENCE_FORBIDS_THROUGH_MS` if non-null).
* **Batch-wide statement fuel (`perStatementMaxFuel`, `P0.3`):**
  * A single cumulative `perStatementMaxFuel: U64` budget governs the entire `VerifiedSettlementBatch` across all `orderedFacts[0 .. k-1]` (fixing the singleton-call reset bug in [`log-session.ts:2250–2296`](file:///home/werg/chronolog/packages/peer-session/src/log-session.ts#L2250-L2296) and [`domain-fold.ts:825–844`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L825-L844)).
  * If fact `i` exhausts the remaining batch budget, fact `i` deterministically rolls back its staged mutations, commits a deterministic fuel-exhaustion outcome (`STATEMENT_GAS_LIMIT_EXCEEDED`), and preserves exact fuel accounting across any mid-batch `FoldInterruptedError` resume (§5.5).
* **Committed effective application time (`P0.3`):**
  * Strictly `effectiveTimeMs = batch.effectiveTimeMs` (the consensus/sequencer-anchored timestamp of height `h`), enforcing monotonic non-decreasing progression: `batch[h].effectiveTimeMs >= batch[h - 1].effectiveTimeMs`.
  * `DomainFoldEngine` MUST ignore `fact.authorTime` when setting `effectiveTimeMs` in `'settled-sequence'` mode (fixing [`domain-fold.ts:721`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L721)).
  * `fact.authorTime` remains non-authoritative metadata only and MUST NEVER govern economic deadlines, escrow expiries, or timelocks.
* **Authenticated authority association & withdrawal ban (`P0.3`):**
  * Every batch executes strictly against its authenticated `batch.authorityCut` (`VerifiedAuthorityCut` authenticating `authorityRoot` at `authorityHeight`, §4.2).
  * Retroactive application of later authority withdrawals across settled heights ([`log-session.ts:1819–1820`](file:///home/werg/chronolog/packages/peer-session/src/log-session.ts#L1819-L1820)) is **strictly forbidden** (`WITHDRAWAL_SETTLED_PREFIX_FORBIDDEN`).
* **Rewinds:** **Zero rewinds** of settled heights during normal operation. On protected economic profiles (`prefixProtection: 'all-certified-prefixes'`, §5.1), **no** takeover may rewrite any certified height.
* **Stability ceiling:** Reaches `'prefix'` immediately at height `h` once `InputFrontier(h)` is accepted, `ExecutionFrontier(h)` is computed/verified, and `closedEnvironment` dependencies are satisfied—with zero authored-watermark lag.

---

### 3.3 `'causal-object'` — Experimental / Reserved / Inactive in PR-A and Phases 0–4 (`P0.9`)

> **ACTIVE STATUS: RESERVED / INACTIVE.** In `PR-A` and **Phases 0–4**, `'causal-object'` execution is **disabled**. Any genesis, domain contract, or `InputFrontier` specifying `orderingMode: 'causal-object'` MUST be rejected deterministically with `ORDERING_MODE_INACTIVE`. During Phases 0–4, **both owned and shared resource objects execute exclusively on `'settled-sequence'`**.

#### Why Naive Causal Confluence Is False Under the Current State Model (`P0.9`)

A naive commutativity claim:

```text
inputs(T1) ∩ inputs(T2) = ∅  ⟹  apply(apply(S, T1), T2) == apply(apply(S, T2), T1)
```

is **false** under Chronolog's current domain state model even with history-independent `@chronolog/prolly` trees:

* **Counterexample (shared topic head overwrite):** Let `T1` transfer owned object `A` and `T2` transfer disjoint owned object `B` on the same ledger topic `"coins"`. Executing `[T1, T2]` sets `topicLastOps["coins"] = T2`; executing `[T2, T1]` sets `topicLastOps["coins"] = T1` ([`domain-fold.ts:1010–1012`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L1010-L1012)). Logical coin balances agree, yet `headsRoot` and `domainStateRoot` diverge! Prolly history independence cannot reconcile two different logical maps.
* The same order-dependence arises across shared resource supply counters, minted-NFT uniqueness tables, mutable reference reads, deterministic receipt/effect slots, and batch-wide fuel budgets.

#### Eight Mandatory Qualification Gates Before Future Activation (`P0.9`)

`'causal-object'` MUST NOT be activated in any future phase until a dedicated distributed protocol specification and formal verification suite satisfies **all eight gates**:

1. **Complete conflict footprints:** Formal conflict relation covering not only consumed `(objectId, version)` inputs, but also topic/author heads, shared supply counters, NFT uniqueness sets, mutable reference reads, effect/receipt slots, and fuel accounting.
2. **Unified cross-lane exclusion:** A single exclusion mechanism preventing an owned object `X` from being concurrently consumed by an ownership-certified fast-path transaction and a shared-lane ordered transaction.
3. **Atomic multi-input locking:** Lock acquisition protocol for multi-input owned transactions that prevents partial-lock deadlocks across validators.
4. **Progress under split votes:** Liveness mechanism resolving split validator locks caused by an equivocating owner (e.g., 2 of 4 validators lock `A` and 2 lock `B` under threshold 3) without violating safety if a delayed certificate later arrives.
5. **Safe lock transfer across epochs:** Protocol carrying active object locks, pending certificates, and equivocation evidence safely across committee epoch changes and takeovers.
6. **Deterministic metadata updates:** Fast-path state commitment design eliminating order-dependent topic heads, author heads, and sequential receipt indices from commuting transitions.
7. **Explicit certification-time semantics:** Resolution of the circularity where validators must evaluate time-dependent predicates before an ownership certificate's timestamp exists.
8. **Separation of per-object closure from global state-root certification:** Exact definition of how per-object certified causal closures compose with global `DomainHeader` / `ExecutionFrontier` commitments without forcing sequential global state roots on the fast path.

---

### 3.4 Mode Comparison Matrix

| Property | `'authored-crdt'` (**Active**) | `'settled-sequence'` (**Active**) | `'causal-object'` (**Reserved / Inactive in PR-A & Phases 0–4**) |
|---|---|---|---|
| **Status in Phases 0–4** | Active | Active (all economic ledgers & authority) | **Disabled (`ORDERING_MODE_INACTIVE`)** pending 8 gates (§3.3) |
| **Canonical Order** | `(authorTime ?? cutTimeMs, principalId, factId)` | Exact `(height, batchIndex)` (batch-atomic) | Future: causal DAG for `owned`; ordered lane for `shared` |
| **Null `authorTime` before settlement** | Provisional fallback `(provisionalObservedAtMs, principalId, factId)`; rebinds on settlement | Not used for order or time | Pending Gate 7 |
| **Uses `authoredThroughMs` watermark?** | Optional (required for `'prefix'` stability; distinct from `receiptWatermarkMs`) | Forbidden (`throughMs === null`) | Pending Gate 7 |
| **Late-authored offline fact** | Suffix rewind (or rejected if `<= authoredThroughMs`) | **Executed in full** at committed `(h, batchIndex)` | Pending Gates 1–5 |
| **`effectiveTimeMs`** | `fact.authorTime ?? cutTimeMs` | Strictly `batch.effectiveTimeMs` (monotonic) | Pending Gate 7 |
| **Batch fuel accounting** | Per cut / statement | Shared `perStatementMaxFuel` across full batch | Pending Gate 1 |
| **Retroactive withdrawals** | Allowed only per policy before closed horizon | **Forbidden** across settled prefix | Pending Gate 1 |
| **Rewinds settled facts?** | Provisional / open-horizon suffix only | Never on protected economic profiles (§5.1) | Pending Gates 2–5 |
| **Primary workloads** | Collaborative docs, notes, chat, drafts | Authority, resource ledgers, escrows, auctions, effect outbox | Future high-throughput owned transfers after qualification |

---

## 4. Domain Isolation, Authenticated Authority Linking & Co-Settlement (`CR-2`, `P0.3`)

### 4.1 Domain as the Strict Execution & Commitment Boundary

Under `CR-2`, Chronolog retires the legacy flat `'public'` storage partition where all public topics shared one `partitionRoot('public')`. Instead:

1. **Disjoint state commitments:** Every domain `d` (`authority`, `collab`, `resources`, or an encrypted key-group domain) owns an isolated `DomainFoldEngine`, isolated `DomainSettlementTracker`, and independent `DomainHeader` → `domainStateRoot(d)`.
2. **Single-domain atomic write enforcement:** A `SignedFact` whose command/upgrade parts touch topics belonging to more than one domain is deterministically rejected with `CROSS_DOMAIN_WRITE` ([`domain-fold.ts:689–698`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L689-L698)).
3. **Strict read isolation:** A non-default domain `d` can read ONLY its own topics (`FlowRuleViolationError` on any ambient read of another domain, [`domain-fold.ts:889–900`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L889-L900)). Cross-domain reliance MUST be explicit, immutable, and pinned in `CommittedDependencyLinks` or embedded by canonical cryptographic digest inside the fact payload.

### 4.2 Authenticated Authority Execution Linking & Exact Co-Settlement Semantics (`P0.3`)

Authority and control (`grants`, `bindings`, `seals`, `withdraw`, `fuelBudget`, scoped `principalId -> ML-DSA-65 pubkey` directory) reside exclusively in the dedicated **`authority`** domain (evaluated via `@chronolog/datalog` / `authority-jet.wasm`).

Upstream [`codec.ts:152–184`](file:///home/werg/chronolog/packages/kernel/src/codec.ts#L152-L184) currently links only `authorityStatementHash` (an input statement hash, which does NOT authenticate the resulting authority register state) and [`consensus-state.ts:616–625`](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts#L616-L625) checks staleness only if a caller happens to pass `linkedAuthorityTimeMs`. Under `CR-2` / `CR-4`, every `InputFrontier` MUST commit `CommittedAuthorityLink` (`{ authorityHeight, authorityStatementHash, authorityRoot }`) and every fold MUST supply an authenticated `VerifiedAuthorityCut` (§2.0):

**Normative verification & execution rules:**

1. **Monotonicity:** Across consecutive heights of domain `d`, `authorityHeight` MUST be monotonically non-decreasing: `stmt[h].authorityLink.authorityHeight >= stmt[h - 1].authorityLink.authorityHeight`.
2. **Statement AND execution root authentication (`P0.3`):**
   * `authorityLink.authorityStatementHash` MUST match the verified `authority` domain input statement at `authorityHeight`.
   * `authorityLink.authorityRoot` MUST match the **verified `domainStateRoot` of `authority`** after executing through `authorityHeight`—authenticated independently by the verifier via `local-replay`, a policy-accepted `chronolog-checkpoint/v3`, a `committee-exec-cert` on `authority`, or a `validity-proof` (`AUTHORITY_EXECUTION_ROOT_MISMATCH` on mismatch; `AUTHORITY_EXECUTION_UNVERIFIED` if absent). An application statement's own claim of `authorityRoot` is NEVER trusted without verifying `authority` execution!
3. **Mandatory staleness bound (`maxLinkLagMs`):** `DomainSettlementTracker` MUST unconditionally require `authorityCut.authorityTimeMs` and reject any normal statement where `batch.effectiveTimeMs - authorityCut.authorityTimeMs > contract.maxLinkLagMs` with `STATEMENT_LINK_STALE` (eliminating optional caller omission).
4. **Stratified fold evaluation & withdrawal ban:** When folding batch `h`, `DomainFoldEngine` queries `authority` strictly at `authorityRoot` (`authorityHeight`) ([`domain-fold.ts:711–823`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L711-L823)). A later authority revocation or grant change at `authorityHeight' > authorityHeight` NEVER retroactively invalidates already-settled heights. On `'settled-sequence'` domains, retroactive `withdraw` application across settled heights ([`log-session.ts:1819–1820`](file:///home/werg/chronolog/packages/peer-session/src/log-session.ts#L1819-L1820)) is forbidden.
5. **Exact authority link modes (`AuthorityLinkMode`):**
   * **`'linked'`:** Domain `d` links an independently settled `authority` height whose verified `authorityTimeMs` satisfies `0 <= batch.effectiveTimeMs - authorityTimeMs <= contract.maxLinkLagMs`. Appropriate for collaborative domains and loosely coupled resource domains.
   * **`'co-settled'`:** Domain `d` and `authority` share **one settlement contract and committee** and advance in **atomic consensus rounds**. Each settled consensus round `r` commits a joint round envelope `(authorityBatch?, domainBatch)` sharing one consensus `effectiveTimeMs`:
     1. `authorityBatch` (if non-empty) executes **strictly first**, advancing `authorityHeight` to `a_r` and deterministically producing `authorityRoot(a_r)`.
     2. `domainBatch` executes **strictly second**, pinned to `authorityLink = { authorityHeight: a_r, authorityStatementHash: hash(authorityStmt(a_r)), authorityRoot: authorityRoot(a_r) }`.
     3. Link lag is identically zero (`maxLinkLagMs === 0n`), and any revocation settled in round `r` takes effect immediately for `domainBatch` in round `r` without affecting rounds `< r`.
   * **`'co-settled-censorship-resistant'`:** `'co-settled'` under a weighted Byzantine committee (`tendermint-bft`, `3 * quorumWeight > 2 * totalWeight`, `CR-7`) so no single sequencer can censor an authority revocation or freeze prior to settling a competing application batch.

### 4.3 Coexistence of Collaborative and Settled Domains (The Document-Digest Invariance Rule)

Consider the defining Minimal Core demonstration ([Spec 06 §3](06-COMPOSITION-AND-MINIMAL-CORE.md)): Alice and Bob collaboratively draft a purchase agreement offline, sign the exact bilateral agreement terms, fund an escrow bound to that agreement, and later continue editing the draft (including backdated offline edits).

This works identically whether `collab` (`'authored-crdt'`) and `resources` (`'settled-sequence'`) live inside **one log** (sharing one `authority` domain) or across **two sovereign logs** (connected via `CertifiedExport` / `foreignImports`):

```text
Log L (Single Log Topology — Active Phases 0–4)
 ├── domain: "authority"  ('settled-sequence', BFT / governed)
 │     └── heights a_0, a_1, a_2 ...  (scoped principal directory, grants, seals, bindings)
 │
 ├── domain: "collab"     ('authored-crdt', open/notary, suffix-rewindable)
 │     └── doc_v1 (documentDigest D1) ──[later backdated offline edit]──► doc_v2 (D2)
 │         domainStateRoot('collab') CHANGES on rewind
 │
 └── domain: "resources"  ('settled-sequence', weighted BFT committee)
       └── height h=5 links VerifiedAuthorityCut(a_2, authorityRoot(a_2))
           Escrow E funded with signed BilateralAgreementCore -> agreementDigest = A1
           (binding documentDigest = D1, documentRef, participants, terms, target log/domain)
           domainStateRoot('resources') IS BIT-FOR-BIT INVARIANT to collab edits!
```

**Exact Invariance Rule (No Retroactive Contamination):**

1. A settled transition in `resources` MUST NEVER take a live/mutable read dependency on a topic inside an `'authored-crdt'` domain.
2. To bind an economic transition to collaborative content without manufacturing prefix stability for a revisable document (`P0.12`), the funding transition embeds the canonical **`agreementDigest = SHA-256("chronolog-ledger/agreement/v1" || encodeLedgerCbor(BilateralAgreementCore))`** ([Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)) signed directly by the participating principals—binding the immutable `documentDigest` / `documentRef` of `doc_v1`, participants, target `(logId, domainId)`, asset, terms, and authority cut—OR an explicit `CommittedDependencyLinks` cut referencing a prefix-stable source cut.
3. Because `DomainHeader('resources')` commits strictly to `resources`'s own `topicsRoot`, `prefixBindingsRoot`, `headsRoot`, `sealsRoot`, `requestRoot`, and `receiptsRoot`, any subsequent or late-arriving offline edit in `collab` (even one backdated before `h = 5` that rewinds `collab` past `doc_v1`) modifies ONLY `domainStateRoot('collab')`.
4. `InputFrontier('resources', 5)`, `ExecutionFrontier('resources', 5)`, `CertifiedFrontier('resources', 5)`, and the escrow's verification predicate against `agreementDigest` remain **100% bit-for-bit unchanged** (`TS-05`).

---

## 5. Recovery Fences, Protected Economic Prefixes, Checkpoint v3 & Fault Isolation

### 5.1 Takeovers, Verifier Clocks, Recovery Fences & Globally Protected Economic Prefixes (`P0.17`)

#### Eliminating Local Dispatch Dependence from Consensus Validity (`P0.17`)

Upstream `DomainSettlementTracker` ([`consensus-state.ts:297–303,477–490`](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts#L297-L303)) previously protected heights marked via a local `markIrreversibleEffectReleased(height)` call. That design is **unsound** because local dispatch state is not part of consensus:

> **Split-history counterexample (`P0.17`):** Replicas `A` and `B` hold identical settlement histories through height `5`. Replica `A` dispatches an external fulfillment webhook and locally marks height `5` irreversible. Replica `B` does not dispatch webhooks. A governed takeover is proposed from `anchorHeight = 4`. Replica `A` rejects it; Replica `B` accepts it. The two replicas permanently diverge on the canonical settlement history solely because of a local side effect!

**Mandatory fix (`CR-5`, `P0.17`):**
* **`markIrreversibleEffectReleased` is RETIRED from `DomainSettlementTracker` and MUST NEVER affect settlement or takeover validity.**
* Local effect delivery tracking ([`effect-delivery.ts:139–175`](file:///home/werg/chronolog/packages/peer-session/src/effect-delivery.ts#L139-L175)) remains strictly local operational state for idempotency and uncertain-outcome handling.
* Durable application effects MUST be committed deterministically inside `DomainHeader.receiptsRoot` (the authenticated outbox topic/root backed by sealed query-based release per [`effects-program.ts:30–49`](file:///home/werg/chronolog/packages/peer-session/src/effects-program.ts#L30-L49) and [`effect-release.ts:197–240`](file:///home/werg/chronolog/packages/peer-session/src/effect-release.ts#L197-L240)), never left only in an ephemeral in-memory array dropped across checkpoints ([`domain-fold.ts:585–615`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L585-L615)).

#### Contract-Level Prefix Protection Policy

A domain's `SettlementContract` declares an explicit, immutable-per-epoch `TakeoverClause` whose `prefixProtection` mode is a **global contract property**, identical on every replica:

```ts
export type PrefixProtectionMode =
  /** Collaborative / sovereign domains permitting governed or timed standby recovery with recoveryFence. */
  | 'none'
  /**
   * Protected economic profiles (mandatory for resource ledgers & irreversible economic settlement):
   * ALL certified settlement prefixes are globally protected by contract policy,
   * timed takeovers are unconditionally forbidden, and epoch handoff requires a unique
   * authenticated handoff fencing the outgoing authority (or explicit halt / economic migration).
   */
  | 'all-certified-prefixes'

export interface TakeoverClause {
  readonly prefixProtection: PrefixProtectionMode
  /** Governed recovery signers: principalId -> positive u64 weight (CR-3, CR-7). */
  readonly governedSigners: ReadonlyMap<string, U64>
  readonly governedThreshold: U64                         // > 0n, <= sum(governedSigners)
  /** Allowed ONLY when `prefixProtection === 'none'`; MUST be absent/empty for `'all-certified-prefixes'`. */
  readonly timedStandbys?: ReadonlySet<string>
  readonly timedDelayMs?: U64                             // positive integer ms
}
```

*(Under `CR-7`, BFT committee signers and thresholds use positive `u64` weights with strict quorum intersection `3 * quorumWeight > 2 * totalWeight`, tested against asymmetric weights `[4, 1, 1, 1]`; Raft retains ordinary majority-by-member CFT semantics.)*

#### Normative Takeover & Handoff Rules

Every takeover or epoch-handoff statement (`stmt.takeover = { kind: 'governed' | 'timed' | 'fenced-handoff', anchorHeight: U64, preTakeoverEpoch: U64, handoffFenceQcCbor?: Uint8Array }`) MUST satisfy all rules in order:

1. **Exact anchor & epoch continuity:**
   * `stmt.epoch === preTakeoverEpoch + 1n` (`TAKEOVER_INVALID_EPOCH_BUMP`), and `preTakeoverEpoch === contract.epoch` (`TAKEOVER_EPOCH_MISMATCH`).
   * `stmt.height === anchorHeight + 1n` (`TAKEOVER_INVALID_HEIGHT`), `anchorHeight <= tipHeight` (`TAKEOVER_ANCHOR_BEYOND_TIP`).
   * The tracker holds `anchorRec = history.get(anchorHeight)` (`TAKEOVER_ANCHOR_UNKNOWN` — fail closed if pruned), with `anchorRec.epoch === preTakeoverEpoch` (`TAKEOVER_ANCHOR_EPOCH_MISMATCH`) and `stmt.predecessorHash === anchorRec.statementHash` (`TAKEOVER_PREDECESSOR_MISMATCH`).
2. **Rules for Protected Economic Profiles (`prefixProtection === 'all-certified-prefixes'`, `P0.17`):**
   * **Timed takeovers are unconditionally forbidden:** Any `kind: 'timed'` takeover is rejected (`ECONOMIC_PROFILE_TIMED_TAKEOVER_FORBIDDEN`).
   * **Unfenced governed takeovers are unconditionally forbidden:** A replica's local `tipHeight` CANNOT exclude an unseen valid certificate at `h > anchorHeight` held by another replica. Therefore any takeover that rewrites `anchorHeight < tipHeight` OR lacks a cryptographic **handoff fence certificate** (`handoffFenceQcCbor`) is rejected (`ECONOMIC_PREFIX_REQUIRES_FENCED_HANDOFF`).
   * **Unique authenticated handoff (`kind: 'fenced-handoff'`):** Accepted ONLY if `handoffFenceQcCbor` carries a valid weighted quorum certificate (`settlementReadinessPreimage`, [Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)) from the outgoing `preTakeoverEpoch` committee (intersecting every possible outgoing commit quorum!) attesting that:
     1. The outgoing committee has **permanently halted signing** any height `> anchorHeight` in `preTakeoverEpoch`, AND
     2. `anchorHeight` is the unique highest certified height in `preTakeoverEpoch` (by quorum intersection, no honest or delayed replica can hold a valid commit QC at any height `> anchorHeight` in `preTakeoverEpoch`, unless an active-epoch committee equivocation occurred, which emits slashable `EquivocationEvidence` and halts!), AND
     3. The successor contract/epoch is authorized by `governedThreshold` (if reconfiguring the committee).
   * **Fail-closed halt or explicit economic migration:** If the outgoing committee loses liveness such that no `handoffFenceQc` can be formed (e.g., permanent destruction of `> f` outgoing validator keys), the domain MUST **remain halted** rather than rewinding potentially certified prefixes. Recovery proceeds only via an **explicit economic migration** to a new domain/log identity carrying forward verified redeemed/consumed claim records ([Spec 03](03-RESOURCES-AND-AUTHORITY.md)).
3. **Rules for Non-Economic Profiles (`prefixProtection === 'none'`):**
   * **Verifier-clock enforcement (timed takeovers & skew defense):**
     * Timed takeovers MUST anchor strictly at `tipHeight` (`TAKEOVER_TIMED_ANCHOR_NOT_TIP`).
     * The verifier MUST supply its own clock `nowMs: U64` (`TAKEOVER_TIMED_NEEDS_VERIFIER_CLOCK` if absent).
     * Future-dating check: `stmt.effectiveTimeMs <= nowMs + maxFutureSkewMs` (default `60_000n` ms) is enforced on **both** timed takeovers (`TAKEOVER_TIMED_FUTURE_DATED`) and ordinary statements (`STATEMENT_FUTURE_DATED`), preventing a malicious sequencer from dating its final statement into the future to delay standby takeover.
     * Silence check: BOTH `nowMs - anchorRec.effectiveTimeMs >= timedDelayMs` AND `stmt.effectiveTimeMs - anchorRec.effectiveTimeMs >= timedDelayMs` MUST hold (`TAKEOVER_TIMED_DELAY_NOT_MET`).
   * **Monotonic `recoveryFence`:**
     * When a recovery principal is revoked (`revokeRecoveryPrincipal(principalId, atHeight)`), `revokedRecoverySigners` adds that principal and `recoveryFence = max(recoveryFence, atHeight)`.
     * Timed takeovers with `anchorHeight < recoveryFence` are unconditionally rejected (`TAKEOVER_BELOW_RECOVERY_FENCE`), preventing a revoked standby from resurrecting itself by anchoring before its revocation height.
     * **Anti-griefing invariant:** Ordinary statements NEVER advance `recoveryFence`. Only `revokeRecoveryPrincipal` or a `governed` takeover (clamped to `min(stmt.height, stmt.recoveryFence)`) may advance it.
     * Governed takeovers on `'none'` profiles are never blocked by `recoveryFence`.
4. **Voiding deposed statements (`prefixProtection === 'none'` only):** Upon accepting a valid takeover at `stmt.height = anchorHeight + 1n` on a `'none'` profile, all held statements at heights `h >= stmt.height` from `preTakeoverEpoch` are dropped from `history`, `contract` updates to `successorContract` (or bumped `epoch`), and `ExecutionFrontier` rewinds to `anchorHeight` before folding `stmt.height`. On `'all-certified-prefixes'`, no certified height `>= stmt.height` can exist without committee equivocation, so zero certified heights are ever voided.

---

### 5.2 Equivocation, Takeover Conflicts & Deposed-Epoch Isolation

`DomainSettlementTracker` enforces a strict distinction between **active-epoch faults (which halt)** and **deposed-epoch faults (which emit slashing evidence without halting)**:

| Condition | Tracker Result | Halts Active Domain? | Evidence Emitted | How Resolved |
|---|---|---|---|---|
| **Same-epoch equivocation in active epoch:** Two distinct valid quorum statements at `(activeEpoch, h)` sharing `>= 1` committee signer | `status: 'equivocation'` | **Yes** (`haltedEquivocation`) | `EquivocationEvidence` naming exact `offendingSigners` (guaranteed non-empty by quorum intersection) | On `'none'`: valid `governed` takeover lifts halt. On `'all-certified-prefixes'`: explicit economic migration (or uniquely fenced handoff if equivocation was pre-commit) |
| **Competing valid takeovers / handoffs:** Two distinct *authorized and valid* takeovers at the same `(preTakeoverEpoch, anchorHeight)` | `status: 'takeover-conflict'` | **Yes** (`haltedTakeoverConflict`) | `TakeoverConflictEvidence` (`statementHashA`, `statementHashB`) | Valid `governed` takeover (`'none'`) or explicit economic migration (`'all-certified-prefixes'`) |
| **Invalid / early / unfenced / unauthenticated takeover** | `status: 'rejected'` | **No** (anti-DoS: unauthenticated peers can never halt a domain) | None | Ignored |
| **Old-epoch statement after takeover (`stmt.epoch < activeEpoch`), non-conflicting** | `status: 'superseded'` | **No** (does not falsely slash an honest partitioned primary) | None | Ignored |
| **Old-epoch equivocation (`stmt.epoch < activeEpoch`):** Conflicts with previously seen `(oldEpoch, h)` by overlapping signers | `status: 'superseded'` with `equivocation` | **No** (deposed epoch no longer settles anything) | Appended to `deposedEquivocations` for slashing / audit | Active epoch continues uninterrupted |

---

### 5.3 Sole Canonical `chronolog-checkpoint/v3` Schema & Safe Cutover (`CR-3`, `P0.5`)

#### Preserving the Checkpoint-First Cold-Read Invariant

Chronolog's firm invariant remains unchanged: **readers of page logs start from verified checkpoints (`installCheckpoints`) and fold only the tail (`O(facts after checkpoint)` signature verifications and reducer calls); full replay from genesis is strictly opt-in (`checkpoints.trust = 'none'`, Paranoid logs) or used when complete history is available and no acceptable checkpoint exists.**

#### Upstream Format Reality & Pruning Constraint (`P0.5`)

Live upstream code does **NOT** currently implement `chronolog-checkpoint/v2`:
* [`log-session-checkpoint-format.ts:11,41–69`](file:///home/werg/chronolog/packages/peer-session/src/log-session-checkpoint-format.ts#L11-L69) defines `LOG_CHECKPOINT_FORMAT = 'chronolog-notary-checkpoint/v1'` with a JSON-via-`encodeLogWire` header wrapped in CBOR.
* [`log-service-runtime.ts:775–799`](file:///home/werg/chronolog/packages/peer-session/src/log-service-runtime.ts#L775-L799) explicitly permits pruning historical arrival-ordered fact bodies, while [`log-session-persistence.ts:42–47`](file:///home/werg/chronolog/packages/peer-session/src/log-session-persistence.ts#L42-L47) drops unrecognized checkpoint bases.
* Therefore, **automatic fallback to genesis replay is NOT generally possible on pruned logs**—and this specification MUST NEVER promise automatic genesis rebuild as a universal upgrade path.

#### Sole Authoritative `CheckpointHeaderV3` Schema (Imported Verbatim by Spec 05)

`chronolog-checkpoint/v3` is encoded exclusively via `encodeLedgerCbor` ([Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)). This schema is the **only** `chronolog-checkpoint/v3` definition in the specification suite (reconciling all prior Spec 02 / Spec 05 field divergences):

```ts
export interface CheckpointHeadsDetail {
  /** `@chronolog/prolly` root over `topic -> lastAcceptedFactId` (null if empty). */
  readonly topicLastOpsRoot: Digest32 | null
  /** `@chronolog/prolly` root over 32-byte `principalId -> [factId, effectiveTimeMs]` (null if empty). */
  readonly authorLastOpsRoot: Digest32 | null
}

export interface CheckpointHeaderV3 {
  readonly format: 'chronolog-checkpoint/v3'
  readonly logId: Digest32
  readonly domainId: string
  readonly orderingMode: 'authored-crdt' | 'settled-sequence'
  /** Exact tagged InputFrontier at the checkpoint cut (carries height/cursor, epoch, statementHash, throughMs, authorityLink, dependencies). */
  readonly inputFrontier: InputFrontier
  /** Exact ExecutionFrontier at the checkpoint cut ([inputFrontierHash, domainStateRoot, statementFuelUsed], zero diagnostics). */
  readonly executionFrontier: ExecutionFrontier
  /**
   * Full 9-root DomainHeader whose `hashDomain('domainHeader', encodeLedgerCbor(domainHeader))`
   * MUST equal `executionFrontier.domainStateRoot`. Enables lazy Prolly hydration of topics
   * (including LedgerTopicState inside topicsRoot), prefixBindings, heads, seals, requests, and receipts.
   */
  readonly domainHeader: DomainHeader
  /** Explicit subroots of `domainHeader.headsRoot` for immediate lazy hydration. */
  readonly headsDetail: CheckpointHeadsDetail
  /** Exact number of signed facts folded up to this checkpoint cut (matches `inputFrontier.factCount`). */
  readonly entryCount: U64
  /**
   * Required in `'authored-crdt'` mode when `entryCount > 0n`; MUST be omitted in `'settled-sequence'`.
   * Commits the maximum canonical sort key folded into the checkpoint.
   */
  readonly lastAuthorKey?: {
    readonly effectiveTimeMs: U64
    readonly principalId: PrincipalId     // 32-byte bstr (CR-3)
    readonly factId: Digest32
  }
  /** Monotonic withdrawn-fact commitment at `inputFrontier.authorityLink.authorityHeight`. */
  readonly withdrawnCount: U64
  readonly withdrawnRoot: Digest32 | null
  /** Bounded DomainSettlementTracker state (tip + fence + revocations + halts + prefixProtection state; never full history). */
  readonly trackerSnapshot: SettlementTrackerSnapshot
  /**
   * Content hashes (bstr(32)) bundled inline in the checkpoint payload's `nodes` array.
   * Any referenced CAS roots omitted due to payload budget are declared separately and
   * reflected in `AvailabilityClaim` (`continuation-complete` vs. `history-complete`, Spec 01).
   */
  readonly nodes: readonly Digest32[]
}
```

#### Verification & Acceptance Gate (`installCheckpoints`)

Before installing a `chronolog-checkpoint/v3` candidate on an empty (or explicitly `rebase`-marked `prunedBehind`) domain, a reader MUST verify all six gates:

1. **Identity & format:** `header.format === 'chronolog-checkpoint/v3'`, `header.logId === session.logId`, `header.domainId` exists with matching `orderingMode`, and `header.entryCount === header.inputFrontier.factCount`.
2. **Internal commitment binding:**
   * `hashDomain('inputFrontier', encodeLedgerCbor(header.inputFrontier)) === header.executionFrontier.inputFrontierHash`;
   * `hashDomain('domainHeader', encodeLedgerCbor(header.domainHeader)) === header.executionFrontier.domainStateRoot`;
   * `header.headsDetail` hashes to `header.domainHeader.headsRoot`.
3. **Input & authority chain verification:**
   * `header.inputFrontier` (`statementHash`, `epoch`, `height` / `notaryId`) is verified in the domain's settlement chain or notary cursor.
   * `header.inputFrontier.authorityLink` (`authorityHeight`, `authorityStatementHash`, `authorityRoot`) does not exceed the reader's verified `authority` frontier (`CHECKPOINT_AUTHORITY_AHEAD`) and matches the reader's verified `authorityRoot` at `authorityHeight` (`AUTHORITY_EXECUTION_ROOT_MISMATCH`).
4. **Assurance policy & honest classification (`CR-5`):**
   * The checkpoint's `ExecutionCertification` satisfies the reader's `AcceptancePolicy` ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md)):
     * Default page-log policy: ML-DSA-65 claim signed by an `owner` or `admin` in `authority` registers at `authorityHeight` (refused if `approvalScope === 'every'`, `CHECKPOINT_PARANOID_LOG`).
     * High-assurance / ledger policy: weighted committee execution cert (`committee-exec-cert`, `CR-7`), Phase 5 `validity-proof` (`CR-8`), or `checkpoints.trust = 'none'` (full genesis replay).
   * **Honest trust classification:** Installing a signed owner/admin checkpoint classifies execution as `checkpoint-trusted` in `VerifiedClaim` (and availability as `continuation-complete`, not `history-complete`)—it MUST NEVER be silently promoted to `local-replay`, `committee-attested`, or `validity-proven`.
5. **Bundle integrity:** Every digest in `header.nodes` is present in the bundle and verified via `cas.putManyVerified`.
6. **Mode-specific continuation preconditions (Checkpoint Equivalence Condition):**
   * **`'authored-crdt'`:** `header.withdrawnCount >= latestAuthority.withdrawnCount` (`CHECKPOINT_WITHDRAWN`) AND every tail fact after the checkpoint satisfies `orderKey(fact) > header.lastAuthorKey` (if any tail fact sorts at or before `header.lastAuthorKey`, the checkpoint cannot be continued without rewinding before it; refuse/invalidate the base and replay from an earlier base if unpruned, or fail closed with `HISTORY_UNAVAILABLE` if pruned).
   * **`'settled-sequence'`:** Tail `VerifiedSettlementBatch` heights start strictly at `header.inputFrontier.height + 1n` chained to `header.inputFrontier.statementHash`, AND `header.withdrawnCount` matches (retroactive withdrawals over settled heights are forbidden).

#### Safe Pre-Launch Cutover & Pruning Rules (`P0.5`)

Because upstream hosts may prune historical arrival-ordered fact bodies ([`log-service-runtime.ts:775–799`](file:///home/werg/chronolog/packages/peer-session/src/log-service-runtime.ts#L775-L799)) and changing authored ordering changes genesis identity ([`log-session-genesis.ts:54–57`](file:///home/werg/chronolog/packages/peer-session/src/log-session-genesis.ts#L54-L57)), transitioning from `chronolog-notary-checkpoint/v1` to `chronolog-checkpoint/v3` follows **exactly one** of three explicit rules:

1. **Pre-launch genesis reseed (default for pre-launch dev/test profiles):** Disposable pre-launch logs reseed cleanly under the new versioned genesis and publish `chronolog-checkpoint/v3` from the start.
2. **Explicit certified migration from complete history:** For any pre-launch log that must be preserved, an operator runs an explicit migration tool over the **complete, unpruned history** to emit a certified `chronolog-checkpoint/v3` base (or a new migrated genesis with verified continuity evidence) *before* retiring `v1` readers.
3. **Fail closed with `HISTORY_UNAVAILABLE` on pruned logs without a valid `v3` base:** If a `v3` reader encounters a legacy `v1` base (or no base) on a log whose historical fact bodies have been pruned and no acceptable `chronolog-checkpoint/v3` base is available, it MUST fail closed with deterministic error **`HISTORY_UNAVAILABLE`**—NEVER silently drop the base and claim automatic genesis replay will succeed.

#### Cold-Read Verification Accounting (`P0.5`)

Cold-read benchmarks and regression gates ([`log-checkpoint.test.ts:369–370`](file:///home/werg/chronolog/packages/peer-session/src/log-checkpoint.test.ts#L369-L370), which budgets `<= 2 * tail + 20` verifications because each notary tail entry carries both an author signature and a notary receipt signature) MUST report **separate counters** for:
* `authorSignatureVerifications` (`O(tailFacts)`),
* `receiptOrCommitteeQcVerifications` (`O(tailFacts)` for notary logs; `O(tailBatches * quorumSigners)` for committee logs),
* `checkpointClaimVerifications` (`O(1)`), and
* `authorityCutVerifications` (`O(distinct linked authority cuts)`).

---

### 5.4 Device Fault Isolation & Mid-Batch Interruption Continuation (`§4.3`)

A device fault MUST NEVER become a committed application rejection, or replicas with different local cache/network states would diverge on `ExecutionFrontier`:

* **Deterministic outcomes (COMMITTED):** `ProgramRejectedError`, `SovereignFuelExhaustedError`, `FlowRuleViolationError`, `CROSS_DOMAIN_WRITE`, `ASSUMPTION_FAILED`, `PATH_SEAL_*`, `UNAUTHORIZED_*`, `STATEMENT_GAS_LIMIT_EXCEEDED`, `AUTHORED_HORIZON_CLOSED`, `WITHDRAWAL_SETTLED_PREFIX_FORBIDDEN`. Every replica folding the same `VerifiedDomainInput` commits the identical state transition and advances.
* **Device faults (HALT & RETRY, ZERO COMMIT):** Missing CAS node (`MISSING_DEPENDENCY` / `CAS_MISSING_NODE`), structured `@chronolog/prolly` missing node (`ProllyMissingNodeError` / `ProllyMissingNodeInterrupt` per `CR-3` & `P0.13`, translating [`packages/prolly/src/tree.ts:183–186,266–269`](file:///home/werg/chronolog/packages/prolly/src/tree.ts#L183-L186) cleanly into `reason: 'missing-content', missing: [hash]`), missing bound program on this host, sandbox crash, or unexpected host error (`reason: 'host-fault'` / `HostFaultError`) MUST raise `FoldInterruptedError` ([`domain-fold.ts:270–330,1030–1033`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L270-L330)).

#### Exact Mid-Batch Interruption Continuation Cursor (`§4.3`)

When folding a `VerifiedSettlementBatch` (or `VerifiedNotaryCut`) interrupts at 0-based `batchOffset = i`, `FoldInterruptedError` MUST carry a complete, self-contained **`BatchInterruptionCursor`**:

```ts
export interface BatchInterruptionCursor {
  readonly logId: Digest32
  readonly domainId: string
  /** Exact statement identity of the interrupted batch/cut. */
  readonly statementHash: Digest32
  readonly epoch: U64
  readonly height: U64
  /** Exact 0-based index `i` of the interrupted fact inside the original `orderedFacts` array. */
  readonly batchOffset: number
  /** Exact remaining statement fuel budget (`perStatementMaxFuel - statementFuelUsed`). */
  readonly remainingStatementFuel: U64
  /** Exact cumulative fuel already consumed by committed prefix `orderedFacts[0 .. i - 1]`. */
  readonly statementFuelUsed: U64
  /** Exact pinned VerifiedAuthorityCut for this batch (prevents authority drift across retry). */
  readonly authorityCut: VerifiedAuthorityCut
  /**
   * Exact intermediate execution state after committing `orderedFacts[0 .. i - 1]`
   * and BEFORE folding `orderedFacts[i]` (`settledHeight` has NOT yet advanced).
   */
  readonly preFactExecutionFrontier: ExecutionFrontier
}
```

**Exact resumability invariant:**

1. Facts `0 .. i - 1` have committed atomically to the in-progress batch fold state (`domainHeader` roots, staged receipts, and `statementFuelUsed`).
2. Fact `i` and facts `i + 1 .. k - 1` commit **zero** mutations (all staged writes for fact `i` are discarded).
3. The domain's committed `settledHeight` and published `ExecutionFrontier` do **NOT** advance until the entire batch `0 .. k - 1` completes.
4. Once the missing CAS/Prolly node is fetched (or host fault clears), `DomainFoldEngine.resumeBatch(batch, cursor)` verifies `batch.statementHash === cursor.statementHash`, `batch.authorityCut` matches `cursor.authorityCut`, and current intermediate state matches `cursor.preFactExecutionFrontier`, then folds `batch.orderedFacts.slice(cursor.batchOffset)` under `cursor.remainingStatementFuel`.
5. The completed batch produces the **bit-identical** `DomainHeader`, `ExecutionFrontier`, `statementFuelUsed`, and `perStatementMaxFuel` enforcement as an uninterrupted fold.

---

## 6. Formal Properties, Model-Checking Obligations & Acceptance Tests

Every active obligation below is aligned with the authoritative roadmap in [Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md) and the 18 Phase 0 golden conformance vectors ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).

### 6.1 Lean 4 Formal Theorems

Formalized over the executable transition semantics in `chronolog-ledger`'s Lean 4 kernel model:

1. **`settled_sequence_prefix_stability`** *(Active — Phases 0–2)*
   ```lean
   theorem settled_sequence_prefix_stability
     (d : Domain) (hMode : d.mode = .settledSequence)
     (S₁ S₂ : InputPrefix) (hPrefix : S₁ ⊑ S₂)
     (hClosed : closedEnvironment d) (hValid : validChain S₂) :
     ∀ i < S₁.length,
       execFrontierAt (fold d S₂) i = execFrontierAt (fold d S₁) i
   ```
   *Appending any valid `VerifiedSettlementBatch` to a `'settled-sequence'` domain never alters any prior height's `ExecutionFrontier` or committed receipts.*

2. **`domain_isolation_noninterference`** *(Active — Phases 0–2)*
   ```lean
   theorem domain_isolation_noninterference
     (L : MultiDomainLog) (collab resources : DomainId) (hNe : collab ≠ resources)
     (e : Fact) (hTarget : targetDomain e = collab) :
     executionFrontier (applyFact L e) resources = executionFrontier L resources
   ```
   *Any write, suffix rewind, or late backdated offline edit in `collab` leaves `ExecutionFrontier(resources)` and any settled escrow's `agreementDigest` binding bit-for-bit unchanged.*

3. **`checkpoint_continuation_equivalence`** *(Active — Phases 0–2)*
   ```lean
   theorem checkpoint_continuation_equivalence
     (d : Domain) (P₁ P₂ : InputBatch)
     (hPre : checkpointContinuationPrecondition d P₁ P₂) :
     let ef₁ := fold d (genesis d) P₁
     let cp  := exportCheckpointV3 d ef₁
     fold d (restoreCheckpointV3 cp) P₂ = fold d (genesis d) (P₁ ++ P₂)
   ```
   *Restoring a verified `chronolog-checkpoint/v3` and folding the tail produces the bit-identical `ExecutionFrontier` as replaying from genesis.*

4. **`fold_interruption_resume_equivalence`** *(Active — Phases 0–2)*
   ```lean
   theorem fold_interruption_resume_equivalence
     (d : Domain) (s₀ : FoldState) (B : VerifiedSettlementBatch) (i : Nat) (hLt : i < B.orderedFacts.length) :
     let cursor := interruptAt d s₀ B i
     resumeBatch d B cursor = foldBatch d s₀ B
   ```
   *Interrupting a batch fold at any `batchOffset = i` via `FoldInterruptedError` carrying `BatchInterruptionCursor` and resuming yields bit-identical `DomainHeader`, `ExecutionFrontier`, and `statementFuelUsed` as an uninterrupted fold.*

5. **`protected_prefix_dispatch_independence_and_safety`** *(Active — Phases 1–4, `P0.17`)*
   ```lean
   theorem tracker_dispatch_independent
     (t : TrackerState) (msg : TrackerMessage) (dispA dispB : LocalDispatchLog) :
     stepTracker t msg = stepTracker t msg -- tracker transition function takes NO LocalDispatchLog argument

   theorem protected_economic_prefix_immutable
     (t : TrackerState) (stmt : SettlementStatement) (h : Nat)
     (hEcon : t.contract.takeoverClause.prefixProtection = .allCertifiedPrefixes)
     (hCert : certifiedAt t h) :
     (stepTracker t (.apply stmt)).history h = t.history h

   theorem recovery_fence_monotonic (t : TrackerState) (e : TrackerEvent) :
     (stepTracker t e).recoveryFence ≥ t.recoveryFence
   ```
   *Tracker validity is structurally independent of local effect-dispatch state; on protected economic profiles (`prefixProtection = .allCertifiedPrefixes`), no accepted transition (and zero timed takeovers) can ever rewrite any certified height; on non-economic profiles, `recoveryFence` never decreases and ordinary statements never advance it.*

6. **`causal_object_confluence`** *(DEFERRED / FUTURE PROTOCOL — Inactive in PR-A and Phases 0–4, `P0.9`)*
   *Explicitly deferred until a dedicated `'causal-object'` protocol satisfies all 8 qualification gates in §3.3 (specifically eliminating order-dependent `topicLastOps`/`authorLastOps` and shared-counter conflicts from commuting transitions).*

---

### 6.2 TLA+ Model-Checking Obligations

Three focused TLC models (bounded domains, exhaustive state-space exploration) MUST pass with zero invariant violations:

1. **`ThreeFrontierProgression.tla`**
   * **State:** `inputTip`, `execTip`, `certInputTip`, `certExecTip`, `certExecAncestry`, `missingCasNodes`, `checkpointBase`, `batchCursor`.
   * **Actions:** `SettleBatch`, `FoldBatchOrInterrupt` (emitting `BatchInterruptionCursor`), `FetchCasNode`, `ResumeInterruptedBatch`, `EmitInputCert`, `EmitLaggingExecCert`, `InstallCheckpointV3`, `ColdBootReplica`.
   * **Invariants:**
     * `ExecNeverExceedsInput`: `execTip <= inputTip`
     * `LaggingExecCertBoundToExactInputAndAncestry`: every certified execution state binds its own `executedInputFrontier` and a valid ancestry chain to `inputTip`
     * `FaultNeverCommitsOutcome`: a node with `missingCasNodes ≠ {}` never records a deterministic rejection for the blocked fact
     * `MidBatchResumeEquivalence`: resuming from `batchCursor` matches uninterrupted batch fold
     * `ColdBootEquivalence`: a `chronolog-checkpoint/v3`-booted replica reaches the bit-identical `ExecutionFrontier` as a genesis-replayed replica
2. **`TwoReplicaRecoveryAndPrefixSafety.tla`** *(Mandatory `P0.17` Two-Replica Obligation)*
   * **Participants:** Two replicas `ReplicaA`, `ReplicaB` with **independent local effect-dispatch histories**, an asynchronous network with **delayed/in-flight certificates**, outgoing/incoming committee signers, and bounded-skew verifier clocks `verifierClock[r]`.
   * **State:** `tracker[r]` (`epoch`, `tipHeight`, `history`, `recoveryFence`, `revokedStandbys`, `halted`, `deposedEquivocations`), `localDispatchedEffects[r]`, `inFlightCerts`, `verifierClock[r]`.
   * **Actions:** `AcceptNormalStatement(r)`, `DispatchLocalEffect(r)` (mutates ONLY `localDispatchedEffects[r]`), `DelayCert`, `DeliverDelayedCert(r)`, `RevokeStandby(r)`, `ProposeTimedTakeover(r)`, `ProposeGovernedTakeover(r)`, `FormHandoffFenceQC`, `ApplyFencedHandoff(r)`, `DeliverOldEpochStatement(r)`, `DeliverSameEpochEquivocation(r)`, `AdvanceClock(r)`.
   * **Invariants:**
     * `TwoReplicaDispatchIndependence`: whenever `ReplicaA` and `ReplicaB` have processed the same set of settlement messages (regardless of arbitrary differences between `localDispatchedEffects[A]` and `localDispatchedEffects[B]`), `tracker[A] = tracker[B]`.
     * `ProtectedEconomicPrefixAgreementUnderDelayedCerts`: when `prefixProtection = 'all-certified-prefixes'`, if `ReplicaA` holds a valid certified statement at height `h` (even if still delayed / unseen by `ReplicaB`), `ReplicaB` can NEVER accept any takeover or handoff that conflicts with `h` (unless active-epoch committee equivocation occurred, in which case `EquivocationEvidence` is emitted and the domain halts).
     * `EconomicProfileForbidsTimedTakeover`: `prefixProtection = 'all-certified-prefixes' ⇒` no timed takeover is ever accepted.
     * `NoRevokedStandbyResurrection`: on `'none'` profiles, no standby revoked at `r` ever succeeds with `anchorHeight < r`.
     * `NoFutureDatedDelayBypass`: an ordinary statement cannot push `anchor.effectiveTimeMs` past `verifierClock[r] + maxFutureSkewMs`.
     * `DeposedEquivocationNeverHalts`: `stmt.epoch < epoch ⇒ halted' = halted`.
     * `FencedHandoffLiveness`: whenever a quorum of outgoing signers is live and produces `handoffFenceQc`, epoch transition succeeds cleanly on both replicas.
3. **`MixedDomainIsolation.tla`**
   * **State:** `authorityHeight`, `authorityRoot`, `collabFacts` (`'authored-crdt'`), `resourcesBatches` (`'settled-sequence'`), `escrowAgreementDigest`.
   * **Actions:** `AdvanceAuthority`, `AuthorOfflineCollabEdit`, `RewindCollabOnLateEdit`, `SettleResourceEscrow(agreementDigest)`, `ReleaseEscrow`.
   * **Invariants:**
     * `CollabRewindZeroImpactOnResources`: any `RewindCollabOnLateEdit` step leaves `domainStateRoot(resources)` and `escrowAgreementDigest` bit-for-bit unchanged.
     * `HeightStratifiedAuthoritySafety`: revoking Alice at `authorityHeight = k + 1` never changes outcomes of a resource batch settled with `authorityLink = (k, authorityRoot(k))`.

---

### 6.3 Concrete Acceptance Tests (Phase 0–4 Gate)

Every test below MUST be covered by automated tests (in upstream `@chronolog/kernel` / `@chronolog/peer-session` and downstream `chronolog-ledger` conformance suites, aligned with the 18 Phase 0 golden vectors in [Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)):

| ID | Test Scenario | Required Assertion |
|---|---|---|
| **TS-01** | **Late-authored fact in `'settled-sequence'`** | Author fact `F` with `authorTime = 100n`. Settle height `h = 1n` at `effectiveTimeMs = 200n`. Deliver & settle `F` at `h = 2n` (`effectiveTimeMs = 300n`). Assert `F` is **NOT** dropped, folds at `(h = 2n, idx = 0)`, and observes `ctx.effectiveTimeMs === 300n`. |
| **TS-02** | **Batch-atomic order & shared `perStatementMaxFuel`** | Settle height `h = 1n` with batch `[F_later (authorTime=500n), F_earlier (authorTime=100n)]` in `'settled-sequence'` mode under a tight `perStatementMaxFuel` sufficient for 1.5 facts. Assert (a) `F_later` folds strictly before `F_earlier`, (b) `inputCommitment` rejects any reordered permutation, and (c) `F_earlier` fails deterministically with `STATEMENT_GAS_LIMIT_EXCEEDED` proving fuel did NOT reset between facts in the same batch. |
| **TS-03** | **Client clock manipulation blocked on economic expiry** | Escrow expires at `t = 1000n`. Author submits release fact with `authorTime = 900n` settled at `batch.effectiveTimeMs = 1050n` in `'settled-sequence'`. Assert deterministic rejection (`ESCROW_EXPIRED`) driven by `effectiveTimeMs = 1050n`. |
| **TS-04** | **`'causal-object'` fail-closed inactive gate (`P0.9`)** | Attempt to create a genesis, apply a `DomainContract`, or fold a `CausalObjectCutInput` with `orderingMode: 'causal-object'` in PR-A / Phases 0–4. Assert deterministic fail-closed rejection with `ORDERING_MODE_INACTIVE`. |
| **TS-05** | **Mixed-domain coexistence & document-digest invariance** | In one log (`authority`, `collab` `'authored-crdt'`, `resources` `'settled-sequence'`), settle escrow bound to signed `BilateralAgreementCore` (`agreementDigest` committing `doc_v1`). Inject backdated offline edit into `collab` triggering suffix rewind. Assert `domainStateRoot('collab')` changes while `domainStateRoot('resources')`, `ExecutionFrontier('resources')`, and escrow verification are bit-for-bit identical. |
| **TS-06** | **Authenticated `VerifiedAuthorityCut` & withdrawal ban (`P0.3`)** | Settle resource height `h = 1n` linking `authorityHeight = 1n` (Alice has `write`). Revoke Alice and publish a `withdraw` targeting `h = 1n` at `authorityHeight = 2n`. Assert (a) folding with a mismatched `authorityRoot` (even with valid `authorityStatementHash`) fails with `AUTHORITY_EXECUTION_ROOT_MISMATCH`, (b) `h = 1n` remains accepted on replay & checkpoint continuation (retroactive withdrawal rejected with `WITHDRAWAL_SETTLED_PREFIX_FORBIDDEN`), and (c) `h = 2n` (`authority@2n`) rejects Alice. |
| **TS-07** | **Non-economic timed takeover clock skew & `recoveryFence`** | On `prefixProtection: 'none'`, verify: (a) future-dated ordinary statement rejected (`STATEMENT_FUTURE_DATED`), (b) timed takeover without `nowMs` rejected (`TAKEOVER_TIMED_NEEDS_VERIFIER_CLOCK`), (c) timed takeover with `nowMs - anchor.effectiveTimeMs < timedDelayMs` rejected even if `stmt.effectiveTimeMs` claims delay passed, (d) revoked standby anchoring below `recoveryFence` rejected (`TAKEOVER_BELOW_RECOVERY_FENCE`), (e) ordinary statement cannot advance `recoveryFence`. |
| **TS-08** | **Two-replica dispatch independence & protected economic prefix (`P0.17`)** | Run Replicas `A` and `B` on `prefixProtection: 'all-certified-prefixes'` through `h = 5n`. Only `A` dispatches an external webhook. Submit (a) timed takeover → both `A` and `B` reject (`ECONOMIC_PROFILE_TIMED_TAKEOVER_FORBIDDEN`); (b) unfenced governed takeover at `anchorHeight = 4n` → both `A` and `B` reject identically (`ECONOMIC_PREFIX_REQUIRES_FENCED_HANDOFF`); (c) uniquely fenced handoff at `anchorHeight = 5n` with valid `handoffFenceQc` → both `A` and `B` accept identically; (d) conflicting old-epoch statement after handoff → `status === 'superseded'`, `deposedEquivocations.length === 1`, `halted === false`. |
| **TS-09** | **`chronolog-checkpoint/v3` cold-boot, counters & pruned `HISTORY_UNAVAILABLE` (`P0.5`)** | Publish `chronolog-checkpoint/v3` at `h = 256n` with 100 distinct 32-byte `principalId`s. Cold-boot reader with `v3` checkpoint + 10 tail facts: assert (a) bit-identical `ExecutionFrontier` vs. full genesis replay (`checkpoints.trust = 'none'`), (b) separate signature verification counters match `O(10)` author + receipt/QC verifications (preserving [`log-checkpoint.test.ts:369–370`](file:///home/werg/chronolog/packages/peer-session/src/log-checkpoint.test.ts#L369-L370) bound), (c) execution assurance stays classified `checkpoint-trusted`, and (d) opening a pruned log with only a legacy `v1` base and no `v3` base fails closed with `HISTORY_UNAVAILABLE`. |
| **TS-10** | **`FoldInterruptedError` + `BatchInterruptionCursor` & `ProllyMissingNodeError`** | Trigger both `CAS_MISSING_NODE` and `ProllyMissingNodeError` on `batchOffset = 3` of a `6`-fact settled batch under tight `perStatementMaxFuel`. Assert facts `0..2` committed to intermediate state, facts `3..5` uncommitted, `settledHeight` unchanged, and `err.cursor` carries exact `(statementHash, batchOffset: 3, remainingStatementFuel, authorityCut, preFactExecutionFrontier)`. Hydrate missing nodes and call `resumeBatch(batch, err.cursor)`: assert bit-identical `DomainHeader`, `ExecutionFrontier`, and `statementFuelUsed` vs. uninterrupted fold. |
| **TS-11** | **Lagging execution certificate exact input binding & ancestry (`P0.1`)** | Construct a `CertifiedFrontier` with `inputFrontier` at `h = 100n` and lagging `execution` at `h = 98n`. Assert verification succeeds when `execution.executedInputFrontier` matches `h = 98n` and `tipAncestry` links `98n → 100n`, and FAILS when `executedInputFrontier` is missing, its hash mismatches `executionFrontier.inputFrontierHash`, or `tipAncestry` does not connect `98n` to `100n`. Also assert `ExecutionFrontier` hash is invariant to presence/absence of local `CommandOutcomeRecord` diagnostics. |
| **TS-12** | **`'authored-crdt'` null `authorTime` & receipt vs. authored closure** | Submit a fact with `authorTime: null` in `'authored-crdt'` mode: assert deterministic provisional fallback sorting and deterministic rebinding upon `VerifiedNotaryCut`. Advance notary `receiptWatermarkMs` with `authoredThroughMs: null`: assert stability remains `'provisional'` (never promoted to `'prefix'`). Commit explicit `authoredThroughMs` and inject a backdated fact `<= authoredThroughMs`: assert deterministic `AUTHORED_HORIZON_CLOSED` rejection and `'prefix'` stability for facts below the closed horizon. |
