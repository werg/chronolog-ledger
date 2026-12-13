# 02 — Temporal Semantics

**Status:** Active Specification (Working Draft — Phase 0 Semantic Foundation)  
**Upstream Baseline:** [00 — Upstream Chronolog Refactors](00-CHRONOLOG-REFACTORS.md) (`CR-1`–`CR-8`)  
**Companion Specifications:** [01 — Computation and Evidence](01-COMPUTATION-AND-EVIDENCE.md) · `03 — Resources and Authority` · `05 — Authenticated State and Witnesses` · `06 — Composition Across Authorities`  
**Core Upstream References:** [`consensus-state.ts`](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts) · [`domain-fold.ts`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts) · [`codec.ts`](file:///home/werg/chronolog/packages/kernel/src/codec.ts) · [`log-session-checkpoints.ts`](file:///home/werg/chronolog/packages/peer-session/src/log-session-checkpoints.ts)

---

## 0. Problem Statement & Core Thesis

Distributed applications fail in subtle, costly ways when they conflate different notions of time and progress:

1. **Authored-time admission drops settled facts:** Legacy `SettlementAdmission` ([`settlement-admission.ts`](file:///home/werg/chronolog/packages/materializer/src/settlement-admission.ts#L46-L60)) excludes an operation settled at height `h = 2` if its client-claimed `authorTimestampMs` fell before height `h = 1`'s closed watermark `throughMs`. That is appropriate for an authored-chronology CRDT horizon, and broken for offline-authored payments, delayed reveals, or ordered ledgers.
2. **Chronological re-sorting overrides consensus order:** Legacy `settlementOrder` ([`interpreter-strategy.ts`](file:///home/werg/chronolog/packages/materializer/src/interpreter-strategy.ts#L382-L404)) sorts batch facts chronologically rather than honoring the sequencer or committee's committed batch order.
3. **Conflated frontiers break state-root verification:** Mixing input settlement with execution output produces contradictory commitments (height `h` committing state after `h - 1`, height `h` committing state after `h`, vs. upstream statements making zero execution claim) and prevents asynchronous execution, delayed reveals, or proof generation from advancing cleanly.
4. **Shared storage partitions leak temporal instability across domains:** Placing collaborative topics and settled resource topics in one flat `'public'` partition ([`kernel-roots.ts`](file:///home/werg/chronolog/packages/materializer/src/kernel-roots.ts#L68-L105)) causes late offline edits to mutate the state commitment covering settled economic transitions.

This specification defines exact temporal semantics on top of Chronolog's unified Domain / CALM runtime (`CR-1`–`CR-4`, `CR-7`–`CR-8`): **six distinct temporal facts**, **three independently advancing frontiers**, **three explicit per-domain ordering modes**, **domain-isolated height-stratified linking**, **recovery fences and takeover safety**, and **equivalence-preserving checkpoint continuation**.

> **Drafting discipline:** Consistent with [Spec 00 §4](00-CHRONOLOG-REFACTORS.md#L165-L174), type definitions below are normative semantic contracts, not frozen wire tags, until backed by Phase 0 executable semantics and conformance vectors.

---

## 1. Six Distinct Temporal Facts (Never Conflate Them)

Every fact, settlement statement, fold state, and read result in Chronolog and `chronolog-ledger` separates **six orthogonal temporal dimensions**:

| # | Temporal Fact | Canonical Field(s) | Authority / Producer | Trust & Semantics |
|---|---|---|---|---|
| **1** | **Authored time** | `SignedFact.authorTime` (`authorTimestampMs`) | Fact author (client device) | Self-reported wall-clock timestamp at signing. Optional (`null` permitted, and omitted from encrypted envelopes for author anonymity). Untrusted by consensus; may be arbitrarily skewed or offline. |
| **2** | **Receipt time** | `receivedAtMs` (local / notary receipt) | Receiving replica, relay, or notary | Observation time at a specific host. Non-canonical across peers unless signed into a settlement statement's `time` / `throughMs` watermark by the domain's settlement authority. |
| **3** | **Committed / settled position** | `(epoch, height, batchIndex)` or causal `(objectId, version)` | Domain settlement contract (`DomainSettlementStatement`) or ownership certifier | Canonical input-agreement coordinate. Fixes *what* inputs are admitted (and in `'settled-sequence'`, their exact order). Makes **zero** claim about application execution or validity. |
| **4** | **Execution position** | `execIndex` (fold step / topological rank) | `DomainFoldEngine` under pinned `DomainOrderingMode` | Position at which a fact is folded into domain state. Equals `(height, batchIndex)` in `'settled-sequence'`; may shift under suffix rewind in `'authored-crdt'`; is any valid linearization of the dependency DAG in `'causal-object'`. |
| **5** | **Effective application time** | `DomainFoldContext.effectiveTimeMs` / SQL `op_time()` | Kernel (derived deterministically per `DomainOrderingMode`) | The **only** clock visible inside deterministic reducers, CRL predicates, and SQL (`datetime('now')`, `op_time()`). Strictly pinned by mode rules (§3) so all replicas compute identical deadlines, expiries, and timelocks. |
| **6** | **Irreversibility / stability** | `ClaimEvidence.stability` (`provisional \| membership \| prefix`) + `ordering.faultModel` + recovery clause | Verifier evaluating `ClaimEvidence` against `AcceptancePolicy` (`CR-5`) | Not a timestamp and not a 1D finality rank. Expresses whether a fact's membership or executed meaning can still be rewound, superseded by takeover, or invalidated by unsettled dependencies. |

### 1.1 Hard Anti-Conflation Rules

Implementations MUST enforce the following separation invariants:

1. **Authored time never gates settled inclusion:** In `'settled-sequence'` and `'causal-object'` domains, a valid signed fact admitted into a settled batch at height `h` MUST NOT be dropped or excluded because `authorTimestampMs` precedes an earlier statement's `throughMs` or `time`.
2. **Client-claimed authored time never drives economic deadlines in settled domains:** In `'settled-sequence'` domains, `effectiveTimeMs` MUST be derived from consensus/settlement time (`statement.time`), never from untrusted `SignedFact.authorTime`. An author cannot backdate or postdate a transaction to bypass an escrow expiry, auction close, or timelock.
3. **Self-signed statement time never authorizes timed takeover:** When verifying a timed takeover, `DomainSettlementTracker` MUST measure elapsed silence against the verifier's own clock (`nowMs`), never solely against the standby's self-signed `statement.time` (§5.1).
4. **Input settlement never implies execution validity:** A fact appearing at settled position `(epoch, height, batchIndex)` may deterministically fold to `status: 'rejected'` or `'fuel_exhausted'` without altering the settled `InputFrontier`.
5. **Stability is never inferred from wall-clock elapsed time alone:** Passing time does not upgrade `'provisional'` to `'prefix'` without the corresponding `ClaimEvidence` (closed watermark in `'authored-crdt'`, quorum/sequencer statement + `protectCertifiedPrefix` in `'settled-sequence'`, or ownership certificate in `'causal-object'`).

---

## 2. The Three Explicit Frontiers (`CR-4`)

To eliminate ambiguity about what consensus signs, what reducers produce, and what light clients or peer logs verify, `@chronolog/kernel` separates every domain `d` into **three explicit, independently advancing frontiers**:

```mermaid
flowchart LR
    Facts["Signed Facts / Transitions"] --> IF["1. InputFrontier(d)<br/>Authenticated cut &amp; order<br/>(zero execution claim)"]
    IF -->|"DomainFoldEngine<br/>(pinned programs + authority@authorityHeight)"| EF["2. ExecutionFrontier(d)<br/>domainStateRoot(d) + Prolly DomainFoldHeads<br/>(deterministic fold output)"]
    IF -->|"Quorum cert / Notary stmt /<br/>Takeover-fenced chain (CR-7)"| CF["3. CertifiedFrontier(d)<br/>Portable cryptographic evidence"]
    EF -->|"Replay witness / Checkpoint v3 /<br/>Committee exec cert / ProofBackend (CR-8)"| CF
    CF --> CE["ClaimEvidence -&gt; AcceptancePolicy (CR-5)"]
```

### 2.1 `InputFrontier` — What Inputs Were Agreed Upon (Zero Execution Claim)

`InputFrontier` commits strictly to the authenticated input cut of domain `d` and its explicit read-only dependency cut (`CommittedDependencyLinks`), making **no assertion** about execution outcomes or resulting application state.

```ts
export interface InputFrontier {
  readonly logId: string                  // 64-hex genesis / branch root
  readonly domainId: string               // domain boundary within logId
  readonly orderingMode: DomainOrderingMode
  readonly epoch: number                  // settlement contract epoch (0 if unsettled)
  readonly height: number                 // monotonic settled height (-1 if provisional only)
  readonly statementHash: string | null   // hash of DomainSettlementStatement at height
  readonly predecessorHash: string | null // hash of statement at height - 1 (or anchor on takeover)
  /**
   * Exact authenticated input commitment:
   * - 'authored-crdt': canonical Merkle root of the admitted fact-id set + closed watermark `throughMs`
   * - 'settled-sequence': ordered batch commitment (hash-chain / Merkle list over exact `(height, batchIndex) -> factId`)
   * - 'causal-object': root of admitted causal transition DAG frontier (owned certs + shared-lane sequence root)
   */
  readonly inputCommitment: string
  /** Consensus/settlement-anchored timestamp of this height (monotonically non-decreasing across heights). */
  readonly statementTimeMs: number | null
  /** Authored-time horizon closed by this height (meaningful only in 'authored-crdt'; null otherwise). */
  readonly throughMs: number | null
  /** Explicit height-stratified dependency cut (authorityHeight + optional localViews/foreignImports). */
  readonly links: CommittedDependencyLinks
}
```

**Canonical identity:** `inputFrontierHash = SHA-256("chronolog/input-frontier/v1" || encodeKernelCbor(inputFrontier))`.

**Progress rule:** Advances when `DomainSettlementTracker.applyStatement()` accepts a statement (or, for provisional local views, when local unsubmitted/unsettled facts are appended to the provisional input queue).

### 2.2 `ExecutionFrontier` — Deterministic Fold Result Over an Exact `InputFrontier`

`ExecutionFrontier` commits to the deterministic output produced by `DomainFoldEngine` folding pinned programs over a specific `InputFrontier` at its pinned `links.authorityHeight`.

```ts
export interface ExecutionFrontier {
  readonly logId: string
  readonly domainId: string
  readonly inputFrontierHash: string      // exact InputFrontier this state was folded from
  readonly settledHeight: number          // matches InputFrontier.height (-1 if provisional overlay)
  readonly provisional: boolean           // true iff includes unsettled facts above settledHeight
  /**
   * Canonical commitment to domain `d` alone (CR-2, CR-3):
   * Commits:
   *   1. `topicsRoot`: @chronolog/prolly root over `topic -> (programHash, stateRoot)`
   *   2. `prefixBindingsRoot`: canonical root over dynamic topic prefix bindings
   *   3. `lastOpsRoot`: @chronolog/prolly root over `topic -> lastAcceptedFactId`
   *   4. `authorLastOpsRoot`: @chronolog/prolly root over `principalId (32 B) -> (factId, effectiveTimeMs)`
   *   5. `pathSealsRoot`: canonical root of active monotonic path seals in domain `d`
   */
  readonly domainStateRoot: string
  readonly topicsRoot: string
  readonly lastOpsRoot: string
  readonly authorLastOpsRoot: string      // keyed by 32-byte principalId per CR-3 (60x smaller than raw ML-DSA keys)
  /** Cumulative fuel accounted for the latest settled statement (exact under FoldInterruptedError resume). */
  readonly statementFuelUsed: number
  /** Optional local diagnostic root over CommandOutcomeRecord entries for this frontier (not required for continuation). */
  readonly outcomesRoot?: string
}
```

**Canonical identity:** `executionFrontierHash = SHA-256("chronolog/exec-frontier/v1" || encodeKernelCbor(executionFrontier))`.

**Determinism invariant:** Given identical `(InputFrontier, pinnedPrograms, authorityRegisters@links.authorityHeight, referencedCasNodes)`, every Tier-1 runtime (Node.js, browser, Cloudflare `workerd`) MUST compute the bit-identical `ExecutionFrontier` (or halt cleanly with `FoldInterruptedError` if a local resource or host service faults — §5.3).

### 2.3 `CertifiedFrontier` — Portable Evidence Attesting to Input and/or Execution

`CertifiedFrontier` packages verifiable cryptographic evidence about an `InputFrontier`, an `ExecutionFrontier`, or both. Separating input certification from execution certification resolves the `h - 1` vs. `h` state-root discrepancy cleanly:

```ts
export type InputCertification =
  | { readonly kind: 'none' }                                     // local/provisional only
  | { readonly kind: 'sequencer-statement'; readonly statementCbor: Uint8Array }
  | { readonly kind: 'committee-quorum'; readonly statementCbor: Uint8Array; readonly quorumCertCbor: Uint8Array } // binary CBOR ML-DSA-65 weighted QC (CR-7)
  | { readonly kind: 'ownership-cert'; readonly objectId: string; readonly version: number; readonly certCbor: Uint8Array } // causal-object fast path

export type ExecutionCertification =
  | { readonly kind: 'none' }                                     // input settled; execution not yet certified
  | { readonly kind: 'local-replay'; readonly verifiedAtMs: number }
  | { readonly kind: 'checkpoint-claim'; readonly checkpointFormat: 'chronolog-checkpoint/v3'; readonly claimCbor: Uint8Array }
  | { readonly kind: 'committee-state-cert'; readonly atInputHeight: number; readonly signedAtHeight: number; readonly quorumCertCbor: Uint8Array }
  | { readonly kind: 'derivation-challengeable'; readonly derivationHash: string; readonly challengeWindowClosedAtHeight?: number }
  | { readonly kind: 'validity-proof'; readonly backendId: string; readonly vkOrImageDigest: string; readonly receiptCbor: Uint8Array } // ProofBackend (CR-8)

export interface CertifiedFrontier {
  readonly inputFrontier: InputFrontier
  readonly inputCert: InputCertification
  readonly executionFrontier?: ExecutionFrontier                  // may lag behind inputFrontier!
  readonly executionCert: ExecutionCertification
}
```

### 2.4 Asynchronous Progression Rules

The three frontiers are explicitly permitted to advance at **different rates**:

1. **`InputFrontier` ahead of `ExecutionFrontier`:** A replica or light client can verify consensus statements up to height `h = 100` (advancing `InputFrontier` to `100`) while `DomainFoldEngine` is at `h = 98` waiting for a missing CAS content node (`FoldInterruptedError`, §5.3) or running asynchronously.
2. **Pipelined state commitments (`signedAtHeight = h`, `atInputHeight = h - 1`) without contradiction:** When a BFT committee executes height `h - 1` asynchronously and signs `ExecutionFrontier(h - 1)` inside height `h`'s statement metadata, `CertifiedFrontier` records `atInputHeight: h - 1, signedAtHeight: h` explicitly. There is zero ambiguity between `h - 1` (pipelined commit) and `h` (synchronous commit).
3. **Succinct proofs (`CR-8`) and checkpoints (`CR-3`) lag behind live folding:** A domain may fold every height locally (`ExecutionFrontier` at `h = 1024`), publish owner/committee `chronolog-checkpoint/v3` bundles every `N` heights (e.g., `N = 256`), and attach `ProofBackend` validity proofs every epoch (`h = 1000`). Each consumer evaluates the resulting `ClaimEvidence` against its own `AcceptancePolicy` (`CR-5`).

---

## 3. Three Explicit Per-Domain Ordering Modes (`DomainOrderingMode`)

Every domain `d` declares one immutable `DomainOrderingMode` in its genesis/domain contract (changing ordering mode requires an explicit governed epoch migration or fork):

```ts
export type DomainOrderingMode = 'authored-crdt' | 'settled-sequence' | 'causal-object'
```

### 3.1 `'authored-crdt'` — Authored Chronology with Deterministic Suffix Rewind

Designed for offline-first collaborative documents, notebooks, comments, and eventually consistent workspaces (replacing legacy `mode: 'order-key'` default and `DomainOrderMode = 'authored'`).

* **Canonical sort key:** Lexicographic tuple over:
  ```text
  orderKey(fact) = (authorTimestampMs ?? statementTimeMs, principalId, factId)
  ```
  where `principalId = SHA-256("chronolog/principal/v1" || fact.author)` (32 bytes, `CR-3`) and `factId` is the 32-byte canonical fact digest.
* **Effective application time:** `effectiveTimeMs = fact.authorTime ?? statement.time`.
* **Late-arriving offline edits:** When a fact arrives whose `orderKey` sorts earlier than already-folded provisional (or open-horizon) facts, `DomainFoldEngine` rewinds only the suffix strictly after `orderKey(fact)` and replays that suffix deterministically.
* **Closed watermark (`throughMs`):** If the domain has a settlement contract with `throughMs`, a fact with `authorTimestampMs <= tip.throughMs` that arrives in a *later* statement cannot retroactively rewind past the closed prefix: the domain policy either rejects it deterministically (`AUTHORED_HORIZON_CLOSED`) or folds it only if `throughMs` was not yet closed over its `authorTimestampMs`.
* **Stability ceiling:**
  * `'provisional'` if unsettled or `authorTimestampMs > tip.throughMs`.
  * `'membership'` if settled and `authorTimestampMs <= tip.throughMs`, but fold not yet verified or `closedEnvironment` imports unsettled.
  * `'prefix'` once settled, `authorTimestampMs <= tip.throughMs`, computation verified, and all required dependencies settled & verified (`consensus-state.ts:318-334`).

### 3.2 `'settled-sequence'` — Exact Sequencer / Committee Batch Order (Zero Re-Sort)

Designed for ordered ledgers, contested shared objects, auctions, order books, and irreversible effect release (mapping cleanly onto `DomainOrderMode = 'arrival'`).

* **Canonical execution order:** Strictly `(height, batchIndex)` — the exact ordered list of `factId`s committed by the domain's sequencer or BFT/Raft committee at height `h`.
  * **Upstream fix #1 (`settlementOrder` mismatch):** `DomainFoldEngine` folds `params.facts` in exact committed batch sequence `0 .. k-1`. It NEVER re-sorts settled batches by `authorTimestampMs` or `factId`. The statement's `inputCommitment` commits to the ordered sequence (not an unordered sorted set).
  * **Upstream fix #2 (silent authored-time exclusion):** A fact authored offline at `authorTimestampMs = T_old` and admitted into batch `h` is **always** executed at `(h, batchIndex)` regardless of any prior `throughMs` or `statement.time`. In `'settled-sequence'`, `statement.throughMs` MUST be `null` (authored-time horizon closing is not used).
* **Effective application time:** Strictly `effectiveTimeMs = statement.time` (the consensus/sequencer-anchored timestamp of height `h`), enforcing monotonic non-decreasing progression: `statement[h].time >= statement[h - 1].time`.
  * Programs checking expiries, vesting, or auction deadlines compare against `ctx.effectiveTimeMs` (`statement.time`), never `fact.authorTime`.
  * `fact.authorTime` remains available solely as non-authoritative metadata if a program inspects it explicitly, and is never trusted for security-critical timing.
* **Rewinds:** **Zero rewinds** of settled heights during normal operation. Only a valid pre-prefix takeover (§5.1) may replace uncertified heights; once `protectCertifiedPrefix: true` and an irreversible effect is released at height `h`, no takeover may anchor below `h`.
* **Stability ceiling:** Reaches `'prefix'` immediately at height `h` once the `InputFrontier(h)` is accepted, `ExecutionFrontier(h)` is computed/verified, and `closedEnvironment` dependencies are satisfied — with zero `watermarkLagMs` delay.

### 3.3 `'causal-object'` — Partial-Order Dependency Graph Over Versioned Objects

Designed for Path B selective coordination (`03-RESOURCES-AND-AUTHORITY.md`): independent owned-object transfers commute without global sequencing, while contested shared objects serialize.

* **Object ownership classes (from `03-RESOURCES-AND-AUTHORITY.md`):**
  * **`immutable`**: read-only once created; never creates write conflicts.
  * **`owned`**: exclusively controlled by one `principalId` (or linear capability); transitions specify exact input `(objectId, expectedVersion)` pairs and produce successor versions `(objectId', version + 1)`.
  * **`shared`**: multi-writer mutable resource (e.g., liquidity pool, shared escrow registry, auction book).
* **Two-lane execution contract:**
  1. **Owned-object fast path (causal partial order):** A transition touching *only* `owned` and `immutable` objects declares its exact input object versions `inputs(T)`. It is eligible to execute as soon as all `inputs(T)` are present in the live object set (dependency closure satisfied) and conflict-free consumption of each `(objectId, expectedVersion)` is certified (by the object's ownership certifier / quorum). Any two transitions `T1`, `T2` with disjoint consumed inputs commute:
     ```text
     inputs(T1) ∩ inputs(T2) = ∅  ⟹  apply(apply(S, T1), T2) == apply(apply(S, T2), T1)
     ```
  2. **Shared-object ordered lane:** Any transition touching one or more `shared` objects (or resolving contested consumption) MUST enter the domain's `'settled-sequence'` lane, receiving a total order `(height, batchIndex)` over its shared-object dependencies.
* **History-independent `domainStateRoot(d)`:** Because domain state tables (`liveObjects`, `consumedVersions`, `authorLastOps`, `lastOps`) are stored in **`@chronolog/prolly`** (`CR-3`), whose Merkle tree structure is a pure function of the sorted key-value map (completely independent of insertion order), **every valid topological linearization of commuting owned-object transitions produces the bit-identical `domainStateRoot(d)`**.
  * *Per-author head discipline:* In `'causal-object'` mode, `authorLastOps` tracks per-object version chains rather than a single global last-op register for concurrent independent objects (or transitions from the same `principalId` carry explicit causal parent edges if serialized by wallet sequence), preserving strict commutativity across independent authors and independent owned objects.
* **Effective application time:**
  * For transitions in the shared-object `'settled-sequence'` lane: `effectiveTimeMs = statement.time` (monotonic per height).
  * For transitions on the owned-object fast path: `effectiveTimeMs = ownershipCert.certifiedTimeMs` (the certifier/quorum-anchored median or bounded timestamp at certification), NEVER raw untrusted client `authorTimestampMs`. Transitions that do not read time (pure conservation/ownership transfers) declare `timeIndependent: true` so they remain valid under any anchor time.
* **Stability ceiling:** An owned-object transition reaches `'prefix'` for its consumed/produced object versions as soon as its ownership certificate (preventing double-spend of `(objectId, expectedVersion)`) is verified and its causal ancestors are folded. A shared-object transition follows `'settled-sequence'` prefix stability.

### 3.4 Mode Comparison Matrix

| Property | `'authored-crdt'` | `'settled-sequence'` | `'causal-object'` |
|---|---|---|---|
| **Canonical Order** | `(authorTime ?? stmtTime, principalId, factId)` | Exact `(height, batchIndex)` | Causal DAG for `owned`; `(height, batchIndex)` for `shared` |
| **Uses `throughMs` watermark?** | Yes (closes authored-time prefix) | No (`throughMs === null`) | Shared lane: No; Owned lane: N/A |
| **Late-authored offline fact** | Suffix rewind (or rejected if behind closed `throughMs`) | **Executed in full** at arrival `(h, idx)` | **Executed in full** if input object versions still live |
| **`effectiveTimeMs`** | `fact.authorTime ?? statement.time` | `statement.time` (monotonic) | `statement.time` (shared) / `cert.certifiedTimeMs` (owned) |
| **Rewinds settled facts?** | Provisional / open-horizon suffix only | Never (except non-protected takeover) | Never for certified object versions |
| **Prefix stability latency** | Requires `throughMs >= authorTime` (`watermarkLagMs`) | Immediate upon settlement + fold | Immediate per certified object version / shared height |
| **Primary workloads** | Collaborative docs, notes, chat, drafts | Ledgers, auctions, shared state, effect release | Owned payments, bilateral escrows, capability transfers |

---

## 4. Domain Isolation & Height-Stratified Authority Linking (`CR-2`)

### 4.1 Domain as the Strict Execution & Commitment Boundary

Under `CR-2`, Chronolog retires the legacy flat `'public'` storage partition where all public topics shared one `partitionRoot('public')`. Instead:

1. **Disjoint state commitments:** Every domain `d` (`authority`, `collab`, `resources`, or an encrypted key-group domain) owns an isolated `DomainFoldEngine`, isolated `DomainSettlementTracker`, and independent `domainStateRoot(d)`.
2. **Single-domain atomic write enforcement:** A `SignedFact` whose command/upgrade parts touch topics belonging to more than one domain is deterministically rejected with `CROSS_DOMAIN_WRITE` ([`domain-fold.ts:689-698`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L689-L698)).
3. **Strict read isolation:** A non-default domain `d` can read ONLY its own topics (`FlowRuleViolationError` on any ambient read of another domain, [`domain-fold.ts:889-900`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L889-L900)). Cross-domain reliance MUST be explicit, immutable, and pinned in the statement's `CommittedDependencyLinks` or embedded by cryptographic content digest inside the fact payload.

### 4.2 Height-Stratified Authority Linking

Authority and control (`grants`, `bindings`, `seals`, `withdraw`, `fuelBudget`, `principalId -> ML-DSA-65 pubkey` directory) reside exclusively in the dedicated **`authority`** domain (evaluated via `@chronolog/datalog` / `authority-jet.wasm`).

Every settlement statement at height `h` in any application or resource domain `d` commits an explicit `CommittedDependencyLinks` record ([`codec.ts:152-157`](file:///home/werg/chronolog/packages/kernel/src/codec.ts#L152-L157)):

```ts
export interface CommittedDependencyLinks {
  readonly authorityHeight: number
  readonly authorityStatementHash: string
  readonly localViews?: Readonly<Record<string, { readonly height: number; readonly viewRoot: string }>>
  readonly foreignImports?: Readonly<Record<string, { readonly height: number; readonly statementHash: string; readonly root: string }>>
}
```

**Normative verification & execution rules:**

1. **Monotonicity:** Across consecutive heights of domain `d`, `links.authorityHeight` MUST be monotonically non-decreasing: `stmt[h].links.authorityHeight >= stmt[h - 1].links.authorityHeight`.
2. **Hash binding:** `links.authorityStatementHash` MUST match the verified `authority` domain statement at `links.authorityHeight`.
3. **Staleness bound (`maxLinkLagMs`):** `DomainSettlementTracker` rejects any normal statement where `stmt.time - linkedAuthorityTimeMs > contract.maxLinkLagMs` with `STATEMENT_LINK_STALE` ([`consensus-state.ts:617-622`](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts#L617-L622)).
4. **Stratified fold evaluation:** When folding batch `h`, `DomainFoldEngine` queries `params.authority` strictly at `position = links.authorityHeight` ([`domain-fold.ts:711, 771, 805-823, 886`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L711-L823)). A later authority revocation at `authorityHeight' > links.authorityHeight` NEVER retroactively invalidates already-settled heights that linked `links.authorityHeight`.
5. **Authority link modes (`AuthorityLinkMode`):**
   * `'linked'`: Domain `d` links an independently settled `authority` height within `maxLinkLagMs` (standard for collaborative domains and low-contention resource domains).
   * `'co-settled'`: Domain `d` and `authority` advance under the same settlement committee, guaranteeing zero link lag (`maxLinkLagMs = 0`) for high-stakes governance/resource synchronization.
   * `'co-settled-censorship-resistant'`: Co-settled under a Byzantine committee where authority updates cannot be censored by a single sequencer.

### 4.3 Coexistence of Collaborative and Settled Domains (The Document-Digest Invariance Rule)

Consider the defining demonstration from the architectural review: Alice and Bob collaboratively draft a purchase agreement offline, commit to an agreed version, fund an escrow bound to that version, and later continue editing the draft.

This works identically whether `collab` (`'authored-crdt'`) and `resources` (`'settled-sequence'` or `'causal-object'`) live inside **one log** (sharing one `authority` domain) or across **two sovereign logs** (connected via `foreignImports` / certified exports):

```text
Log L (Single Log Topology)
 ├── domain: "authority"  ('settled-sequence', BFT / governed)
 │     └── heights a_0, a_1, a_2 ...  (principal directory, grants, seals, bindings)
 │
 ├── domain: "collab"     ('authored-crdt', open/notary, suffix-rewindable)
 │     └── doc_v1 (digest D1) ──[later offline edit]──► doc_v2 (digest D2)
 │         domainStateRoot('collab') CHANGES on rewind
 │
 └── domain: "resources"  ('settled-sequence' or 'causal-object', BFT committee)
       └── height h=5 links authorityHeight=a_2
           Escrow E funded with immutable `agreementDigest = D1`
           domainStateRoot('resources') IS BIT-FOR-BIT INVARIANT to collab edits!
```

**Exact Invariance Rule (No Retroactive Contamination):**
1. A settled transition in `resources` MUST NEVER take a live/mutable read dependency on a topic inside an `'authored-crdt'` domain.
2. To bind an economic transition to collaborative content, the funding fact in `resources` embeds either:
   * the **immutable content digest** `agreementDigest = casHash(doc_v1)` (and optionally pins `doc_v1`'s CAS node in `fact.content`), OR
   * an explicit **`localViews` / `foreignImports` cut reference** `{ height, statementHash, root }` referencing a prefix-stable cut of the source domain.
3. Because `domainStateRoot('resources')` commits strictly to `resources`'s own topics, bindings, and `@chronolog/prolly` `DomainFoldHeads`, any subsequent or late-arriving offline edit in `collab` (even one backdated before `h = 5` that rewinds `collab` to before `doc_v1`) modifies ONLY `domainStateRoot('collab')`.
4. `InputFrontier('resources', 5)`, `ExecutionFrontier('resources', 5)`, `CertifiedFrontier('resources', 5)`, and the escrow's verification predicate against `agreementDigest = D1` remain **100% unchanged**.

---

## 5. Recovery Fences, Takeovers, Equivocation & Checkpoint Continuation

### 5.1 Takeovers, Verifier Clocks, Recovery Fences & Certified Prefix Protection

Building directly on [`DomainSettlementTracker`](file:///home/werg/chronolog/packages/kernel/src/consensus-state.ts#L182-L647), a domain's `SettlementContract` may declare a `takeoverClause`:

```ts
export interface TakeoverClause {
  readonly governedSigners: ReadonlyMap<string, bigint>   // principalId -> u64 weight (CR-3, CR-7)
  readonly governedThreshold: bigint                      // > 0, <= sum(governedSigners)
  readonly timedStandbys?: ReadonlySet<string>            // principalIds eligible after silence
  readonly timedDelayMs?: number                          // positive integer ms
  readonly protectCertifiedPrefix: boolean                // blocks weaker takeover past released effects
}
```

*(Note: under `CR-7`, committee signers and thresholds generalize from unweighted sets to positive integer `u64` weights with strict quorum intersection: `2 * quorumWeight > totalWeight` for `raft-cft` and `3 * quorumWeight > 2 * totalWeight` for `tendermint-bft`. Default weight is `1n`.)*

Every takeover statement (`stmt.takeover = { kind: 'governed' | 'timed', anchorHeight, preTakeoverEpoch }`) MUST satisfy all of the following rules in order:

1. **Exact anchor & epoch continuity:**
   * `stmt.epoch === preTakeoverEpoch + 1` (`TAKEOVER_INVALID_EPOCH_BUMP`), and `preTakeoverEpoch === contract.epoch` (`TAKEOVER_EPOCH_MISMATCH`).
   * `stmt.height === anchorHeight + 1` (`TAKEOVER_INVALID_HEIGHT`), `anchorHeight <= tipHeight` (`TAKEOVER_ANCHOR_BEYOND_TIP`).
   * The tracker holds `anchorRec = history.get(anchorHeight)` (`TAKEOVER_ANCHOR_UNKNOWN` — fail closed if pruned), with `anchorRec.epoch === preTakeoverEpoch` (`TAKEOVER_ANCHOR_EPOCH_MISMATCH`) and `stmt.predecessor === anchorRec.statementHash` (`TAKEOVER_PREDECESSOR_MISMATCH`).
2. **Verifier-clock enforcement (timed takeovers & skew defense):**
   * Timed takeovers MUST anchor strictly at `tipHeight` (`TAKEOVER_TIMED_ANCHOR_NOT_TIP`): any settled statement past `anchorHeight` proves the outgoing authority was not silent.
   * The verifier MUST supply its own clock `nowMs` (`TAKEOVER_TIMED_NEEDS_VERIFIER_CLOCK` if absent).
   * Future-dating check: `stmt.time <= nowMs + maxFutureSkewMs` (default `60_000` ms) is enforced on **both** timed takeovers (`TAKEOVER_TIMED_FUTURE_DATED`) and ordinary statements (`STATEMENT_FUTURE_DATED`), preventing a malicious sequencer from dating its final statement into the future to delay standby takeover.
   * Silence check: BOTH `nowMs - anchorRec.time >= timedDelayMs` AND `stmt.time - anchorRec.time >= timedDelayMs` MUST hold (`TAKEOVER_TIMED_DELAY_NOT_MET`).
3. **Certified prefix protection (`protectCertifiedPrefix`):**
   * When `clause.protectCertifiedPrefix === true` (mandatory for committee-settled domains releasing irreversible external effects or economic value):
     * Timed takeovers are unconditionally forbidden (`COMMITTEE_TIMED_TAKEOVER_FORBIDDEN`).
     * Any governed takeover with `anchorHeight < maxIrreversibleEffectHeight` (or superseding any height `h > anchorHeight` marked `irreversibleEffectReleased`) is rejected (`COMMITTEE_CERTIFIED_PREFIX_PROTECTED`).
4. **Monotonic `recoveryFence`:**
   * When a recovery principal is revoked (`revokeRecoveryPrincipal(principalId, atHeight)`), `revokedRecoverySigners` adds that principal and `recoveryFence = max(recoveryFence, atHeight)`.
   * Timed takeovers with `anchorHeight < recoveryFence` are unconditionally rejected (`TAKEOVER_BELOW_RECOVERY_FENCE`), preventing a revoked standby from resurrecting itself by anchoring before its revocation height.
   * **Anti-griefing invariant:** Ordinary statements NEVER advance `recoveryFence` (an outgoing sequencer cannot set `recoveryFence = MAX_SAFE_INTEGER` to block future recovery). Only `revokeRecoveryPrincipal` or a `governed` takeover (clamped to `min(stmt.height, stmt.recoveryFence)`) may advance it.
   * Governed takeovers are never blocked by `recoveryFence` (governance always retains recovery authority unless blocked by `protectCertifiedPrefix`).
5. **Voiding deposed statements:** Upon accepting a takeover at `stmt.height = anchorHeight + 1`, all held statements at heights `h >= stmt.height` from `preTakeoverEpoch` are dropped from `history`, `contract` updates to `successorContract` (or bumped `epoch`), and `ExecutionFrontier` rewinds to `anchorHeight` before folding `stmt.height`.

### 5.2 Equivocation, Takeover Conflicts & Deposed-Epoch Isolation

`DomainSettlementTracker` enforces a strict distinction between **active-epoch faults (which halt)** and **deposed-epoch faults (which emit slashing evidence without halting)**:

| Condition | Tracker Result | Halts Active Domain? | Evidence Emitted | How Resolved |
|---|---|---|---|---|
| **Same-epoch equivocation in active epoch:** Two distinct valid quorum statements at `(activeEpoch, h)` sharing `>= 1` committee signer | `status: 'equivocation'` | **Yes** (`haltedEquivocation`) | `EquivocationEvidence` naming exact `offendingSigners` (guaranteed non-empty by quorum intersection) | Valid `governed` takeover bumps epoch, archives evidence into `deposedEquivocations`, lifts halt |
| **Competing valid takeovers:** Two distinct *authorized and clock-valid* takeovers at the same `(preTakeoverEpoch, anchorHeight)` | `status: 'takeover-conflict'` | **Yes** (`haltedTakeoverConflict`) | `TakeoverConflictEvidence` (`statementHashA`, `statementHashB`) | Valid `governed` takeover moves past conflict, archives into `resolvedTakeoverConflicts`, lifts halt |
| **Invalid / early / unauthenticated competing takeover** | `status: 'rejected'` | **No** (anti-DoS: unauthenticated peers can never halt a domain) | None | Ignored |
| **Old-epoch statement after takeover (`stmt.epoch < activeEpoch`), non-conflicting** | `status: 'superseded'` | **No** (does not falsely slash an honest partitioned primary) | None | Ignored |
| **Old-epoch equivocation (`stmt.epoch < activeEpoch`):** Conflicts with previously seen `(oldEpoch, h)` by overlapping signers | `status: 'superseded'` with `equivocation` | **No** (deposed epoch no longer settles anything) | Appended to `deposedEquivocations` for slashing / audit | Active epoch continues uninterrupted |

### 5.3 Checkpoint Continuation (`chronolog-checkpoint/v3`, `CR-3`) & Fault Isolation

#### Preserving the Checkpoint-First Cold-Read Invariant

Chronolog's firm invariant remains unchanged: **readers of page logs start from verified checkpoints (`installCheckpoints`) and fold only the tail (`O(facts after checkpoint)` signature verifications and reducer calls); full replay from genesis is strictly opt-in (`checkpoints.trust = 'none'`, Paranoid logs) or fallback when no acceptable checkpoint exists.**

Under `CR-3`, the checkpoint format upgrades from `chronolog-notary-checkpoint/v1` / `chronolog-checkpoint/v2` to **`chronolog-checkpoint/v3`**:

```ts
export interface CheckpointHeaderV3 {
  readonly format: 'chronolog-checkpoint/v3'
  readonly logId: string
  readonly domainId: string
  readonly orderingMode: DomainOrderingMode
  /** Exact InputFrontier at the checkpoint cut (carries height, epoch, statementHash, throughMs, links). */
  readonly inputFrontier: InputFrontier
  /** Exact ExecutionFrontier at the checkpoint cut (carries domainStateRoot + Prolly roots). */
  readonly executionFrontier: ExecutionFrontier
  /** Number of facts folded up to this checkpoint. */
  readonly entryCount: number
  /** Required in 'authored-crdt' mode when entryCount > 0; absent in 'settled-sequence' / 'causal-object'. */
  readonly lastAuthorKey?: {
    readonly authorTime: number
    readonly principalId: string          // 64-hex (CR-3)
    readonly factId: string
  }
  /** Monotonic withdrawn-fact commitment at `inputFrontier.links.authorityHeight`. */
  readonly withdrawnCount: number
  readonly withdrawnRoot: string
  /** Bounded DomainSettlementTracker state (tip + fence + revocations + halts, never full history). */
  readonly trackerSnapshot: SettlementTrackerSnapshot
  /** Serialized Prolly root pointers & topic metadata needed to hydrate DomainFoldEngine lazily. */
  readonly foldStateRef: {
    readonly topicsRoot: string
    readonly prefixBindingsRoot: string
    readonly lastOpsRoot: string
    readonly authorLastOpsRoot: string    // keyed by 32-byte principalId
    readonly pathSealsRoot: string
  }
  /** Content hashes included inline in the bundle's `nodes` array (plus externalPublicRoots outside payload budget). */
  readonly nodes: readonly string[]
}
```

#### Verification & Acceptance Gate (`installCheckpoints`)

Before installing a `chronolog-checkpoint/v3` candidate on an empty (or explicitly `rebase`-marked `prunedBehind`) domain, a reader MUST verify:
1. `header.format === 'chronolog-checkpoint/v3'`, `header.logId === session.logId`, and `header.domainId` exists with matching `orderingMode`.
2. `header.inputFrontier.statementHash` is in the verified settlement chain (or notary cursor), and `header.inputFrontier.links.authorityHeight` does not exceed the reader's verified `authority` frontier (`CHECKPOINT_AUTHORITY_AHEAD`).
3. The checkpoint's `ExecutionCertification` satisfies the reader's `AcceptancePolicy` (`CR-5`):
   * Default page-log policy: ML-DSA-65 claim signed by an `owner` or `admin` in `authority` registers at `links.authorityHeight` (refused if `approvalScope === 'every'`, `CHECKPOINT_PARANOID_LOG`).
   * High-assurance / ledger policy: committee quorum execution cert (`CR-7`) or `ProofBackend` validity proof (`CR-8`), or `checkpoints.trust = 'none'` (full genesis replay).
4. Bundle integrity: `header` canonical hash matches the claimed `stateRoot`, and every hash in `header.nodes` is present and verified via `cas.putManyVerified`.
5. **Mode-specific continuation preconditions (Checkpoint Equivalence Condition):**
   * **`'authored-crdt'`:** `header.withdrawnCount >= latestAuthority.withdrawn.size` (`CHECKPOINT_WITHDRAWN`) AND every tail fact after the checkpoint satisfies `orderKey(fact) > header.lastAuthorKey` (otherwise the tail would rewind *before* the checkpoint, so the checkpoint is refused/invalidated and the reader replays from an earlier base or genesis).
   * **`'settled-sequence'`:** Tail heights start strictly at `header.inputFrontier.height + 1` chained to `header.inputFrontier.statementHash` AND `header.withdrawnCount` matches (for settled resource domains, retroactive `withdraw` of settled facts is forbidden by authority policy).
   * **`'causal-object'`:** Every tail transition's consumed `(objectId, expectedVersion)` is either live in `foldStateRef.topicsRoot` or produced by a causally preceding tail transition, and does not collide with the checkpoint's consumed-version set.
6. **Safe upgrade from legacy `v1`/`v2`:** Devices holding stored pre-`v3` bases automatically drop those bases on reopen and fold once from genesis or a fresh verified `v3` checkpoint.

#### Device Fault Isolation (`FoldInterruptedError` & `HostFaultError`)

A device fault MUST NEVER become a committed application rejection, or replicas with different local cache/network states would diverge on `ExecutionFrontier`:

* **Deterministic outcomes (COMMITTED):** `ProgramRejectedError`, `SovereignFuelExhaustedError`, `FlowRuleViolationError`, `CROSS_DOMAIN_WRITE`, `ASSUMPTION_FAILED`, `PATH_SEAL_*`, `UNAUTHORIZED_*`, `STATEMENT_GAS_LIMIT_EXCEEDED`. Every replica folding the same input cut commits the identical `CommandOutcomeRecord` and advances.
* **Device faults (HALT & RETRY, ZERO COMMIT):** Missing CAS node (`MISSING_DEPENDENCY` / `CAS_MISSING_NODE` → `reason: 'missing-content'`, `missing: [hash]`), missing bound program on this host, sandbox crash, or unexpected host error (`reason: 'host-fault'` / `HostFaultError`) MUST raise `FoldInterruptedError` ([`domain-fold.ts:270-330, 1030-1033`](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L270-L330)).
* **Exact resumability invariant:** When `applyBatch` throws `FoldInterruptedError` at `factIndex = i`:
  1. Facts `0 .. i - 1` have already committed atomically (state, bindings, `lastOps`, `authorLastOps`, `outcomes`).
  2. Fact `i` and facts `i + 1 .. k - 1` commit **zero** mutations (all parts of fact `i` were staged in `stagedState`/`stagedBindings`/`stagedOutcomes` and discarded).
  3. `settledHeight` does **not** advance.
  4. `err.folded` carries `{ facts: i, outcomes: outcomes[0..i-1], statementFuelUsed: fuelBefore }`.
  5. Once the missing content is fetched (or host fault clears), retrying `applyBatch` with `facts: batch.slice(i)` and `statementFuelUsed: err.folded.statementFuelUsed` produces the **bit-identical** `ExecutionFrontier`, `CommandOutcomeRecord[]`, and `perStatementMaxFuel` enforcement as an uninterrupted fold.

---

## 6. Formal Properties & Verification Obligations

Every property below is a concrete gate for Phase 0–2 qualification (executable reference semantics + Lean 4 proofs + TLA+ model checking + conformance tests).

### 6.1 Lean 4 Formal Theorems

Formalized over the executable transition semantics in `chronolog-ledger`'s Lean 4 kernel model:

1. **`settled_sequence_prefix_stability`**
   ```lean
   theorem settled_sequence_prefix_stability
     (d : Domain) (hMode : d.mode = .settledSequence)
     (S₁ S₂ : InputPrefix) (hPrefix : S₁ ⊑ S₂)
     (hClosed : closedEnvironment d) (hValid : validChain S₂) :
     ∀ i < S₁.length,
       outcomeAt (fold d S₂) i = outcomeAt (fold d S₁) i ∧
       stateAt   (fold d S₂) i = stateAt   (fold d S₁) i
   ```
   *Appending any valid settled batch to a `'settled-sequence'` domain never alters any prior height's outcomes or intermediate state roots.*

2. **`causal_object_confluence`**
   ```lean
   theorem causal_object_confluence
     (d : Domain) (hMode : d.mode = .causalObject)
     (G : CausalDag) (L₁ L₂ : List Transition)
     (hLin₁ : isTopologicalLinearization G L₁)
     (hLin₂ : isTopologicalLinearization G L₂)
     (hNoConflict : conflictFree G) :
     prollyRoot (foldCausal d L₁) = prollyRoot (foldCausal d L₂)
   ```
   *Because `@chronolog/prolly` is history-independent and disjoint owned-object transitions commute, every valid topological linearization of a conflict-free causal DAG produces the exact same `domainStateRoot(d)`.*

3. **`domain_isolation_noninterference`**
   ```lean
   theorem domain_isolation_noninterference
     (L : MultiDomainLog) (collab resources : DomainId) (hNe : collab ≠ resources)
     (e : Fact) (hTarget : targetDomain e = collab) :
     executionFrontier (applyFact L e) resources = executionFrontier L resources
   ```
   *Any write, suffix rewind, or late offline edit in `collab` leaves `ExecutionFrontier(resources)` and any settled escrow's `agreementDigest` binding bit-for-bit unchanged.*

4. **`checkpoint_continuation_equivalence`**
   ```lean
   theorem checkpoint_continuation_equivalence
     (d : Domain) (P₁ P₂ : InputBatch)
     (hPre : checkpointContinuationPrecondition d P₁ P₂) :
     let ef₁ := fold d (genesis d) P₁
     let cp  := exportCheckpointV3 d ef₁
     fold d (restoreCheckpointV3 cp) P₂ = fold d (genesis d) (P₁ ++ P₂)
   ```
   *Restoring a verified `chronolog-checkpoint/v3` and folding the tail produces the exact same `ExecutionFrontier` as replaying from genesis.*

5. **`fold_interruption_resume_equivalence`**
   ```lean
   theorem fold_interruption_resume_equivalence
     (d : Domain) (s₀ : FoldState) (B : Batch) (i : Nat) (hLt : i < B.length) :
     let (sMid, fuelMid) := foldPrefix s₀ (B.take i) 0
     foldPrefix sMid (B.drop i) fuelMid = foldPrefix s₀ B 0
   ```
   *Interrupting a batch fold at any fact `i` via `FoldInterruptedError` and resuming with `B.drop i` and `statementFuelUsed = fuelMid` yields bit-identical state, outcomes, and statement-level fuel accounting.*

6. **`recovery_fence_and_certified_prefix_safety`**
   ```lean
   theorem recovery_fence_monotonic (t : TrackerState) (e : TrackerEvent) :
     (stepTracker t e).recoveryFence ≥ t.recoveryFence

   theorem certified_prefix_immutable_under_takeover
     (t : TrackerState) (stmt : Statement)
     (hProt : t.contract.takeoverClause.protectCertifiedPrefix = true)
     (hRel  : h ≤ t.maxIrreversibleEffectHeight) :
     (stepTracker t (.apply stmt)).history h = t.history h
   ```
   *`recoveryFence` never decreases, ordinary statements never advance it, and once an irreversible effect is released under `protectCertifiedPrefix = true`, no accepted takeover (timed or governed) can alter any statement at or below `maxIrreversibleEffectHeight`.*

### 6.2 TLA+ Model-Checking Obligations

Three focused TLC models (small bounded domains, exhaustive state-space exploration) MUST pass with zero invariant violations:

1. **`ThreeFrontierProgression.tla`**
   * **State:** `inputTip`, `execTip`, `certInputTip`, `certExecTip`, `missingCasNodes`, `checkpointBase`.
   * **Actions:** `SettleInput`, `FoldNext` (or `InterruptOnMissingCas`), `FetchCasNode`, `EmitInputCert`, `EmitAsyncExecCert`, `InstallCheckpointV3`, `ColdBootReplica`.
   * **Invariants:**
     * `ExecNeverExceedsInput`: `execTip <= inputTip`
     * `CertifiedExecMatchesFold`: `certExecRoot[h] = CanonicalFold(inputHistory[1..h])`
     * `FaultNeverCommitsOutcome`: a node with `missingCasNodes ≠ {}` never records `rejected` for the blocked fact
     * `ColdBootEquivalence`: a checkpoint-booted replica reaches the exact same `ExecutionFrontier` as a genesis-replayed replica
2. **`TakeoverAndRecoveryFence.tla`**
   * **State:** `epoch`, `tipHeight`, `history`, `recoveryFence`, `revokedStandbys`, `maxIrrevHeight`, `halted`, `deposedEquivocations`, `verifierClock`.
   * **Actions:** `AcceptNormalStatement`, `RevokeStandby`, `MarkIrreversibleEffect`, `TimedTakeover`, `GovernedTakeover`, `DeliverOldEpochStatement`, `DeliverConflictingSameEpoch`, `AdvanceClock` (with bounded skew).
   * **Invariants:**
     * `NoRevokedStandbyResurrection`: no standby revoked at `r` ever succeeds with `anchorHeight < r`
     * `NoFutureDatedDelayBypass`: an ordinary statement cannot push `anchor.time` past `verifierClock + skew`
     * `ProtectedPrefixNeverRewritten`: `protectCertifiedPrefix ⇒ ∀ h ≤ maxIrrevHeight: history'[h] = history[h]`
     * `DeposedEquivocationNeverHalts`: `stmt.epoch < epoch ⇒ halted' = halted`
     * `GovernedLiveness`: from any halted state, a valid governed takeover restores progress (provided `anchorHeight >= maxIrrevHeight` if protected)
3. **`MixedDomainIsolation.tla`**
   * **State:** `authorityHeight`, `collabFacts` (`'authored-crdt'`), `resourcesBatches` (`'settled-sequence'` / `'causal-object'`), `escrowDigestBinding`.
   * **Actions:** `AdvanceAuthority`, `AuthorOfflineCollabEdit`, `RewindCollabOnLateEdit`, `SettleResourceEscrow(docDigest)`, `ReleaseEscrow`.
   * **Invariants:**
     * `CollabRewindZeroImpactOnResources`: any `RewindCollabOnLateEdit` step leaves `domainStateRoot(resources)` and `escrowDigestBinding` unchanged
     * `HeightStratifiedAuthoritySafety`: revoking Alice at `authorityHeight = k + 1` never changes outcomes of resource batch settled with `links.authorityHeight = k`

### 6.3 Concrete Acceptance Tests (Phase 0–2 Gate)

Every item below MUST be covered by automated tests (in upstream `@chronolog/kernel` / `@chronolog/peer-session` and downstream `chronolog-ledger` conformance suites):

| ID | Test Scenario | Required Assertion |
|---|---|---|
| **TS-01** | **Late-authored fact in `'settled-sequence'`** | Author fact `F` with `authorTime = 100`. Settle height `h = 1` at `statement.time = 200`. Deliver & settle `F` at `h = 2` (`statement.time = 300`). Assert `F` is **NOT** dropped, folds at `(h = 2, idx = 0)`, and observes `ctx.effectiveTimeMs === 300`. |
| **TS-02** | **Batch permutation preserved (zero chronological re-sort)** | Settle height `h = 1` with batch `[F_later (authorTime=500), F_earlier (authorTime=100)]` in `'settled-sequence'` mode. Assert `F_later` folds strictly before `F_earlier` and `inputCommitment` rejects any reordered permutation. |
| **TS-03** | **Client clock manipulation blocked on economic expiry** | Escrow expires at `t = 1000`. Author submits release fact with `authorTime = 900` settled at `statement.time = 1050` in `'settled-sequence'`. Assert deterministic rejection (`ESCROW_EXPIRED`) based on `effectiveTimeMs = 1050`. |
| **TS-04** | **`'causal-object'` commutativity & root invariance** | Fold 100 disjoint owned-object transitions in 5 random topological linearizations. Assert all 5 produce the **bit-identical** `@chronolog/prolly` `domainStateRoot(d)`. |
| **TS-05** | **Mixed-domain coexistence & document-digest invariance** | In one log (`authority`, `collab` `'authored-crdt'`, `resources` `'settled-sequence'`), settle escrow bound to `casHash(doc_v1)`. Inject backdated offline edit into `collab` triggering suffix rewind. Assert `domainStateRoot('collab')` changes while `domainStateRoot('resources')` and escrow verification are bit-for-bit identical. |
| **TS-06** | **Height-stratified authority stability** | Settle resource height `h = 1` linking `authorityHeight = 1` (Alice has `write`). Revoke Alice at `authorityHeight = 2`. Replay from genesis and from checkpoint. Assert height `h = 1` remains accepted (`authority@1`) while height `h = 2` (`authority@2`) rejects Alice. |
| **TS-07** | **Timed takeover clock skew & `recoveryFence` enforcement** | Verify: (a) future-dated ordinary statement rejected (`STATEMENT_FUTURE_DATED`), (b) timed takeover without `nowMs` rejected (`TAKEOVER_TIMED_NEEDS_VERIFIER_CLOCK`), (c) timed takeover with `nowMs - anchor.time < timedDelayMs` rejected even if `stmt.time` claims delay passed, (d) revoked standby anchoring below `recoveryFence` rejected (`TAKEOVER_BELOW_RECOVERY_FENCE`), (e) ordinary statement cannot advance `recoveryFence`. |
| **TS-08** | **`protectCertifiedPrefix` + active vs. deposed equivocation** | Release irreversible effect at `h = 5` with `protectCertifiedPrefix: true`. Assert timed takeover fails (`COMMITTEE_TIMED_TAKEOVER_FORBIDDEN`) and governed takeover at `anchorHeight = 4` fails (`COMMITTEE_CERTIFIED_PREFIX_PROTECTED`). Deliver conflicting old-epoch statement after valid takeover: assert `status === 'superseded'`, `deposedEquivocations.length === 1`, and `tracker.halted === false`. |
| **TS-09** | **`chronolog-checkpoint/v3` cold-boot O(tail) & equivalence** | Publish `v3` checkpoint at `h = 256` with 100 distinct `principalId`s (verifying `authorLastOps` Prolly witness stays well under 131 KiB). Cold-boot reader with `v3` checkpoint + 10 tail facts: assert `O(10)` signature verifications & reducer calls (preserving `log-checkpoint.test.ts` gate) and bit-identical `ExecutionFrontier` vs. full genesis replay (`checkpoints.trust = 'none'`). |
| **TS-10** | **`FoldInterruptedError` mid-batch resumability** | Trigger `missing-content` (`CAS_MISSING_NODE`) on fact `3` of a `6`-fact batch with tight `perStatementMaxFuel`. Assert facts `0..2` committed, facts `3..5` uncommitted, `settledHeight` unchanged. Hydrate missing node, resume with `facts.slice(3)` and `statementFuelUsed = err.folded.statementFuelUsed`. Assert bit-identical `ExecutionFrontier`, outcomes, and fuel total vs. uninterrupted fold. |
