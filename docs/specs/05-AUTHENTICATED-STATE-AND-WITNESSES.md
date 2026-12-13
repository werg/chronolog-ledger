# 05 — Authenticated State & Stateless Witnesses

**Status:** Active Foundational Specification (Working Draft — Pass 2, addressing all P0/P1/P2 findings from [2026-12-13-gpt-astra-6.3-review-pass2.md](../reviews/2026-12-13-gpt-astra-6.3-review-pass2.md))  
**Central Question:** *What must a verifier possess to validate a transition or continue computation at scale?*  
**Upstream Dependencies:** `CR-2` (Domain = Commitment Boundary) & `CR-3` (32-byte `principalId` + `@chronolog/prolly` + typed value envelopes + `ProllyMissingNodeError` + `chronolog-checkpoint/v3`) in [00-CHRONOLOG-REFACTORS.md](00-CHRONOLOG-REFACTORS.md)  
**Companion Specs:** [00-CHRONOLOG-REFACTORS.md](00-CHRONOLOG-REFACTORS.md) · [01-COMPUTATION-AND-EVIDENCE.md](01-COMPUTATION-AND-EVIDENCE.md) · [02-TEMPORAL-SEMANTICS.md](02-TEMPORAL-SEMANTICS.md) · [03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md) · [04-EXECUTABLE-TRANSITION-SEMANTICS.md](04-EXECUTABLE-TRANSITION-SEMANTICS.md) · [06-COMPOSITION-AND-MINIMAL-CORE.md](06-COMPOSITION-AND-MINIMAL-CORE.md)

> **Sole Canonical Ownership ([Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):**
> * **This specification owns:** `@chronolog/prolly` ledger table key/value encodings under `LedgerTopicState`, typed CAS value envelopes (`CasRef = ['cas', bstr(32)]` deterministic link extraction shared across tree building, mutation, GC, and proof verification), the 2-layer `TransitionWitness` schema, the stateless `verifyStep` algorithm, the structured `ProllyMissingNodeError → FoldInterruptedError` adapter, and measured scaling baselines / Phase 3 witness-optimization targets.
> * **Imported verbatim (never redefined here):**
>   * From **[Spec 00](00-CHRONOLOG-REFACTORS.md):** `principalId`, Normative Hash Preimage Registry (§2.2), and Strict Ledger CBOR Profile (§2.3).
>   * From **[Spec 02](02-TEMPORAL-SEMANTICS.md):** `DomainHeader`, `ExecutionFrontier`, `InputFrontier`, `VerifiedDomainInput`, `VerifiedAuthorityCut`, `BatchInterruptionCursor`, `CheckpointHeaderV3` (`chronolog-checkpoint/v3`), and `CheckpointHeadsDetail`.
>   * From **[Spec 03](03-RESOURCES-AND-AUTHORITY.md):** `LedgerTopicState`, `U256` (`bstr(32)` unsigned big-endian), `OwnershipGuard`, `VersionedObject`, `ResourceDescriptor`, `SettledAllowanceState`, `OutboxRecord`, `IntentBody`, `ProposedIdentity`, `TransitionIntent`, and the authoritative 6-stage execution pipeline.
>   * From **[Spec 06](06-COMPOSITION-AND-MINIMAL-CORE.md):** Authoritative Phase 0–7 roadmap (stateless witness qualification lives strictly in **Phase 3**) and the 18 Phase 0 golden conformance vectors.
>
> **Non-Frozen Notice:** Wire tags, CBOR tuple indices, and domain separators in this document remain working identifiers until Phase 0 independent Lean 4 + TypeScript evaluators pass all 18 golden conformance vectors ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).

---

## 1. Why Converge Authenticated Ledger State on `@chronolog/prolly` (`CR-2`, `CR-3`)

The architectural reviews ([Pass 1](../reviews/2026-12-13-gpt-astra-6.3-review.md) and [Pass 2](../reviews/2026-12-13-gpt-astra-6.3-review-pass2.md)) confirmed two structural flaws in building stateless ledger verification over Chronolog's legacy `TopicKernel` / `LiveExecutionPartition` layout, alongside concrete upstream seams in `@chronolog/prolly` that `CR-3` must close.

### 1.1 Flaw 1 — The 66-Author Scaling Cliff (Solved by Scoped `principalId` + `@chronolog/prolly`, `CR-3`)

In legacy `LiveExecutionPartition` ([execution-state.ts](file:///home/werg/chronolog/packages/materializer/src/execution-state.ts#L304-L326)) and pre-`CR-3` `DomainFoldState` ([domain-fold.ts](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L435-L458)), `authorHeads` / `authorLastOps` are serialized inline as flat arrays keyed by **full 1,952-byte ML-DSA-65 public keys** (`3,904` lowercase hex characters in JSON wire form):

| Active Authors | Legacy Inline Descriptor (`chronolog-exec/v4`) | `CR-3` Prolly `authorLastOpsRoot` Commitment |
|---:|---:|---:|
| 1 | 2,017 B | 32 B root hash (+ ~0.5 KiB read proof) |
| 64 | 127,577 B | 32 B root hash (+ ~0.8 KiB read proof) |
| **66** | **131,563 B (exceeds 128 KiB budget)** | **32 B root hash (+ ~0.8 KiB read proof)** |
| 10,000 | ~19.9 MB (unusable for checkpoints or witnesses) | 32 B root hash (+ ~1.0–1.2 KiB read proof) |

**Scoped Resolution (`CR-3`, `P0.4`):**
1. **32-byte `principalId` in compact registers and ledger state:**
   $$\text{principalId} = \text{SHA-256}(\texttt{"chronolog/principal/v1"} \parallel \text{mldsa65PubKeyBytes}[1952]) \quad (\texttt{bstr(32)})$$
   Compact registers (`authorLastOpsRoot`, `VersionedObject.ownership`, `CapabilityPayload`, `EscrowDatum`, `SettledAllowanceState`) use strict 32-byte `principalId`s (61× smaller than raw 1,952-byte keys), with zero length-sniffing compatibility shims.
2. **Raw signing keys & privacy preserved where semantics require them:** Consistent with [Spec 00 `CR-3`](00-CHRONOLOG-REFACTORS.md) and [Spec 02 §2.3](02-TEMPORAL-SEMANTICS.md), full 1,952-byte ML-DSA-65 public keys remain in signed authentication material, `tx.author`, and explicit key-bearing contracts, and epoch-scoped pseudonyms on hidden-sender private domains ([log-session-genesis.ts](file:///home/werg/chronolog/packages/peer-session/src/log-session-genesis.ts#L29-L51)) are preserved via a **scoped `authority` key directory** (per-log / per-group registration and historical retention, never forcing a globally public raw-key directory).
3. **Synchronous head-access seam for QuickJS / SQLite (`P0.4`):** Because `@chronolog/prolly` lookups ([tree.ts](file:///home/werg/chronolog/packages/prolly/src/tree.ts#L396-L407)) are asynchronous while QuickJS ([quickjs-sandbox.ts](file:///home/werg/chronolog/packages/materializer/src/quickjs-sandbox.ts#L1571-L1596)) and SQLite-CAS ([driver.ts](file:///home/werg/chronolog/packages/sqlite-cas/src/driver.ts#L268-L270)) host callbacks are synchronous, `DomainFoldEngine` uses the explicit **hydrate-and-interrupt** seam specified in [Spec 02 §2.3](02-TEMPORAL-SEMANTICS.md) (capturing immutable `headsRoot`, pre-hydrating known keys while preserving `DomainFoldHeads.known` `unknown` vs. `proven absent`, throwing `ProllyMissingNodeInterrupt` on an unhydrated access, and committing staged updates atomically with the fact).

### 1.2 Flaw 2 — Coupled Public Partitions & `$assets` Cross-Scope Rejection (Solved by `CR-2`)

In legacy [kernel-roots.ts](file:///home/werg/chronolog/packages/materializer/src/kernel-roots.ts#L68-L105), all public topics share one `'public'` storage partition, coupling collaborative edits to settled economic topics. Under `CR-2`, every domain `d` commits an independent canonical **`DomainHeader` → `domainStateRoot(d)`** ([Spec 02 §2.3](02-TEMPORAL-SEMANTICS.md)). Mutating domain `collab` never alters `domainStateRoot(resources)`. Authority lives in the dedicated `authority` domain, bound via authenticated `VerifiedAuthorityCut` (`authorityHeight`, `authorityStatementHash`, `authorityRoot`).

### 1.3 Why `@chronolog/prolly` (With Concrete Upstream Fixes Required by `CR-3`)

Upstream `@chronolog/prolly` ([chunker.ts](file:///home/werg/chronolog/packages/prolly/src/chunker.ts), [tree.ts](file:///home/werg/chronolog/packages/prolly/src/tree.ts), [proof.ts](file:///home/werg/chronolog/packages/prolly/src/proof.ts)) provides four core capabilities:

1. **History Independence (Confluence):** Content-defined chunk boundaries depend solely on `(storageKey, level, config)` and the logical key-value map — never on insertion order, batching, or checkpoint cut points.
2. **Pure-JS Inclusion & Absence Proofs:** `proof.ts` implements `proveInclusion`, `proveAbsence`, and pure-JS `verifyProllyProof` using counted RFC-6962 binary Merkle trees per chunk (checking exact global adjacency `right.index === left.index + 1` on absences) with zero SQLite, WASM, or CAS runtime dependencies.
3. **Dual Keying Modes:** `'hash-keyed'` (`SHA-256("chronolog-prolly-key/v1:" || domain || 0x00 || key)`) balances adversarial key distributions and conceals unrelated key/value plaintexts (see exact disclosure bounds in §2.4); `'order-keyed'` supports local wallet/indexer range queries (`rangeProllyEntries`, `diffProllyTreeHashes`) outside consensus state.
4. **Incremental Splicing & Unified Tree Format:** `mutateProllyTree` splices touched chunks incrementally via `OldLevelCursor` and, once `CR-1`/`CR-3` retire `chronolog-cas-map/v1`, eliminates duplicate authenticated map implementations from the Tier-1 verification surface.

**Three concrete upstream seams in `@chronolog/prolly` that `CR-3` MUST fix before Phase 1–3 (`P0.13`):**
1. **Typed CAS value envelopes for `prollyValueLinks()`** (§2.3) — upstream currently regex-scans ASCII `cas:sha256-...` strings and misses binary CBOR hashes.
2. **Structured `ProllyMissingNodeError`** (§4.2) — upstream currently throws raw string messages (`PROLLY_NODE_MISSING: <hash>`) instead of structured errors recognized by `DomainFoldEngine`.
3. **No reliance on last-write-wins mutation ordering** (§3.3) — `tree.ts:575–585` deduplicates mutations by `storageKey` keeping the last entry; ledger mutations MUST coalesce per key before calling `mutateProllyTree`.

---

## 2. Canonical Authenticated State Hierarchy & Table Layouts (`P0.1`, `P0.2`, `P0.8`, `P0.13`)

### 2.1 Single Unified Commitment Hierarchy (`DomainHeader` → `LedgerTopicState`)

Spec 05 does **not** define a separate `domainStateHeader` or unregistered `hashDomain('domainState', ...)` (`P0.1`, `P0.2`). Every Chronolog domain — collaborative, authority, or resource-ledger — commits through **Spec 02's sole canonical `DomainHeader`**, and a ledger domain nests **Spec 03's sole canonical 7-element `LedgerTopicState`** directly inside `DomainHeader.topicsRoot`:

```text
ExecutionFrontier (Spec 02 §2.3 — 3-element Strict Ledger CBOR array; zero local diagnostics):
  [inputFrontierHash, domainStateRoot, statementFuelUsed]
  executionFrontierHash = hashDomain('executionFrontier', encodeLedgerCbor(executionFrontier))
                          // registered tag: 'chronolog/execution-frontier/v1' (Spec 00 §2.2)
        │
        ▼  domainStateRoot = hashDomain('domainHeader', encodeLedgerCbor(domainHeader))
           // registered tag: 'chronolog/domain-header/v1' (Spec 00 §2.2)

DomainHeader (Spec 02 §2.3 — 9-element Strict Ledger CBOR array):
  [
    logId,              // bstr(32)
    domainId,           // tstr
    paramsRoot,         // bstr(32) | null  — CAS hash of DomainParams CBOR
    topicsRoot,         // bstr(32) | null  — @chronolog/prolly(topicName -> TopicStateCommitment)
    prefixBindingsRoot, // bstr(32) | null  — @chronolog/prolly of dynamic topic prefix bindings
    headsRoot,          // bstr(32) | null  — hash of [topicLastOpsRoot, authorLastOpsRoot]
    sealsRoot,          // bstr(32) | null  — @chronolog/prolly of active monotonic path seals
    requestRoot,        // bstr(32) | null  — @chronolog/prolly of commandId idempotency records
    receiptsRoot        // bstr(32) | null  — @chronolog/prolly of deterministic receipts
  ]
        │
        ▼  topicsRoot opens ledger topic key (e.g., "ledger") -> TopicStateCommitment:
           [programHash, ledgerTopicDigest]
           where ledgerTopicDigest = hashDomain('ledgerTopic', encodeLedgerCbor(ledgerTopicState))
           // registered tag: 'chronolog-ledger/topic-state/v1' (Spec 00 §2.2)

LedgerTopicState (Spec 03 §1.3 — 7-element Strict Ledger CBOR array):
  [
    objectsRoot,             // ProllyRoot (bstr(32) | null) — live VersionedObjects
    consumedRoot,            // ProllyRoot (bstr(32) | null) — consumed (objectId, version) tombstones
    resourceDefinitionsRoot, // ProllyRoot (bstr(32) | null) — immutable ResourceDescriptors
    supplyRoot,              // ProllyRoot (bstr(32) | null) — per-ResourceId U256 supply state
    allowancesRoot,          // ProllyRoot (bstr(32) | null) — SettledAllowanceState (null in Phase 0–1)
    mintedNftsRoot,          // ProllyRoot (bstr(32) | null) — minted NFTs registry (null in Phase 0–1)
    outboxRoot               // ProllyRoot (bstr(32) | null) — durable authenticated OutboxRecords
  ]
```

**Canonical encoding & empty-root rules ([Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)):**
* Every root field is encoded as `bstr(32)` when non-empty, or CBOR **`null`** when the table holds 0 entries (`ProllyRoot = Bytes32 | null`, never an empty byte string and never an unencoded hex string).
* Every canonical structure uses **Strict Ledger CBOR** (`encodeLedgerCbor` / `decodeLedgerCbor`: RFC 8949 definite lengths, shortest integers, unique sorted map keys, canonical round-trip check, max depth `32`, **zero floating-point types**, exact `U64` decoded as `bigint`, exact **`U256` encoded as `bstr(32)` unsigned big-endian**).
* **Complete opening path (`P0.12`):** Any light client or `CertifiedExport` verifier proving a ledger object or outbox record under `domainStateRoot` MUST open the full chain: `ExecutionFrontier → DomainHeader → topicsRoot (exact topic key) → LedgerTopicState → tableRoot → exact key inclusion/absence → canonical decoded value`.

### 2.2 Per-Table `@chronolog/prolly` Schemas (Aligned Verbatim with Spec 03)

Every consensus-committed table below uses **`hash-keyed`** mode with a distinct Prolly `domain` separator so proofs from one table can never replay against another table. All stored values are Strict Ledger CBOR blobs aligned 1:1 with **[Spec 03 §1–§3](03-RESOURCES-AND-AUTHORITY.md)**:

#### A. Tables Inside `LedgerTopicState` (7 Roots)

| `LedgerTopicState` Slot | Prolly Mode & Domain Separator | Unhashed Key (Canonical Bytes) | Canonical Value Schema (Strict Ledger CBOR — Owned by Spec 03) | Phase 0–1 Status |
| :--- | :--- | :--- | :--- | :--- |
| **`objectsRoot`** | `hash-keyed`<br>`"ledger/objects/v1"` | `objectId` (`bstr(32)`) | **`VersionedObject`** ([Spec 03 §1.4](03-RESOURCES-AND-AUTHORITY.md)): `{ objectId: bstr(32), version: U64, domainId: tstr, ownership: OwnershipGuard, resources: ResourceEntry[], datum: bstr, capability: CapabilityPayload \| null, provenance: { originLogId: bstr(32), originDomainId: tstr, createdTxId: bstr(32) } }` — where `OwnershipGuard` is the 4-variant union (`immutable \| ownedByPrincipal \| ownedByPredicate \| sharedByPredicate`, no separate top-level `predicateRef`), `ResourceEntry.fungibleAmount` is **`U256` (`bstr(32)`)** `> 0`, and predicate refs use `CasRef = ['cas', bstr(32)]`. | **Active** |
| **`consumedRoot`** | `hash-keyed`<br>`"ledger/consumed/v1"` | `encodeLedgerCbor([objectId: bstr(32), version: U64])` | **`ConsumedMarker`**: `{ txId: bstr(32), factId: bstr(32), settledHeight: U64, batchIndex: u32 }` | **Active** |
| **`resourceDefinitionsRoot`** | `hash-keyed`<br>`"ledger/resource-defs/v1"` | `resourceId` (`bstr(32)`) | **`ResourceDescriptor`** ([Spec 03 §1.2](03-RESOURCES-AND-AUTHORITY.md)): `{ resourceId: bstr(32), kind: 'fungible' \| 'non-fungible', originLogId: bstr(32), originDomainId: tstr, issuerPrincipalId: bstr(32), salt: bstr(32), displayDecimals: u8, supplyPolicy: 'fixed-genesis' \| 'capability-controlled' \| 'capped', maxSupply: U256 \| null, policyPredicateRef: CasRef \| null, metadataDigest: bstr(32) }` | **Active** (`'fungible'` only; `'non-fungible'` rejects `resource:nft_deferred`) |
| **`supplyRoot`** | `hash-keyed`<br>`"ledger/supply/v1"` | `resourceId` (`bstr(32)`) | **`SupplyRecord`**: `{ resourceId: bstr(32), totalMinted: U256, totalBurned: U256, circulating: U256 }` (all `bstr(32)` unsigned big-endian; checked `U256` invariant `circulating + totalBurned === totalMinted`, and `circulating <= maxSupply` when `supplyPolicy === 'capped'`). | **Active** |
| **`allowancesRoot`** | `hash-keyed`<br>`"ledger/allowances/v1"` | `allowanceId` (`bstr(32)`) | **`SettledAllowanceState`** ([Spec 03 §3.2](03-RESOURCES-AND-AUTHORITY.md)): `{ allowanceId, parentLogId, parentDomainId, targetScope: { logId, domainId }, grantorPrincipalId, delegate, resourceId, grantEpoch: U64, originalBudget: U256, remaining: U256, nextSequence: U64, acceptedSpendHash: bstr(32), expiryHeight: U64, graceWindowHeights: U64, closed: bool }` | **Canonical `null` in Phase 0–1**; active Phase 2+ |
| **`mintedNftsRoot`** | `hash-keyed`<br>`"ledger/minted-nfts/v1"` | `encodeLedgerCbor([resourceId: bstr(32), tokenId: bstr(32)])` | **`MintedNftMarker`**: `{ mintTxId: bstr(32), settledHeight: U64 }` | **Canonical `null` in Phase 0–1**; deferred past Phase 0–1 |
| **`outboxRoot`** | `hash-keyed`<br>`"ledger/outbox/v1"` | `effectId` (`bstr(32)`) | **`OutboxRecord`** ([Spec 03 §1.3](03-RESOURCES-AND-AUTHORITY.md)): `{ effectId: bstr(32), txId: bstr(32), logId: bstr(32), domainId: tstr, settledHeight: U64, batchIndex: u32, effectiveTimeMs: U64, effectKind: tstr, payload: bstr, payloadDigest: bstr(32) }` | **Active** |

#### B. Domain-Level Tables Inside `DomainHeader` (Shared Across All Chronolog Domains)

| `DomainHeader` Slot | Prolly Mode & Domain Separator | Unhashed Key | Canonical Value Schema | Purpose |
| :--- | :--- | :--- | :--- | :--- |
| **`topicsRoot`** | `hash-keyed`<br>`"domain/topics/v1"` | `utf8(topicName)` | `[programRef: CasRef, topicStateDigest: bstr(32)]` (plus `CasRef` to `LedgerTopicState` blob for ledger topics) | Maps each domain topic to its pinned program and state commitment. |
| **`headsRoot`** | Commitment over `[topicLastOpsRoot, authorLastOpsRoot]` | • `topicLastOpsRoot` (`"domain/topic-heads/v1"`): `utf8(topicName)`<br>• `authorLastOpsRoot` (`"domain/author-heads/v1"`): `principalId` (`bstr(32)`) | • Topic head: `lastAcceptedFactId: bstr(32)`<br>• Author head: `[lastAcceptedFactId: bstr(32), effectiveTimeMs: U64]` | Replaces flat `DomainFoldState.lastOps` & `authorLastOps` (`CR-3`); aligns directly with Spec 02 `CheckpointHeadsDetail`. |
| **`prefixBindingsRoot`** | `hash-keyed`<br>`"domain/prefix-bindings/v1"` | `utf8(prefix)` | `PrefixBindingRecord` (pinned program `CasRef` + binding config) | Dynamic topic prefix bindings. |
| **`sealsRoot`** | `hash-keyed`<br>`"domain/seals/v1"` | `utf8(topicPath)` | `PathSealRecord` (`'frozen' \| 'append-only'`, sealedAtHeight) | Monotonic kernel-enforced path seals. |
| **`requestRoot`** | `hash-keyed`<br>`"domain/requests/v1"` | `requestKey` (`bstr(32)`, Spec 03 §2.1) | `{ txId: bstr(32), outcomeDigest: bstr(32), settledHeight: U64 }` | Deterministic `commandId` retry deduplication & conflict detection (`intent:duplicate_already_committed` / `intent:command_id_conflict`). |
| **`receiptsRoot`** | `hash-keyed`<br>`"domain/receipts/v1"` | `txId` (`bstr(32)`) | `DeterministicReceiptRecord` (canonical status code, settled position, outbox effect IDs; excludes local non-consensus diagnostics) | Portable receipt lookup & effect binding. |
| **`paramsRoot`** | Direct CAS blob (`CasRef`) | — | `DomainParams` CBOR: `{ logId, domainId, orderingMode, prollyChunker, crlInterpreterProfile, costScheduleHash, perStatementMaxFuel, maxDatumBytes, maxOutputs, maxWitnessBytes, authorityDomainId, proofBackendId \| null }` | Pinned domain execution parameters & chunker configuration. |

*(Local non-consensus `CommandOutcomeRecord` logs and secondary wallet/indexer views—such as `order-keyed` `(principalId, resourceId, objectId)` indexes for balance queries—live strictly **outside** `DomainHeader` and `ExecutionFrontier`.)*

---

### 2.3 Typed CAS Value Envelopes & Deterministic `prollyValueLinks()` (`CR-3`, `P0.13`)

#### Confirmed Upstream Mismatch

In current upstream Chronolog, `prollyValueLinks()` ([chunker.ts:338–358](file:///home/werg/chronolog/packages/prolly/src/chunker.ts#L338-L358)) extracts CAS links from Prolly leaf value bytes solely by scanning the raw byte buffer for ASCII substrings matching:

```text
cas:sha256-<64 lowercase hex characters>
```

Confirmed at runtime during Pass-2 review: **raw 32-byte binary CBOR digests stored inside CBOR leaf values are completely invisible to `prollyValueLinks()`**. If left unfixed, any `VersionedObject.ownership.predicateRef`, `ResourceDescriptor.policyPredicateRef`, or `topicsRoot` program reference stored as raw binary bytes would NOT be recorded in the value's CAS `links` array—causing:
* **Incomplete CAS garbage-collection reachability** (referenced CRL ASTs or subtrees could be evicted);
* **Incomplete checkpoint content closure** (cold readers would miss referenced programs or blobs); and
* **Hash divergence during `verifyProllyProof`**, which recomputes `valueHash = computeCasHashPure(valueBytes, prollyValueLinks(valueBytes))` at [proof.ts:601](file:///home/werg/chronolog/packages/prolly/src/proof.ts#L601).

#### Normative `CR-3` Fix: Deterministic Typed CBOR Value Envelopes

1. **Canonical `CasRef` representation ([Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)):** Every CAS content link embedded inside a Strict Ledger CBOR Prolly value MUST be encoded as the explicit 2-element typed CBOR array:
   ```text
   CasRef := ['cas', bstr(32)]
   ```
   (rendered as `cas:sha256-<64 lowercase hex>` at JS/JSON boundaries). Non-link digests (such as `objectId`, `resourceId`, `principalId`, `agreementDigest`, `metadataDigest`) remain plain `bstr(32)` and are NEVER mistaken for CAS reachability links.
2. **Typed Prolly value envelope:** Ledger Prolly values use a deterministic envelope recognized by `prollyValueLinks(valueBytes)` (e.g., Strict Ledger CBOR payload tagged/prefixed as a typed CBOR envelope, or domain-scoped link extractor selected by the tree's `valueLinkMode: 'ascii-scan' | 'cbor-casref-v1'` committed in `ProllyRootHeader`):
   * Under `'cbor-casref-v1'`, `prollyValueLinks(valueBytes)` parses the Strict Ledger CBOR value once (enforcing depth `<= 32` and strict canonical decoding), walks arrays and maps deterministically, collects every `['cas', bstr(32)]` tuple into its canonical `cas:sha256-<hex>` link string, deduplicates, and sorts lexicographically.
   * Under `'ascii-scan'` (existing non-ledger text/JSON page-log values), upstream's existing ASCII scan remains intact.
3. **Single shared link extractor across every path:** The exact same `prollyValueLinks(valueBytes, valueLinkMode)` function MUST be invoked by:
   * `buildProllyTree` ([tree.ts](file:///home/werg/chronolog/packages/prolly/src/tree.ts)),
   * `mutateProllyTree` ([tree.ts](file:///home/werg/chronolog/packages/prolly/src/tree.ts)),
   * `verifyProllyProof` ([proof.ts:601](file:///home/werg/chronolog/packages/prolly/src/proof.ts#L601)),
   * `WitnessCasStore` verification (§3.3), and
   * CAS garbage-collection and `chronolog-checkpoint/v3` content-closure walkers.

This guarantees 100% agreement between CAS node hashes, proof verification, GC retention, and sparse checkpoint closures.

---

### 2.4 Exact Disclosure Bounds, Complexity Reality & Chunker Profiles (`P0.14`, `§4.6`)

#### Exact Disclosure Statement (No "Zero Disclosure" Claim)

Hash-keyed `@chronolog/prolly` proofs (`ProllyProof`) and mutation spines (`ProllySpineWitness`) **do NOT provide zero-knowledge or zero disclosure**. Their exact confidentiality boundary is:

* **What `hash-keyed` proofs and spines conceal:** Unrelated key plaintexts and unrelated value plaintexts. Untouched entries co-located in a leaf chunk (or bracketing an absence proof) appear strictly as `[storageKey: bstr(32), valueCasHash: bstr(32)]`, never plaintext keys or value bytes.
* **What `hash-keyed` proofs and spines MAY STILL REVEAL:**
  1. **Approximate and exact tree cardinalities** (from `ProllyRootHeader.count` and RFC-6962 counted Merkle subtree counts);
  2. **Tree height, chunk boundaries, and chunk fanout structure**;
  3. **32-byte key hashes (`storageKey`) and 32-byte value CAS hashes** of adjacent or co-located entries;
  4. **Key equality and value equality across proofs** (observing the same `storageKey` or `valueCasHash` in two proofs reveals that the same key or identical value bytes appear in both);
  5. **Offline-guessable low-entropy identifiers** (any adversary who can enumerate candidate keys—such as small sequential integers or low-entropy topic names—can compute `SHA-256("chronolog-prolly-key/v1:" || domain || 0x00 || guess)` offline and test membership against leaked key hashes).

Applications requiring hiding of cardinalities, key equality, or transaction graphs require encrypted private partitions or Phase 5+ zero-knowledge hiding proofs ([Spec 06 §4.3](06-COMPOSITION-AND-MINIMAL-CORE.md)), not `hash-keyed` Prolly proofs alone.

#### Honest Mutation-Spine Complexity (Expected vs. Worst-Case)

In [C/packages/prolly/src/tree.ts:611–681,699–800](file:///home/werg/chronolog/packages/prolly/src/tree.ts#L611-L800), `mutateProllyTree` rechunks modified runs until old and new chunk boundaries resynchronize. Although the natural boundary predicate `isProllyBoundary` depends only on `(storageKey, level, targetSize)`, actual chunk cuts are also constrained by **`minSize`, `maxSize`, and the accumulated chunk length**:

* **Expected complexity:** Under uniform SHA-256 key hashing, expected spine size for $k$ mutated keys in an $N$-entry table is $O(k \log N)$.
* **Worst-case boundary propagation (NOT strictly 1 adjacent chunk!):** A run of forced `minSize` or `maxSize` chunks can propagate boundary resynchronization across **multiple** neighboring chunks—meaning strict $O(k \log N)$ and "at most 1 adjacent chunk" are false worst-case bounds.
* **Operational mitigation:** Every ledger domain MUST pin a hard witness-size ceiling (`DomainParams.maxWitnessBytes`), reject over-budget witnesses deterministically (`WITNESS_BUDGET_EXCEEDED`), and include adversarial forced-`minSize`/`maxSize`-run workloads in Phase 3 qualification (§5.2).

#### Chunker Profiles (`STANDARD` vs. Experimental `COMPACT`)

`@chronolog/prolly` parameterizes chunking via `ProllyChunkerConfig = { targetSize, minSize, maxSize }` ([chunker.ts:20–32,164–178](file:///home/werg/chronolog/packages/prolly/src/chunker.ts#L20-L32)), committed inside every `ProllyRootHeader` and pinned by `DomainParams.prollyChunker`:

* **`PROLLY_CHUNKER_STANDARD`** (`{ targetSize: 32, minSize: 4, maxSize: 256 }`): Upstream production default; high storage density and fast read checkpoints.
* **`PROLLY_CHUNKER_COMPACT`** (`{ targetSize: 16, minSize: 4, maxSize: 64 }`): **Experimental witness-optimization profile** (accepted by upstream `chunker.ts` and validated by the Pass-2 probe in §3.4). It reduces per-chunk fanout and bounds maximum chunk length to 64 entries, and will be benchmarked alongside smaller/larger chunking profiles and link-reconstruction encodings during Phase 3 witness optimization (§3.4).

---

## 3. Two-Layer Stateless Transition Witnesses & `verifyStep` (`P0.13`, `P0.14`)

*(Qualification phase per [Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md): **Phase 3**.)*

### 3.1 Two Composable Witness Layers & Complete Access-Trace Generation

1. **Layer A — Selective-Disclosure Read Proofs (`ProllyProof`, `chronolog-prolly-proof/v1`):**
   * Used for read-only lookups (`readOnlyRefs`, unmodified `ResourceDescriptor`s, unmodified `SettledAllowanceState`s, `sealsRoot` / `requestRoot` non-collision checks, `authorityRoot` key/role/revocation-absence proofs, and standalone light-client / `CertifiedExport` verification).
   * Verified by pure-JS `verifyProllyProof(root, proof, options)` ([proof.ts:543–547](file:///home/werg/chronolog/packages/prolly/src/proof.ts#L543-L547))—always passing `(root, proof, { expectedKeyMode, expectedDomain, expectedKey, expectedKind })` and verifying the exact decoded value.
2. **Layer B — Mutation Spine Witness (`ProllySpineWitness`):**
   * Used strictly for Prolly tables mutated by the transition (`objectsRoot`, `consumedRoot`, `outboxRoot`, `headsRoot` subtrees, `requestRoot`, `receiptsRoot`, and—when minting/burning/reconciling—`supplyRoot` or `allowancesRoot`).
   * Supplies the minimal pre-state CAS nodes (`ProllyRootNode`, `ProllyBranchNode`, `ProllyLeafNode`, and read original value blobs) needed to execute the **exact same** verification checks and `mutateProllyTree` calls inside an isolated `EphemeralWitnessCasStore`.

#### Complete Verification + Mutation Access-Trace Recording (`P0.13`)

Running `mutateProllyTree` alone through a recording `ProllyCasReader` wrapper is **insufficient** to generate a complete witness: `mutateProllyTree` can update or delete entries using only `valueHash` references without loading the original value blobs read during Stage 2–5 semantic validation (such as `VersionedObject` resources/datums/capabilities, `ResourceDescriptor`s, `SupplyRecord`s, CRL program ASTs, and authority registers).

Therefore, **stateless witness generation MUST execute the complete Stage 1–6 verification AND mutation pipeline against an isolated, writable CAS overlay** wrapping the pre-state CAS:
1. All pre-state CAS reads performed during Stages 1–5 (authority resolution, revocation checks, input/read-only object loads, resource definitions, supply records, CRL program AST loads, idempotency/seal checks) and Stage 6 (`mutateProllyTree` chunk traversal and boundary resynchronization) are recorded in the overlay's read trace.
2. All writes produced during Stage 6 stay isolated in the writable overlay without mutating the replica's store during dry-run witness generation.
3. Read-only tables emit minimal Layer A `ProllyProof`s for every key read; mutated tables emit Layer B `ProllySpineWitness`es containing every recorded pre-state CAS node (tree chunks + read value blobs) deduplicated by hash, plus the declared program/content closure.

---

### 3.2 Canonical `TransitionWitness` & `verifyStep` Input Context (`P0.13`)

Stateless verification MUST receive the full verified execution context—never just `(prevDomainStateRoot, intent, witness)`—because identical pre-state and intent can legitimately accept or reject depending on committed batch `effectiveTimeMs`, `(height, batchIndex)`, remaining statement fuel, outer `factId`/`intentId`, `logId`/`domainId`, `VerifiedAuthorityCut`, execution config, and declared content/program closure:

```ts
/** Trusted pre-step execution state (Spec 02 §2.3 ExecutionFrontier). */
export interface TrustedPreState {
  readonly inputFrontierHash: Digest32
  readonly domainStateRoot: Digest32
  readonly statementFuelUsed: U64
}

/** Verified batch & contract execution context derived from Spec 02 VerifiedDomainInput. */
export interface VerifiedBatchContext {
  readonly logId: Digest32
  readonly domainId: string
  readonly contractHash: Digest32
  readonly orderingMode: 'authored-crdt' | 'settled-sequence'
  readonly epoch: U64
  readonly height: U64
  readonly batchIndex: number                     // 0-based position in VerifiedSettlementBatch
  /** Consensus-anchored effective time (sole deadline clock in 'settled-sequence'). */
  readonly effectiveTimeMs: U64
  readonly perStatementMaxFuel: U64
  readonly remainingStatementFuel: U64
  /** Authenticated authority execution cut (authorityHeight, authorityStatementHash, authorityRoot). */
  readonly authorityCut: VerifiedAuthorityCut
  /** Committed cross-domain / foreign export dependencies for this batch. */
  readonly dependencies: CommittedDependencyLinks
  /** Pinned interpreter profile & domain execution limits (must match DomainParams). */
  readonly executionConfigHash: Digest32
}

/** Authenticated outer fact envelope wrapping the signed TransitionIntent (Spec 03 §2.1). */
export interface VerifiedFact {
  readonly factId: Digest32                       // outer signed fact digest
  readonly intentId: Digest32                     // signature-independent semantic intent digest
  readonly authorPubKey: Uint8Array               // bstr(1952) ML-DSA-65 pubkey (or scoped pseudonym key)
  readonly intent: TransitionIntent
}
```

```text
TransitionWitness := {
  format: 'chronolog-ledger-witness/v1',

  // 1. Pre-state commitment openings (bound to trustedPreState.domainStateRoot)
  prevDomainHeader: DomainHeader,                 // 9-element Spec 02 array
  prevHeadsDetail: CheckpointHeadsDetail,         // { topicLastOpsRoot, authorLastOpsRoot }
  ledgerTopicName: tstr,                          // exact topic key inside prevDomainHeader.topicsRoot
  ledgerTopicProof: ProllyInclusionProof | ProllySpineWitness, // opens topicsRoot -> [programRef, ledgerTopicDigest]
  prevLedgerTopicState: LedgerTopicState,         // 7-element Spec 03 array
  paramsBytes: bstr,                              // canonical DomainParams CBOR; CAS hash == prevDomainHeader.paramsRoot

  // 2. Authenticated authority subroots & proofs at verifiedBatchContext.authorityCut.authorityRoot
  authorityOpening: {
    authorityDomainHeader: DomainHeader,          // hashes to authorityCut.authorityRoot
    keysRootProof: ProllyInclusionProof,          // opens authority topicsRoot -> authority/keys/v1 root
    rolesRootProof?: ProllyInclusionProof,        // opens authority roles subroot (when roles are queried)
    revocationsRootProof?: ProllyInclusionProof,  // opens authority revocations subroot (when capabilities exercised)
    signerKeyProofs: [ProllyInclusionProof],      // 1 per requiredSigners[i] (plus fact author)
    roleMembershipProofs: [ProllyProof],          // required role checks
    revocationAbsenceProofs: [ProllyAbsenceProof] // 1 per exercised CapabilityPayload.revocationAnchor
  },

  // 3. Declared executable program & content closure (verified by exact CasRef hash)
  declaredClosure: {
    crlPrograms: [[casHash: bstr(32), astBytes: bstr, links: [bstr(32)]], ...],
    declaredContent: [[casHash: bstr(32), bytes: bstr, links: [bstr(32)]], ...]
  },

  // 4. Layer A: Selective-disclosure read-only proofs (strictly keyed & verified against derived read set)
  readOnlyProofs: {
    objects:      [ProllyInclusionProof],         // intent.readOnlyRefs (kind === 'object') against objectsRoot
    resourceDefs: [ProllyInclusionProof],         // all referenced ResourceIds against resourceDefinitionsRoot
    supply:       [ProllyInclusionProof],         // read-only supply entries (if not in supply spine)
    allowances:   [ProllyProof],                  // read-only allowance entries (Phase 2+)
    seals:        [ProllyProof],                  // active path-seal checks against sealsRoot
    requests:     [ProllyProof]                   // commandId lookup if requestRoot not mutated
  },

  // 5. Layer B: Minimal CAS node spines for mutated tables (complete verification + mutation trace)
  spines: {
    objects?:       ProllySpineWitness,
    consumed?:      ProllySpineWitness,
    supply?:        ProllySpineWitness,
    allowances?:    ProllySpineWitness,
    outbox?:        ProllySpineWitness,
    topicLastOps?:  ProllySpineWitness,
    authorLastOps?: ProllySpineWitness,
    requests?:      ProllySpineWitness,
    receipts?:      ProllySpineWitness,
    topics?:        ProllySpineWitness
  },

  // Optional sanity commitment checked after deterministic recomputation
  expectedNextDomainStateRoot?: bstr(32)
}

ProllySpineWitness := {
  prevRoot: bstr(32) | null,
  // Phase 3 optimization target (§3.4): reconstruct deterministic links from canonical chunk/envelope bytes
  // instead of shipping explicit link arrays where possible.
  casNodes: [[hash: bstr(32), bytes: bstr, links: [bstr(32)]], ...], // sorted by hash, deduplicated
  readKeys: [bstr, ...]                                             // unhashed keys whose original values are read
}
```

---

### 3.3 Deterministic `verifyStep` Algorithm (One Semantic Transition Function) (`P0.13`)

Full-state `DomainFoldEngine` and stateless `verifyStep` MUST invoke the **exact same semantic transition function** (Spec 03 §2.2's authoritative 6-stage pipeline) over a shared `AuthenticatedLedgerStateView` interface:

```text
function verifyStep(trustedPreState, verifiedBatchContext, verifiedFact, witness):
  // 0. Enforce outer hard transport cap before decoding untrusted witness bytes
  assert byteLength(witness) <= MAX_WITNESS_WIRE_BYTES            // WITNESS_BUDGET_EXCEEDED

  // 1. Bind pre-state openings to trustedPreState.domainStateRoot & verifiedBatchContext
  assert hashDomain('domainHeader', encodeLedgerCbor(witness.prevDomainHeader))
           == trustedPreState.domainStateRoot                     // ERR_PRESTATE_HEADER_MISMATCH
  assert witness.prevDomainHeader.logId    == verifiedBatchContext.logId
  assert witness.prevDomainHeader.domainId == verifiedBatchContext.domainId
  assert verifiedFact.intent.body.logId    == verifiedBatchContext.logId
  assert verifiedFact.intent.body.domainId == verifiedBatchContext.domainId
  assert hashHeadsDetail(witness.prevHeadsDetail) == witness.prevDomainHeader.headsRoot

  // Verify DomainParams, executionConfig binding & domain witness byte cap
  assert computeCasHashPure(witness.paramsBytes, prollyValueLinks(witness.paramsBytes, 'cbor-casref-v1'))
           == witness.prevDomainHeader.paramsRoot                 // CAS_HASH_MISMATCH
  params := decodeDomainParams(witness.paramsBytes)
  assert params.executionConfigHash == verifiedBatchContext.executionConfigHash
  assert byteLength(witness) <= params.maxWitnessBytes            // WITNESS_BUDGET_EXCEEDED

  // Verify topicsRoot opening -> exact LedgerTopicState
  assert verifyTopicOpening(witness.prevDomainHeader.topicsRoot, witness.ledgerTopicName,
                            witness.ledgerTopicProof, witness.prevLedgerTopicState)
  [objR, consR, resDefR, supplyR, allowR, nftR, outboxR] := witness.prevLedgerTopicState

  // 2. Verify declaredClosure CAS nodes (CRL program ASTs & declared content)
  closureStore := hydrateVerifiedCasNodes(witness.declaredClosure) // fails closed with CAS_HASH_MISMATCH

  // 3. Verify authority subroot openings against authenticated verifiedBatchContext.authorityCut.authorityRoot
  assert hashDomain('domainHeader', encodeLedgerCbor(witness.authorityOpening.authorityDomainHeader))
           == verifiedBatchContext.authorityCut.authorityRoot      // ERR_AUTHORITY_ROOT_MISMATCH
  authKeysRoot        := verifySubrootOpening(witness.authorityOpening.authorityDomainHeader,
                                              witness.authorityOpening.keysRootProof, 'authority/keys/v1')
  authRolesRoot       := verifyOptionalSubrootOpening(..., 'authority/roles/v1')
  authRevocationsRoot := verifyOptionalSubrootOpening(..., 'authority/revocations/v1')

  // 4. Hydrate ephemeral WitnessCasStore per mutated table (every node verified by computeCasHashPure)
  //    Any missing hash during lookup or mutateProllyTree throws WITNESS_INCOMPLETE (NEVER returns null!).
  witnessStores := hydrateAllSpines(witness.prevDomainHeader, witness.prevLedgerTopicState,
                                    witness.prevHeadsDetail, witness.spines, params)

  // 5. DERIVE THE COMPLETE REQUIRED READ SET from verifiedFact + authenticated pre-state + program semantics
  //    (NEVER merely loop over whatever proofs the witness chose to supply!
  //     ANY missing required proof -> WITNESS_INCOMPLETE; an absent proof is NEVER an absence proof!)
  //
  //    5a. Signer keys: for EVERY principalId in verifiedFact.intent.body.requiredSigners (and author):
  //        require valid ProllyInclusionProof under authKeysRoot with expectedKey = principalId
  //        and assert SHA-256("chronolog/principal/v1" || pubKey) == principalId.
  //    5b. Command idempotency: if intent.body.commandId != null, derive requestKey and require
  //        proven inclusion OR proven absence in prevDomainHeader.requestRoot.
  //    5c. Consumed inputs: for EVERY ref in intent.body.consumedInputs:
  //        - require live object lookup in objects spine (WITNESS_INCOMPLETE if chunk/value missing);
  //        - require proven absence of [ref.objectId, ref.version] in consumed spine.
  //    5d. Read-only refs: for EVERY r in intent.body.readOnlyRefs:
  //        - if kind == 'object': require ProllyInclusionProof (or objects spine entry) with exact
  //          expectedKey = r.objectRef.objectId and matching version;
  //        - if kind == 'certified-export': require binding in verifiedBatchContext.dependencies.
  //    5e. Proposed output identities (FIXING VERSIONED SUCCESSORS — P0.13):
  //        compute txId = SHA-256("chronolog-ledger/tx/v1" || encodeLedgerCbor(intent.body)).
  //        For EVERY (j, out) in intent.body.proposedOutputs:
  //        - if out.identity.kind == 'fresh':
  //            freshId := SHA-256("chronolog-ledger/obj/v1" || txId || uint32be(j))
  //            require PROVEN ABSENCE of freshId in objects spine (else object:id_collision / WITNESS_INCOMPLETE).
  //        - if out.identity.kind == 'successor':
  //            inputIdx := out.identity.inputIndex
  //            assert inputIdx < consumedInputs.length and injective across proposedOutputs
  //            // Predecessor MUST ALREADY EXIST in pre-state objectsRoot and be consumed in step 5c!
  //            // NEVER assert !hasProllyEntry(objects, pred.objectId) for a successor!
  //            assert pred.version < U64_MAX; successorVersion := pred.version + 1n
  //    5f. Resource definitions & supply: for EVERY ResourceId appearing in consumed inputs,
  //        proposed outputs, or resourceDeltas, require ProllyInclusionProof in resourceDefinitionsRoot;
  //        for every mint/burn or capped resource, require supply entry in supply spine/proofs.
  //    5g. Capabilities, roles & revocations: for EVERY exercised CapabilityPayload:
  //        - require ProllyAbsenceProof of cap.revocationAnchor.revocationKey in authRevocationsRoot
  //          (WITNESS_INCOMPLETE if authRevocationsRoot or proof missing — NEVER treat missing as unrevoked!);
  //        - require any role membership proofs referenced by predicates/policy in authRolesRoot.
  //    5h. Required predicates closure: derive RequiredPredicates(S, tx) strictly from authenticated
  //        state/outputs/descriptors (Spec 03 §2.2); require every predicateRef CasRef to be present
  //        and hash-verified in closureStore (WITNESS_INCOMPLETE if missing).
  //    5i. Heads & seals: require topicLastOps[ledgerTopicName], authorLastOps[authorPrincipalId],
  //        and relevant path-seal proofs in sealsRoot.

  stateView := buildVerifiedReadView(witnessStores, verifiedReadOnlyProofs, verifiedAuthorityView, closureStore)

  // 6. Invoke the EXACT SAME Spec 03 §2.2 6-stage semantic transition function as full-state execution
  //    (Stages 1–5: structural/profile/bounds, existence/ordering, signatures/authority/aggregate caps,
  //     Universal Conservation Checker, state-derived CRL predicates via crl-interpreter.wasm + payout allocation)
  outcome := executeAuthoritativeLedgerStep(stateView, verifiedBatchContext, verifiedFact)
  //    - Any missing read during Stages 1–5 raises WITNESS_INCOMPLETE (never converted to Reject!).
  //    - Deterministic Stage 1–5 rejection -> zero LedgerTopicState mutation; fuel accounted accurately.

  // 7. Apply Stage 6 mutations atomically via upstream mutateProllyTree on ephemeral witnessStores
  //    CRITICAL (tree.ts:575–585): coalesce mutations per storageKey BEFORE calling mutateProllyTree!
  //    - Consumed input WITHOUT successor -> single { op: 'delete', key: objectId }
  //    - Consumed input WITH successor    -> single { op: 'put', key: objectId, value: successorBytes }
  //      (NEVER emit delete + put for the same key relying on last-write-wins!)
  //    - Fresh output                     -> single { op: 'put', key: freshId, value: freshBytes }
  //    Any missing chunk during boundary resynchronization throws WITNESS_INCOMPLETE.
  nextLedgerTopicState := applyCoalescedLedgerMutations(witnessStores, witness.prevLedgerTopicState, outcome.ledgerDelta)
  nextDomainHeader     := applyDomainHeaderMutations(witnessStores, witness.prevDomainHeader,
                                                     nextLedgerTopicState, outcome.domainDelta)

  // 8. Recompute canonical ExecutionFrontier & assert optional sanity root
  nextDomainStateRoot := hashDomain('domainHeader', encodeLedgerCbor(nextDomainHeader))
  if witness.expectedNextDomainStateRoot != null:
    assert nextDomainStateRoot == witness.expectedNextDomainStateRoot // ERR_NEXT_ROOT_MISMATCH

  return Ok({
    nextDomainStateRoot,
    nextStatementFuelUsed: trustedPreState.statementFuelUsed + outcome.fuelUsed,
    outcomeStatus: outcome.status,
    emittedOutboxIds: outcome.outboxIds
  })
```

---

### 3.4 Actual Measured Witness Baseline & Phase 3 Optimization Targets (`P0.14`, `§4.6`)

Earlier extrapolated estimates (31.6 KiB at 100k objects and a claimed `≤ 48 KiB` current baseline) were **invalidated by direct execution** against upstream `@chronolog/prolly` during Pass-2 review. This specification replaces those extrapolations with the actual measured probe results.

#### Executable Probe Results Against Upstream `@chronolog/prolly` (Node 22.22.1)

Measured directly against upstream `buildProllyTree`, `getProllyEntry`, `proveInclusion`, `proveAbsence`, `encodeProllyProof`, `mutateProllyTree`, `computeCasHashPure`, and `encodeKernelCbor` (`PROLLY_CHUNKER_COMPACT` `{ targetSize: 16, minSize: 4, maxSize: 64 }`, synthetic dataset of `100,000` objects with ~200 B values, `100,000` consumed markers, `10,000` author heads, `100` independent 2-in / 2-out mutation trials):

* **Replay correctness:** **300 / 300** partial-store replays reproduced the exact post-state Prolly roots, validating the feasibility of the Layer B mutation-spine mechanism.
* **Layer A read proofs (compact):**
  * Median object inclusion proof (`100k` objects): **1,222 B**
  * Median absence proof (`100k` entries): **1,760 B**
* **Layer B encoded mutation spines (`[hash, bytes, links]` format — EXCLUDING authority proofs, signatures, resource definitions, topic heads, and outer witness framing):**

| Encoded Mutation Spine (`COMPACT` 16/4/64, 100 Trials) | Minimum | Median | p95 | Maximum |
|---|---:|---:|---:|---:|
| Objects (`100,000` entries, 2-in / 2-out) | 32,483 B | 50,291 B | 62,310 B | 70,128 B |
| Consumed markers (`100,000` entries, 2 inserts) | 13,446 B | 21,920 B | 30,412 B | 36,366 B |
| Author heads (`10,000` entries, 1 update) | 4,737 B | 9,980 B | 17,344 B | 18,168 B |
| **Combined mutation spines per trial** | **63,466 B** | **82,304 B** | **101,224 B** | **106,376 B** |

**Key findings from the real measurement:**
1. **All 100 unoptimized combined trials exceeded 48 KiB** even before adding authority proofs (~2.5–3 KiB including the 1,952 B ML-DSA-65 pubkey), signatures, resource definitions, topic heads, and witness framing.
2. **Root cause of the gap:** Shipping explicit `[hash, bytes, links]` arrays duplicates every child chunk hash inside `links` in addition to the chunk's own CBOR payload, and multi-key mutations exhibit substantial chunk-count variance around chunk boundaries.
3. **66-author cliff eliminated:** Author-head read proofs remain ~1.0–1.2 KiB and author-head mutation spines have a median of **9,980 B** at `10,000` authors (versus ~19.9 MB inline under legacy `chronolog-exec/v4`).

#### Phase 3 Optimization Target (`≤ 48 KiB` Goal — Not a Claimed Current Baseline)

**`48 KiB` for a complete 2-in/2-out `TransitionWitness` at 100k objects / 10k authors is retained explicitly as a Phase 3 optimization target**, to be validated by benchmarked experiments comparing:

1. **Deterministic link reconstruction:** Omit explicit `links` arrays in `ProllySpineWitness.casNodes` and reconstruct CAS links deterministically from canonical chunk bytes (`ProllyBranchNode` child hashes, `ProllyLeafNode` value hashes, and typed `['cas', bstr(32)]` value envelopes) on the verifier.
2. **Cross-spine & cross-proof node deduplication:** Deduplicate shared CAS nodes and shared Merkle path prefixes across read proofs and spines within a witness (and across facts inside a batch witness).
3. **Compressed branch descriptors:** Compact CBOR tuple encoding for branch/leaf entries (removing repeated map keys and redundant metadata).
4. **Chunker profile sweeps:** Benchmark `targetSize ∈ {8, 12, 16, 24, 32}` and `(minSize, maxSize)` ratios across both single-transaction and multi-transaction batch witnesses.
5. **Worst-case & over-budget handling:** Measure adversarial forced-`minSize`/`maxSize`-run distributions and pin an explicit `DomainParams.maxWitnessBytes` cap (e.g., `128 KiB` initial hard transport cap before optimization, tightening if Phase 3 experiments meet `≤ 48 KiB` p95).

---

## 4. Checkpoint Continuation (`chronolog-checkpoint/v3`) & Structured Prolly Faults (`P0.5`, `P0.13`)

### 4.1 Imported Canonical `chronolog-checkpoint/v3` & Sparse Continuation (`P0.5`)

Chronolog's firm invariant holds unchanged: **readers start from verified checkpoints (`installCheckpoints`) and fold only the tail (`O(tail)` cost); replaying from genesis is strictly opt-in (`checkpoints.trust = 'none'`, Paranoid logs).**

Spec 05 does **not** redefine `chronolog-checkpoint/v3` (`P0.5`). All domains — including resource-ledger domains — use the **sole canonical `CheckpointHeaderV3` and `CheckpointHeadsDetail` schemas owned by [Spec 02 §5.3](02-TEMPORAL-SEMANTICS.md)** (encoded via `encodeLedgerCbor`):

* `header.domainHeader` carries the full 9-root `DomainHeader`, whose hash equals `header.executionFrontier.domainStateRoot`.
* `header.headsDetail` exposes `{ topicLastOpsRoot, authorLastOpsRoot }` directly for immediate lazy hydration.
* For ledger domains, `header.domainHeader.topicsRoot` opens the ledger topic's 7-root `LedgerTopicState` (`objectsRoot`, `consumedRoot`, `resourceDefinitionsRoot`, `supplyRoot`, `allowancesRoot`, `mintedNftsRoot`, `outboxRoot`).
* **Header size remains O(1) (~0.5–1.5 KiB)** regardless of whether the domain holds 100 or 1,000,000 objects and 100,000 authors.
* **Honest trust & availability classification ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md), [Spec 02 §5.3](02-TEMPORAL-SEMANTICS.md)):** Installing an owner/admin-signed checkpoint classifies execution as `checkpoint-trusted` (never silently promoted to `local-replay`, `committee-attested`, or `validity-proven`), and a sparse checkpoint that leaves deeper Prolly subtrees external for on-demand hydration classifies availability as `continuation-complete` (never `history-complete`).

#### Sparse Continuation Under Inline Payload Budgets

A ledger domain with `100,000` objects holds tens of MiB of Prolly nodes and object blobs, exceeding `MAX_PUBLIC_CHECKPOINT_INLINE_BYTES` (4 MiB) and `PAYLOAD_BUDGET` (2 MiB). Under `chronolog-checkpoint/v3`, checkpoint construction bundles `DomainHeader`, `LedgerTopicState`, `DomainParams`, `ProllyRootHeader`s, top branch chunks, and pinned program descriptors inside `header.nodes`, while leaving deeper Prolly subtrees external for lazy CAS fetch. Cold readers boot immediately from the verified `v3` base and hydrate only the Prolly chunks touched by tail facts or queries.

---

### 4.2 Structured `ProllyMissingNodeError` → `FoldInterruptedError` (`CR-3`, `P0.13`)

#### Confirmed Upstream Gap

Today, [C/packages/prolly/src/tree.ts:183–186,266–269,396–407](file:///home/werg/chronolog/packages/prolly/src/tree.ts#L183-L186) throws untyped plain `Error` strings:

```text
PROLLY_NODE_MISSING: <hash>
PROLLY_VALUE_MISSING: <hash>
```

Meanwhile, `DomainFoldEngine` at [C/packages/kernel/src/domain-fold.ts:320–329](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L320-L329) recognizes structured errors carrying an explicit `code` and `hash`. Without a typed error class and adapter, missing Prolly chunks degenerate into generic `host-fault` interruptions and lose the exact missing CAS hash needed to drive targeted replication!

#### Normative `CR-3` Fix

1. **Structured `ProllyMissingNodeError` in `@chronolog/prolly`:** Replace every raw `PROLLY_NODE_MISSING` / `PROLLY_VALUE_MISSING` throw in `packages/prolly/src/tree.ts` with:
   ```ts
   export class ProllyMissingNodeError extends Error {
     readonly code: 'PROLLY_NODE_MISSING' | 'PROLLY_VALUE_MISSING'
     readonly hash: string           // canonical CAS hash (cas:sha256-<64-hex>)
     readonly kind: 'node' | 'value'
     constructor(kind: 'node' | 'value', hash: string) {
       const code = kind === 'node' ? 'PROLLY_NODE_MISSING' : 'PROLLY_VALUE_MISSING'
       super(`${code}: ${hash}`)
       this.name = 'ProllyMissingNodeError'
       this.code = code
       this.hash = hash
       this.kind = kind
     }
   }
   ```
2. **Deterministic translation in `DomainFoldEngine` (preserving `BatchInterruptionCursor`, [Spec 02 §5.4](02-TEMPORAL-SEMANTICS.md)):**
   ```text
   CAS lookup miss inside @chronolog/prolly (getProllyRootInfo / getProllyEntry / mutateProllyTree)
      │  throws ProllyMissingNodeError({ code, hash, kind })
      ▼
   DomainFoldEngine interruption boundary (domain-fold.ts:320–329)
      ├─ Translates deterministically into:
      │    FoldInterruptedError({
      │      reason: 'missing-content',
      │      missing: [err.hash],
      │      cursor: BatchInterruptionCursor   // statementHash, batchOffset, remainingStatementFuel,
      │                                        // authorityCut, preFactExecutionFrontier (Spec 02 §5.4)
      │    })
      ├─ Rolls back ALL uncommitted mutations for the interrupted fact at `batchOffset`
      ├─ NEVER records a deterministic rejection or advances `settledHeight`
      └─ Enqueues `err.hash` on the session's verified CAS fetch queue
      ▼
   Sync layer fetches missing CAS node (verified via computeCasHashPure)
      ▼
   DomainFoldEngine.resumeBatch(batch, err.cursor)
      └─ Converges to bit-identical DomainHeader, ExecutionFrontier, and statementFuelUsed
   ```

**Why this invariant is load-bearing:** A missing Prolly chunk MUST NEVER return `null` ("absent") or convert into an application rejection. Otherwise a sparse replica could treat a consumed `(objectId, version)` as unspent (false double-spend acceptance) or reject a valid transfer that a full replica accepted.

---

### 4.3 Safe Checkpoint Cutover & Pruning Rules (`P0.5`)

Live upstream currently uses `LOG_CHECKPOINT_FORMAT = 'chronolog-notary-checkpoint/v1'` ([log-session-checkpoint-format.ts:11,41–69](file:///home/werg/chronolog/packages/peer-session/src/log-session-checkpoint-format.ts#L11-L69), JSON-via-`encodeLogWire` wrapped in CBOR)—not `chronolog-checkpoint/v2`—and [log-service-runtime.ts:775–799](file:///home/werg/chronolog/packages/peer-session/src/log-service-runtime.ts#L775-L799) explicitly permits pruning historical arrival-ordered fact bodies. Furthermore, changing `'authored-crdt'` tie-breaking from `(time, factId)` to `(time, principalId, factId)` changes genesis identity ([log-session-genesis.ts:54–57](file:///home/werg/chronolog/packages/peer-session/src/log-session-genesis.ts#L54-L57)).

Accordingly, **unconditional automatic fallback to genesis replay is NOT guaranteed and MUST NOT be promised**. Cutover from `chronolog-notary-checkpoint/v1` to `chronolog-checkpoint/v3` obeys [Spec 02 §5.3](02-TEMPORAL-SEMANTICS.md):

1. **Pre-launch genesis reseed:** Disposable pre-launch dev/test histories reseed cleanly under the new versioned genesis and emit `chronolog-checkpoint/v3` from genesis.
2. **Explicit certified migration from complete history:** Any pre-launch log that must be retained undergoes an explicit migration over complete, unpruned history to publish a certified `chronolog-checkpoint/v3` base (or migrated genesis) *before* retiring `v1` readers.
3. **Fail closed with `HISTORY_UNAVAILABLE`:** If a `v3` reader opens a pruned log carrying only an unrecognized `v1` base (or no base) and cannot obtain an acceptable `chronolog-checkpoint/v3` base or complete unpruned history, it MUST fail closed with **`HISTORY_UNAVAILABLE`**—never silently drop state and pretend genesis replay can proceed.

---

## 5. Formal Properties, Phase Alignment & Acceptance Gates (`P0.5`, `P0.14`, `§4.6`, `§5`)

### 5.1 Formal Properties (Lean 4 & Property-Test Obligations)

| # | Property | Formal Statement | Verification Mechanism | Target Phase ([Spec 06 §4](06-COMPOSITION-AND-MINIMAL-CORE.md)) |
| :--- | :--- | :--- | :--- | :---: |
| **P1** | **Prolly History Independence** | For any two finite mutation sequences $M_1, M_2$ yielding the same logical map $S$, `buildRoot(M_1) === buildRoot(M_2)` bit-for-bit across all peers and Tier-1 runtimes. | Lean 4 theorem over `chunkItems` + `fast-check` random permutation suite. | **Phase 0–1** |
| **P2** | **Domain Commitment Isolation (`CR-2`)** | Applying any batch targeting domain $A$ leaves `domainStateRoot(B)` bit-identical for every sibling domain $B \neq A$. | Multi-domain `LogSession` isolation tests (`TS-05`). | **Phase 1–2** |
| **P3** | **Read-Proof Soundness & Completeness** | (a) `verifyProllyProof(R, proveInclusion(S, k), opts)` succeeds iff $k \in S$ with exact value and matching `valueLinkMode`; (b) `verifyProllyProof(R, proveAbsence(S, k), opts)` succeeds iff $k \notin S$; (c) under SHA-256 collision resistance, no PPT adversary can produce conflicting proofs for the same `(R, domain, k)`. | Upstream `@chronolog/prolly` proof tests + typed `['cas', bstr(32)]` envelope round-trip & adversarial tamper fuzzing. | **Phase 1 / PR-A1** |
| **P4** | **Stateless-vs-Full Equivalence (`verifyStep`)** | For every valid `(trustedPreState, verifiedBatchContext, verifiedFact)` and full pre-state $S$ matching `trustedPreState.domainStateRoot`: `verifyStep(trustedPreState, ctx, fact, genWitness(S, ctx, fact))` returns the bit-identical `(nextDomainStateRoot, nextStatementFuelUsed, outcomeStatus, emittedOutboxIds)` as full-state `DomainFoldEngine` (covering fresh outputs, versioned successors, revocations, fuel exhaustion, and Stage 1–5 rejections). | `fast-check` differential suite (≥10,000 randomized transitions including splits, merges, forced-`maxSize` runs, successors, and double-spends). | **Phase 3** |
| **P5** | **Device-Fault & Mid-Batch Resume Invariance** | Evicting any subset of CAS/Prolly nodes throws `ProllyMissingNodeError` → `FoldInterruptedError({ reason: 'missing-content', missing, cursor: BatchInterruptionCursor })` with zero committed mutation for the interrupted fact; hydrating those nodes and calling `resumeBatch` yields bit-identical `DomainHeader`, `ExecutionFrontier`, and `statementFuelUsed`. | Fault-injection suite (`TS-10`, Phase 0 golden vectors #14–#15). | **Phase 0–2 (`PR-A1`/`PR-A3`)** |
| **P6** | **Exact Plaintext-Non-Disclosure Bound** | In `hash-keyed` mode, no untouched key plaintext or untouched value plaintext outside `readKeys ∪ mutatedKeys` appears in serialized Layer A `ProllyProof`s or Layer B `ProllySpineWitness`es. *(Acknowledging §2.4's explicit disclosure of cardinalities, chunk structure, key hashes, value hashes, cross-proof equality, and offline-guessable low-entropy keys.)* | Canary-string / high-entropy-plaintext leakage audit test on serialized witnesses. | **Phase 3** |

---

### 5.2 Acceptance Benchmarks & Phase-Aligned Cross-Runtime Gates

All gates align strictly to **[Spec 06's authoritative Phase 0–7 roadmap](06-COMPOSITION-AND-MINIMAL-CORE.md)** (stateless witness qualification is **Phase 3**, not Phase 1) and must produce bit-identical roots and proof hashes across **Node.js**, **Chromium**, and **Cloudflare Workers (`workerd`)**:

| Gate | Target Phase | Workload / Dataset | Hard Acceptance Criterion |
| :--- | :---: | :--- | :--- |
| **G1 — 66-Author Cliff Elimination** | **Phase 2 (`PR-A1`/`PR-A3`)** | `10,000` distinct 32-byte `principalId` authors in `authorLastOpsRoot` (`chronolog-checkpoint/v3`) | `CheckpointHeaderV3` size **≤ 1.5 KiB** (down from ~19.9 MB); single `authorLastOps` read proof **≤ 1.5 KiB**; verify **< 1.0 ms**. |
| **G2 — Large-State Read Proofs & Typed Value Envelopes** | **Phase 1–2 (`PR-A1`)** | `100,000` active `VersionedObject`s + `100,000` `ConsumedMarker`s with typed `['cas', bstr(32)]` `predicateRef`s | Median inclusion proof **≤ 1.5 KiB** (measured: `1,222 B`); median absence proof **≤ 2.0 KiB** (measured: `1,760 B`); **100%** of `CasRef` links preserved across `buildProllyTree`, `mutateProllyTree`, `verifyProllyProof`, and GC closure; verify **< 1.0 ms** on Node, Chromium, and `workerd`. |
| **G3 — Stateless Witness Budgets & Optimization Qualification** | **Phase 3** | 2-in / 2-out transfer at `100,000` active objects + `100,000` consumed markers + `10,000` authors, plus adversarial forced-`minSize`/`maxSize` boundary-propagation runs | • **Measured unoptimized baseline (Node 22.22.1):** `82.3 KiB` median / `101.2 KiB` p95 for mutation spines alone (`COMPACT` 16/4/64).<br>• **Phase 3 optimization target:** complete `TransitionWitness` (including authority proofs, signatures, resource defs, and framing) **≤ 48 KiB median / ≤ 64 KiB p95** after link reconstruction, node deduplication, descriptor compression, and chunker tuning.<br>• **Hard enforcement:** deterministic `WITNESS_BUDGET_EXCEEDED` above `DomainParams.maxWitnessBytes`; stateless `verifyStep` + root recomputation **≤ 10 ms** on Node, Chromium, and `workerd`. |
| **G4 — Cold-Boot Checkpoint Continuation & Honest Signature Counters (`P0.5`)** | **Phase 2 (`PR-A3`)** | `10,000` historical settled facts + `50` tail facts (`chronolog-checkpoint/v3`), plus pruned-history test | Separate counters reported and gated (matching [`log-checkpoint.test.ts:369–370`](file:///home/werg/chronolog/packages/peer-session/src/log-checkpoint.test.ts#L369-L370) `<= 2 * tail + 20`):<br>• `authorSignatureVerifications`: **50** (`O(tailFacts)`)<br>• `receiptOrCommitteeQcVerifications`: **50** on notary logs (`O(tailFacts)`) or `O(tailBatches * quorumSigners)` on committee logs<br>• `checkpointClaimVerifications`: **O(1)**<br>• `authorityCutVerifications`: **O(distinct linked authority cuts)**<br>• Bit-identical `ExecutionFrontier` vs. `checkpoints.trust = 'none'` genesis replay; pruned log without valid `v3` base fails closed with **`HISTORY_UNAVAILABLE`**. |
| **G5 — Differential Equivalence & Versioned Successors** | **Phase 3** | `fast-check` ≥10,000 randomized transition sequences (splits, merges, forced-`maxSize` runs, empty→non-empty→empty, fresh outputs, versioned shared-object successors, revocations, double-spends, and random CAS eviction) | **0** divergences between full-state `DomainFoldEngine` and stateless `verifyStep`; **0** byte differences across Node, Chromium, and `workerd`; **100%** versioned successor continuity without relying on `tree.ts:575–585` mutation order. |
| **G6 — Witness-Completeness Fail-Closed** | **Phase 3** | Adversarial witness tampering: drop any single CAS node, omit any required read/revocation/authority proof, omit an adjacent merge chunk, swap a `valueHash`, supply an absent proof where absence proof is required, or mutate `effectiveTimeMs` / `authorityRoot` | **100%** fail-closed rejection (`WITNESS_INCOMPLETE`, `CAS_HASH_MISMATCH`, `ERR_AUTHORITY_ROOT_MISMATCH`, or `ERR_PRESTATE_HEADER_MISMATCH`); **0** false acceptances or silent absence assumptions. |
