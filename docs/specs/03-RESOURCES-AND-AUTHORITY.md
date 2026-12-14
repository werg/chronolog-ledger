# 03 — Resources and Authority

**Status:** Active Foundational Specification (Working Draft — Pass 2, addressing all P0/P1/P2 findings from [2026-12-13-gpt-astra-6.3-review-pass2.md](../reviews/2026-12-13-gpt-astra-6.3-review-pass2.md); no wire tags are frozen prior to Phase 0 Lean 4 + TypeScript golden conformance vectors)  
**Central Question:** *What constitutes ownership, exclusive consumption, conservation, bounded authority, sound escrow settlement, incremental offline allowance reconciliation, and economic forks?*  
**Sole Canonical Owner Of (per [Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):** `ResourceId`, `ResourceDescriptor`, `ObjectRef`, `OwnershipGuard`, `VersionedObject`, `LedgerTopicState`, `OutboxRecord`, `IntentBody`, `ProposedIdentity`, `ProposedObject`, `TransitionIntent`, `EscrowDatum`, `EscrowRedeemer`, `SettledAllowanceState`, `AllowanceSpendBody`, `AllowanceEquivocationProof`, Universal Conservation Checker, and the 6-stage authoritative execution pipeline. All other specifications (`01`, `02`, `04`, `05`, `06`) MUST import these schemas rather than redefining them.

---

## 1. Resource-Oriented Hybrid Object Model (Path B Core)

### 1.1 Why Versioned Capability Objects Fit Chronolog Better Than Account-Nonce Ledgers

Global account-nonce ledgers assume a single total transaction order over a shared mutable balance map. That assumption conflicts directly with Chronolog's core strengths: local-first offline authoring, domain-isolated commitments (`CR-2`), replayable authenticated input cuts, and selective consensus (`CR-4`).

A **hybrid versioned capability-object / extended-UTXO model** aligns natively with Chronolog:

| Property | Global Account-Nonce Ledger | Pure UTXO | Hybrid Versioned Capability Objects (Path B) |
| :--- | :--- | :--- | :--- |
| **Linearity & conservation** | Runtime balance-map invariant across global state | Structural (single-use outputs) | **Structural AND kernel-enforced** across both linear UTXOs and versioned objects |
| **Offline preparation** | Fragile (account nonces serialize unrelated intents) | Natural (spend disjoint UTXOs) | **Natural** (disjoint owned objects & carved `EscrowAllowance`s prepare offline in parallel) |
| **Transaction dependencies** | Implicit (discovered only during sequential execution) | Explicit input references | **Explicit** (`consumedInputs` + `readOnlyRefs` form a static dependency graph) |
| **Stateless witnesses** | Requires opening large global account & nonce tables | Compact per-UTXO proofs | **Compact `@chronolog/prolly` proofs** over exact consumed/read keys (`CR-3`, Spec `05`) |
| **Execution lane (Phases 0–4 vs. future)** | Forces total global order on unrelated transfers | Contention on shared state | **Both `owned` and `shared` objects execute on `'settled-sequence'` in Phases 0–4** (`P0.9`); `'causal-object'` ownership certification is explicitly deferred to a dedicated future protocol qualification gate (§3.1) |
| **Formal verification** | Must reason over global mutable state & reentrancy | Clean local predicates | **State-derived pure predicates + kernel-enforced conservation & payout allocation**, zero mutable call trees |
| **Chronolog integration** | Requires synthetic global `$assets` partition (conflicts with `CR-2`) | Signed consumption facts | **Signed object transitions committed inside `DomainHeader.topicsRoot` as `LedgerTopicState` (`CR-2`)** |

**Domain Ownership Invariant (`CR-2`):** Every resource object belongs to exactly one execution and commitment domain `(logId, domainId)` committed inside that domain's `@chronolog/prolly` authenticated tree (`LedgerTopicState` nested under Spec 02's `DomainHeader.topicsRoot`). There is no ambient global `$assets` table cutting across consensus scopes. Cross-domain or cross-log value movement occurs exclusively through explicit `CertifiedExport` statements (Spec `06`) or bounded `EscrowAllowance` delegation (§3.2).

---

### 1.2 Phase 0–1 Profile Scope, Strict Ledger CBOR & Canonical Identifiers (`P0.2`, `P0.8`)

All canonical ledger structures in this specification use the closed **Strict Ledger CBOR** profile (`encodeLedgerCbor` / `decodeLedgerCbor`, [Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)) and the **Normative Hash Preimage Registry** ([Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)):

* **RFC 8949 Deterministic CBOR:** Definite lengths only, shortest integer encodings, unique sorted map keys, canonical round-trip equality check on decode, max depth `32`, zero floating-point types (`f16`/`f32`/`f64` or tagged floats rejected).
* **Universal `U256` fungible representation (`P0.8`):** Every fungible resource quantity across Specs `03`, `04`, `05`, and `06` is an exact unsigned 256-bit integer **`U256`**, encoded canonically as **`bstr(32)` unsigned big-endian** (no leading-zero stripping; exact 32 bytes everywhere). Every `U64` is decoded strictly as exact `bigint` (`0 .. 2^64 - 1`).
* **Binary primitives:** `PrincipalId`, `ObjectId`, `ResourceId`, `txId`, and digests are `bstr(32)`. ML-DSA-65 public keys are `bstr(1952)`; signatures are `bstr(3309)`. `CasRef` is the explicitly typed 2-element CBOR array `['cas', bstr(32)]` (rendered as `cas:sha256-<64-hex>` at JS/JSON boundaries for deterministic `@chronolog/prolly` link extraction per Spec `05`). Canonical empty `@chronolog/prolly` root is CBOR `null` (0 entries; never an empty byte string).
* **Length-prefixed UTF-8 helper:** `encodeUtf8LenPrefixed(s) = uint32be(utf8ByteLen(s)) || utf8(s)`.

#### Explicit Phase 0–1 vs. Deferred Feature Profile (`P0.8`)

To keep Phase 0–1 formally verifiable and bit-identical across Lean 4, TypeScript, and `crl-interpreter.wasm` without sacrificing forward-compatible schema layout:

| Feature | Phase 0–1 Status | Canonical Commitment / Runtime Rule |
| :--- | :--- | :--- |
| **Fungible `U256` resources** | **Active** | Strictly positive `U256` (`>= 1`); zero-amount entries reject (`conservation:zero_dust`). |
| **`OwnershipGuard` (4 canonical variants)** | **Active** | `immutable`, `ownedByPrincipal`, `ownedByPredicate`, `sharedByPredicate` (§1.4). |
| **Ordered execution (`'settled-sequence'`)** | **Active** | Applies to **both** owned and shared objects throughout Phases 0–4 (§3.1). |
| **Canonical `escrow_v1` restricted profile** | **Active** | Single-escrow shape + unencumbered payout + durable `OutboxRecord` (§2.4). |
| **Single-level capabilities (`MintCap`/`BurnCap`/`SpendCap`/`ReleaseCap`)** | **Active** | Aggregate per-tx `U256` accounting; `delegationDepth = 0` (§1.5). |
| **Durable authenticated `outboxRoot`** | **Active** | Kernel-derived `OutboxRecord` committed in `LedgerTopicState` (§1.3). |
| **Non-fungible tokens (`kind: 'non-fungible'`)** | **Deferred past Phase 0–1** | `LedgerTopicState.mintedNftsRoot = null`. Any NFT descriptor/entry/delta deterministically rejects (`resource:nft_deferred`). |
| **Generalized `DelegateCap`** | **Deferred past Phase 0–1** | Any `DelegateCap` or `delegationDepth > 0` deterministically rejects (`capability:delegation_deferred`) until the formal scope-attenuation lattice is proven. |
| **`SettledAllowanceState` (offline allowances)** | **Deferred to Phase 2+** | `LedgerTopicState.allowancesRoot = null` in Phase 0–1; active in Phase 2+ (§3.2). |
| **Allowance bond underwriting** | **Deferred** | Excluded from initial implementation (`allowance:bond_deferred`; §3.3). |
| **`'causal-object'` ownership certification** | **Deferred past Phase 4** | Reserved type only; requires 8-point distributed qualification gate (§3.1). |

> **Fail-Closed Projection Rule (`P0.8`):** Restricted evaluators (Phase 0–1 kernel and `crl-interpreter.wasm` ABI) MUST deterministically reject any unsupported or deferred object shape (`profile:unsupported_feature`, `resource:nft_deferred`, `capability:delegation_deferred`). They MUST NEVER silently drop, truncate, or erase authority-bearing or resource-bearing fields.

#### Principal Identity (`CR-3`, `P0.4`)
```text
principalId = SHA-256("chronolog/principal/v1" || mldsa65PubKeyBytes[1952])   // bstr(32)
```
Consistent with [Spec 00 `CR-3`](00-CHRONOLOG-REFACTORS.md): full 1,952-byte ML-DSA-65 public keys remain in signed authentication material, `tx.author`, and explicit key-bearing contracts (preserving epoch-scoped pseudonyms on hidden-sender private domains). Compact registers (`authorLastOps`, resource ownership, capability holders, escrow participants) use 32-byte `principalId`s resolved through the scoped `authority` key directory at the transaction's authenticated `authorityCut` (`authorityHeight`, `authorityRoot`).

#### Resource Identity (`ResourceId`, Normative Preimage)
```text
ResourceId = SHA-256(
  "chronolog-ledger/resource/v1"
  || originLogId[32]                         // genesis/branch hash of origin log
  || encodeUtf8LenPrefixed(originDomainId)   // uint32be(len) || utf8(originDomainId)
  || issuerPrincipalId[32]
  || salt[32]                                // issuer-chosen uniqueness salt
)                                            // bstr(32)
```

A `ResourceId` is anchored by an **`immutable` `ResourceDescriptor`** recorded in `LedgerTopicState.resourceDefinitionsRoot`:

```ts
// Working schema (sole owner: Spec 03)
interface ResourceDescriptor {
  resourceId: Bytes32;
  kind: 'fungible' | 'non-fungible';    // Phase 0–1 accepts ONLY 'fungible'; 'non-fungible' rejects (resource:nft_deferred)
  originLogId: Bytes32;
  originDomainId: string;
  issuerPrincipalId: Bytes32;
  salt: Bytes32;
  displayDecimals: number;              // u8 UI display hint only; kernel operates on atomic U256 integers
  supplyPolicy: 'fixed-genesis' | 'capability-controlled' | 'capped';
  maxSupply: U256 | null;               // Required non-null when supplyPolicy === 'capped'; null otherwise
  policyPredicateRef: CasRef | null;    // Optional CRL predicate governing mint/burn deltas for this resource
  metadataDigest: Bytes32;              // CAS digest of off-kernel display/legal metadata
}
```

* **Fungible units (active Phase 0–1):** Strictly positive `U256` (`amount >= 1`). Any zero-valued resource entry rejects deterministically (`conservation:zero_dust`).
* **Non-fungible token IDs (deferred past Phase 0–1):** Reserved canonical derivation for future activation:
  ```text
  TokenId = SHA-256("chronolog-ledger/nft/v1" || resourceId[32] || mintTxId[32] || uint32be(mintOrdinal))
  ```
  with historical uniqueness tracked in `LedgerTopicState.mintedNftsRoot` (canonical `null` in Phase 0–1).

#### Object Identity & Version (`ObjectId`, `ObjectVersion`)
Every live object in a domain is uniquely addressed by `ObjectRef = { objectId: Bytes32, version: u64 }`:

1. **Fresh UTXO Form (`ProposedIdentity = { kind: 'fresh' }`):**
   * Derived strictly *after* `txId` is computed from the unsigned `IntentBody` (§2.1 — zero circularity):
     ```text
     objectId = SHA-256("chronolog-ledger/obj/v1" || txId[32] || uint32be(outputIndex))   // bstr(32)
     version  = 0n
     ```
   * Consuming `(objectId, 0n)` permanently records it in `consumedRoot` and retires it.
2. **Versioned Successor Form (`ProposedIdentity = { kind: 'successor', inputIndex: u32 }`):**
   * Retains `objectId = consumedInputs[inputIndex].objectId` and strictly increments `version = consumedInputs[inputIndex].version + 1n` (checked `u64`; overflow at `2^64 - 1` rejects with `object:version_overflow`).
   * At most one proposed output in a transaction may name a given `inputIndex` (injective successor continuity).

Both forms obey one uniform consumption invariant: **no `(objectId, version)` pair may ever be consumed more than once in any valid domain history.**

---

### 1.3 `LedgerTopicState` & Durable `OutboxRecord` (`P0.1`, `P0.17`)

Consistent with [Spec 00 §2.1–2.2](00-CHRONOLOG-REFACTORS.md) and [Spec 02 §2.2](02-TEMPORAL-SEMANTICS.md), a ledger domain does **not** replace `DomainHeader`; instead, its typed ledger state is committed as **`LedgerTopicState`** under `DomainHeader.topicsRoot` (alongside `prefixBindingsRoot`, `headsRoot`, `sealsRoot`, `requestRoot`, and `receiptsRoot`):

```ts
type ProllyRoot = Bytes32 | null; // null = canonical empty @chronolog/prolly tree (0 entries)

// Canonical 7-element Strict Ledger CBOR array (sole owner: Spec 03; table layouts in Spec 05)
type LedgerTopicState = [
  objectsRoot: ProllyRoot,             // live VersionedObjects keyed by objectId
  consumedRoot: ProllyRoot,            // consumed (objectId, version) tombstones
  resourceDefinitionsRoot: ProllyRoot, // immutable ResourceDescriptors keyed by resourceId
  supplyRoot: ProllyRoot,              // per-ResourceId U256 circulating supply & cap state
  allowancesRoot: ProllyRoot,          // SettledAllowanceState records (null in Phase 0–1)
  mintedNftsRoot: ProllyRoot,          // minted (resourceId, tokenId) registry (null in Phase 0–1)
  outboxRoot: ProllyRoot,              // durable authenticated OutboxRecord entries (P0.17)
];
```

**Canonical Commitment Digest (registered in [Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)):**
```text
ledgerTopicDigest = hashDomain('ledgerTopic', encodeLedgerCbor(ledgerTopicState))
// hashDomain('ledgerTopic', ...) frames with tag 'chronolog-ledger/topic-state/v1'
```

#### Durable Authenticated `OutboxRecord` (Closing `P0.17`)

An in-memory `DomainEffect` array is lost across checkpoint export/import, and local dispatch flags MUST NEVER affect consensus validity (`P0.17`). Whenever an accepted transition produces an economic effect (such as an `escrow_v1` `Release` or `Refund` payout), Stage 6 atomically inserts a deterministic, kernel-derived **`OutboxRecord`** into `LedgerTopicState.outboxRoot`:

```ts
interface OutboxRecord {
  effectId: Bytes32;             // SHA-256("chronolog-ledger/effect/v1" || txId[32] || uint32be(effectIndex))
  txId: Bytes32;
  logId: Bytes32;
  domainId: string;
  settledHeight: u64;
  batchIndex: number;            // u32 position inside settled batch
  effectiveTimeMs: u64;          // Committed batch effectiveTimeMs (never client authorTime)
  effectKind: string;            // e.g., 'escrow.released' | 'escrow.refunded'
  payload: CanonicalCborBytes;   // Deterministic Strict Ledger CBOR effect payload
  payloadDigest: Bytes32;        // SHA-256("chronolog-ledger/effect-payload/v1" || payload)
}
```

* `outboxRoot` is part of `LedgerTopicState`, so it is automatically covered by `domainStateRoot`, checkpoints (`chronolog-checkpoint/v3`), stateless witnesses (Spec `05`), and offline verification (Spec `06`).
* Local delivery cursors and retry state live strictly outside `LedgerTopicState` and `ExecutionFrontier` (`C/packages/peer-session/src/effect-delivery.ts`).

---

### 1.4 Unified `OwnershipGuard` & `VersionedObject` (`P0.7`, `P0.8`)

To eliminate dual-authority ambiguity and guarantee that ordinary beneficiary payouts are genuinely unencumbered (`P0.6`, `P0.7`), every `VersionedObject` has **exactly one** canonical `OwnershipGuard` — there is **no** separate top-level `predicateRef` field on `VersionedObject`:

```ts
// Sole canonical ownership guard (no separate top-level predicateRef!)
type OwnershipGuard =
  | { kind: 'immutable' }
  | { kind: 'ownedByPrincipal'; principalId: Bytes32 }
  | {
      kind: 'ownedByPredicate';
      predicateRef: CasRef;       // CAS hash of canonical CRL program (Spec 04)
      paramsDigest: Bytes32;      // Binds immutable predicate configuration
      checkOnInit: boolean;       // If true, predicateRef MUST also accept when this object is created
    }
  | {
      kind: 'sharedByPredicate';
      domainId: string;           // Contested multi-party domain executing in 'settled-sequence'
      predicateRef: CasRef;       // CAS hash of canonical CRL program (Spec 04); checked on BOTH init & consume
      paramsDigest: Bytes32;
    };

interface ResourceEntry {
  resourceId: Bytes32;
  fungibleAmount: U256;           // Strictly > 0 (bstr(32) unsigned big-endian); active in Phase 0–1
  // nonFungibleIds?: Bytes32[]   // Reserved & deferred past Phase 0–1 (rejects with resource:nft_deferred)
}

interface VersionedObject {
  objectId: Bytes32;
  version: u64;
  domainId: string;
  ownership: OwnershipGuard;
  resources: ResourceEntry[];     // Canonically sorted by resourceId, strictly unique resourceId, amount > 0
  datum: CanonicalCborBytes;      // Bounded Strict Ledger CBOR (size <= domain.maxDatumBytes)
  capability: CapabilityPayload | null; // Non-null iff this object carries a bounded Capability (§1.5)
  provenance: {
    originLogId: Bytes32;
    originDomainId: string;
    createdTxId: Bytes32;
  };
}
```

#### Exact Authorization Semantics of Each `OwnershipGuard`

1. **`immutable`** — *Read-only definitions, bilateral agreement records, and immutable receipts.*
   * Created at `version = 0n`, never permitted in `consumedInputs` (`object:immutable_consumed`).
   * Referenced via `readOnlyRefs` with zero mutation.
2. **`ownedByPrincipal(principalId)`** — *Unencumbered, freely spendable value objects and personal capabilities.*
   * Carries **no** predicate whatsoever.
   * Consuming `(objectId, version)` requires **either** `principalId ∈ IntentBody.requiredSigners` (with a valid ML-DSA-65 signature over `sigPayload`) **or** an active, unrevoked `SpendCap` issued by `principalId` covering the spent resource/recipient and exercised within its aggregated quantitative bounds (§1.5).
   * **Unencumbered Payout Guarantee (`P0.6`):** Because `ownedByPrincipal(bob)` has no hidden predicate slot, any output created with `ownership = { kind: 'ownedByPrincipal', principalId: bob }` is guaranteed spendable by Bob's ML-DSA-65 signature alone.
3. **`ownedByPredicate(predicateRef, paramsDigest, checkOnInit)`** — *Predicate-guarded single-party or bilaterally governed objects.*
   * Consuming ALWAYS requires `predicateRef` to return `Accept` in Stage 5.
   * Creating an output with `checkOnInit === true` ALWAYS requires `predicateRef` to return `Accept` in init mode in Stage 5.
4. **`sharedByPredicate(domainId, predicateRef, paramsDigest)`** — *Contested multi-party objects (escrows, registries, pools, supply trackers).*
   * MUST reside in `domainId` under `'settled-sequence'`.
   * Creating an output ALWAYS requires `predicateRef` to return `Accept` in **init** mode; consuming ALWAYS requires `predicateRef` to return `Accept` in **consume** mode.
   * Any authorization by roles or principals (e.g., buyer/seller/arbiter signatures, or `@chronolog/datalog` roles at `authorityCut`) is checked explicitly inside `predicateRef` against the immutable `requiredSigners` and `authorityCut`.

#### Ownership Transition Matrix (Phases 0–4: All Transitions Execute on `'settled-sequence'`)
| Transition | Allowed? | Required Validation |
| :--- | :--- | :--- |
| `ownedByPrincipal` → `ownedByPrincipal` | Yes | Owner ML-DSA-65 signature (or valid `SpendCap`) |
| `ownedByPrincipal` → `immutable` | Yes | Owner auth (irreversible) |
| `ownedByPrincipal` → `ownedByPredicate` / `sharedByPredicate` | Yes | Owner auth + output predicate `Init` check (mandatory for `sharedByPredicate` and `checkOnInit: true`) |
| `ownedByPredicate` / `sharedByPredicate` → any | Conditional | Input predicate `Consume` check + any required output `Init` check + payout allocation (§2.4) |
| `immutable` → *any* | **Forbidden** | Permanently rejected (`object:immutable_consumed`) |

---

### 1.5 `Capability` Objects & Aggregate Quantitative Bounds (`P0.7`, `P0.8`)

Authority in `chronolog-ledger` is explicit, bounded, and object-carried—never an ambient global permission on a caller address.

```ts
// Working schema (Phase 0–1 active kinds; DelegateCap deferred past Phase 0–1)
type CapabilityKind =
  | { kind: 'MintCap'; resourceIds: Bytes32[] }
  | { kind: 'BurnCap'; resourceIds: Bytes32[] }
  | { kind: 'SpendCap'; grantorPrincipalId: Bytes32; resourceIds: Bytes32[]; allowedRecipients: Bytes32[] | null }
  | { kind: 'ReleaseCap'; targetObjectId: Bytes32 | null; boundAgreementDigest: Bytes32 | null };
  // Reserved for Phase 2+ once formal scope-attenuation lattice is proven:
  // | { kind: 'DelegateCap'; ... } -> rejected in Phase 0–1 with capability:delegation_deferred

interface TemporalBound {
  validFromHeight: u64 | null;          // Domain settled height lower bound
  expiresAtHeight: u64 | null;          // Hard domain settled height expiry (inclusive upper bound)
  expiresAtAuthorityHeight: u64 | null; // Authority-domain height expiry
}

interface RevocationAnchor {
  authorityLogId: Bytes32;
  revocationKey: Bytes32;               // Proven absent in authority Datalog relation `revoked_cap(revocationKey)` at authorityCut
  minAuthorityHeight: u64;              // Prevents stale authorityHeight replay to bypass recent revocation
}

interface CapabilityPayload {
  capId: Bytes32;                       // Derived canonically from creating txId + outputIndex (or genesis cap ID)
  spec: CapabilityKind;
  quantitativeCap: {
    remaining: U256;                    // Strictly decremented on each use; cap retires when remaining == 0
    maxPerTx: U256;                     // Per-transaction ceiling (<= remaining at creation; enforced on AGGREGATE tx use)
  } | null;
  temporalBound: TemporalBound;
  revocationAnchor: RevocationAnchor;
  delegationDepth: number;              // u8; MUST be 0 in Phase 0–1 (> 0 rejects with capability:delegation_deferred)
}
```

#### Aggregate Quantitative Bounds Rule (`P0.7`)

Checking `delta.amount <= cap.maxPerTx` on each individual `ResourceDelta` or spend is **unsound** (two deltas of `40` under a cap with `maxPerTx = 50, remaining = 100` would pass individually while spending `80 > 50`). Therefore, Stage 3 & Stage 4 MUST enforce **transaction-wide aggregation per `capId`**:

1. Compute the exact checked `U256` aggregate across **all** uses of `capId` in the transaction:
   $$\text{totalUsedInTx}(\text{capId}) = \sum_{\substack{d \in \text{resourceDeltas} \\ d.\text{authorizingCapRef} \to \text{capId}}} \text{deltaAmount}(d) \;+\; \sum_{\substack{s \in \text{spendUses}(\text{capId})}} s.\text{amount}$$
   (Any overflow rejects with `conservation:u256_overflow`.)
2. If `cap.quantitativeCap !== null` and `totalUsedInTx(capId) > 0`:
   * The capability object **MUST** appear in `consumedInputs` (never merely `readOnlyRefs`), rejecting otherwise with `capability:missing_consumed_cap`.
   * Enforce **both**:
     $$\text{totalUsedInTx}(\text{capId}) \le \text{cap.quantitativeCap.maxPerTx} \quad\land\quad \text{totalUsedInTx}(\text{capId}) \le \text{cap.quantitativeCap.remaining}$$
     Reject violations with `capability:quantitative_exceeded`.
   * Compute `residual = cap.quantitativeCap.remaining - totalUsedInTx(capId)`. If `residual > 0`, at most one successor output may carry the same `capId` with identical `spec`, `temporalBound`, `revocationAnchor`, `maxPerTx <= parent.maxPerTx`, and `remaining <= residual`. If `residual === 0`, no successor carrying `capId` may be emitted (the capability retires).
3. **No Fabrication:** In Phase 0–1, no `TransitionIntent` may mint a brand-new `CapabilityPayload` out of thin air; capabilities exist only from domain genesis or as residual continuations of consumed capabilities. Generalized `DelegateCap` attenuation (`child ⊑ parent`) is explicitly deferred past Phase 0–1 (`capability:delegation_deferred`).

---

## 2. Transaction-Level Composition, Non-Circular Identity & Authoritative Pipeline

### 2.1 Non-Circular `IntentBody` → `txId` → Materialized Outputs (`P0.7`)

Hashing `proposedOutputs` that already embed `objectId = H(txId || outputIndex)` is circular (`P0.7`). Likewise, stripping all signer identities before hashing would allow an attacker to alter the signer set visible to predicates. Therefore, `chronolog-ledger` strictly separates **signable `IntentBody`**, **signed `TransitionIntent`**, and **materialized post-hash objects**:

```text
IntentBody (Strict Ledger CBOR; includes ordered requiredSigners & ProposedIdentity / outputOrdinal refs)
    │
    ▼  SHA-256("chronolog-ledger/tx/v1" || encodeLedgerCbor(IntentBody))
  txId (bstr(32))
    │
    ├─► sigPayload = SHA-256("chronolog-ledger/tx-sig/v1" || logId[32] || encodeUtf8LenPrefixed(domainId) || txId[32])
    │   (signed by every principal in IntentBody.requiredSigners -> TransitionIntent.signatures)
    │
    └─► Deterministic Post-Hash Materialization (zero circularity):
          • Fresh output j     -> objectId = SHA-256("chronolog-ledger/obj/v1" || txId[32] || uint32be(j)), version = 0n
          • Successor output j -> objectId = consumedInputs[inputIndex].objectId, version = prev.version + 1n
          • Resolve all { kind: 'outputOrdinal', index } cross-references in output datums
          • Derive provenance.createdTxId = txId, OutboxRecord.effectId, and receipts
```

#### Exact Canonical Schemas (Sole Owner: Spec 03)

```ts
// Working schema (Strict Ledger CBOR; no wire tags frozen prior to Phase 0 vectors)
type ProposedIdentity =
  | { kind: 'fresh' }
  | { kind: 'successor'; inputIndex: number }; // u32 index into IntentBody.consumedInputs

type OutputObjectRef =
  | { kind: 'existing'; objectRef: ObjectRef }
  | { kind: 'outputOrdinal'; index: number };  // u32 index into IntentBody.proposedOutputs; resolved after txId

interface ProposedObject {
  identity: ProposedIdentity;
  ownership: OwnershipGuard;
  resources: ResourceEntry[];          // Canonically sorted by resourceId, strictly positive U256, unique
  datum: CanonicalCborBytes;           // Bounded Strict Ledger CBOR (may contain OutputObjectRef values)
  capability: CapabilityPayload | null;
}

interface ReadOnlyRef {
  kind: 'object' | 'certified-export';
  objectRef?: ObjectRef;               // When kind === 'object' (must be live; immutable or domain-allowed read)
  certifiedExportId?: Bytes32;         // When kind === 'certified-export' (Spec 06 exportId)
}

interface ResourceDelta {
  resourceId: Bytes32;
  direction: 'mint' | 'burn';
  fungibleAmount: U256;                // Strictly > 0 (bstr(32))
  authorizingCapRef: ObjectRef;        // Must appear in consumedInputs if quantitatively capped (or readOnlyRefs if uncapped)
}

type PredicateTarget =
  | { kind: 'input'; index: number }          // u32 index into consumedInputs
  | { kind: 'output'; index: number }         // u32 index into proposedOutputs
  | { kind: 'resourceDelta'; index: number }; // u32 index into resourceDeltas

interface TargetedRedeemer {
  target: PredicateTarget;             // Strictly sorted by (kindTag, index), unique; exact bijection with kernel-derived predicates
  redeemer: CanonicalCborBytes;        // Caller-supplied witness/action payload
  fuelLimit: u64;                      // Allocated slice of declaredBounds.maxFuel
}

interface IntentBody {
  logId: Bytes32;                      // Target log identity (prevents cross-log / fork replay)
  domainId: string;                    // Target execution & commitment domain (CR-2)
  authorityHeight: u64;                // Pinned authority-domain height for keys, roles & revocations
  requiredSigners: Bytes32[];          // Strictly sorted, unique PrincipalIds (fixes signer set in unsigned body!)
  consumedInputs: ObjectRef[];         // Strictly sorted by (objectId, version), unique
  readOnlyRefs: ReadOnlyRef[];         // Non-consumed supporting objects & verified foreign exports
  proposedOutputs: ProposedObject[];   // Ordered successor / fresh objects
  resourceDeltas: ResourceDelta[];     // Explicit authorized mints & burns (empty for pure transfers)
  redeemersByTarget: TargetedRedeemer[]; // ONLY redeemers — NEVER caller-selected predicate code!
  declaredBounds: {
    maxFuel: u64;                      // Total SovereignFuelMeter budget across all required predicates
    maxOutputs: number;                // u16
    maxDatumBytes: number;             // u32
    validFromHeight: u64 | null;
    validUntilHeight: u64 | null;
  };
  commandId: Bytes32 | null;           // Optional logical retry / deduplication identifier
}

interface TransitionIntent {
  body: IntentBody;
  signatures: Bytes[];                 // Positional 1:1 ML-DSA-65 signatures (bstr(3309)) matching body.requiredSigners
}
```

#### Retry Identity & Duplicate-Command Semantics (Aligned with `C/packages/kernel/src/codec.ts:511–543`)

In upstream Chronolog, hedged ML-DSA-65 signatures mean re-signing the exact same `UnsignedFact` produces a different outer `factId = SHA-256(unsignedFactBytes || signature)`, whereas the semantic `intentId` (`computeIntentId`) is independent of randomized signatures, outer notice headers, and relay evidence wrappers. `TransitionIntent` preserves the exact same separation:

1. **`txId` is signature-independent:** Two submissions of the identical `IntentBody` with freshly hedged ML-DSA-65 signatures have different outer `factId`s but the **exact same `txId`**, deterministic output `ObjectId`s, and `OutboxRecord.effectId`s.
2. **Double-execution impossibility:** Once `txId` commits, every `r ∈ body.consumedInputs` is recorded in `consumedRoot`. Any re-submission of the same `IntentBody` fails consumption exclusivity (`object:already_consumed`) unless matched first by `commandId` deduplication below.
3. **Explicit `commandId` idempotency table (`DomainHeader.requestRoot` / `receiptsRoot`):**
   * When `body.commandId !== null`, the canonical request key is `requestKey = SHA-256("chronolog-ledger/request/v1" || logId[32] || encodeUtf8LenPrefixed(domainId) || encodeLedgerCbor(body.requiredSigners) || commandId[32])`.
   * On first accepted commit, the kernel records `requestKey -> { txId, outcomeDigest }` in `DomainHeader.requestRoot` / `receiptsRoot`.
   * If a later fact arrives with the same `requestKey` and the **same `txId`**, Stage 1 returns deterministic idempotent status `intent:duplicate_already_committed` (zero state change, referencing the original receipt).
   * If a later fact arrives with the same `requestKey` and a **different `txId`**, Stage 1 rejects with `intent:command_id_conflict` (preventing accidental double-spend from a retried client submitting mutated change outputs under the same `commandId`).

---

### 2.2 State-Derived Required Predicates & Authoritative 6-Stage Execution Pipeline (`P0.7`, `§4.4`)

#### State-Derived Predicate Rule (Zero Caller-Selected Predicates)

Callers **NEVER** choose which predicates execute. Before Stage 5 runs, the kernel deterministically derives the exact sorted list `RequiredPredicates(S, tx)` solely from authenticated state, proposed output ownership, and `ResourceDescriptor`s:

1. **Consumed inputs (`kind: 'input'`):** For each `i ∈ [0, consumedInputs.length)`, if `S.liveObjects[consumedInputs[i].objectId].ownership` is `ownedByPredicate` or `sharedByPredicate`, require `(target: { kind: 'input', index: i }, predicateRef: obj.ownership.predicateRef, mode: 'consume')`.
2. **Proposed outputs (`kind: 'output'`):** For each `j ∈ [0, proposedOutputs.length)`, if `proposedOutputs[j].ownership` is `sharedByPredicate`, OR `ownedByPredicate` with `checkOnInit === true`, require `(target: { kind: 'output', index: j }, predicateRef: out.ownership.predicateRef, mode: 'init')`.
3. **Resource deltas (`kind: 'resourceDelta'`):** For each `k ∈ [0, resourceDeltas.length)`, if `S.resourceDefs[resourceDeltas[k].resourceId].policyPredicateRef !== null`, require `(target: { kind: 'resourceDelta', index: k }, predicateRef: def.policyPredicateRef, mode: delta.direction)`.

The kernel enforces a **strict bijection** between `RequiredPredicates(S, tx)` and `tx.body.redeemersByTarget`: missing, duplicate, or unexpected redeemers are rejected deterministically. Because `predicateRef` comes exclusively from authenticated state/output/descriptor records, predicate substitution is structurally impossible.

#### Authoritative Six-Stage Deterministic Execution Pipeline & Canonical Rejection Precedence

This 6-stage pipeline is the **single authoritative execution specification** for `chronolog-ledger` (imported identically by Specs `04` and `05`). Whenever an intent violates multiple rules, the **first failing check in strict stage and sub-step order** determines the canonical rejection code across Lean 4, TypeScript, and `crl-interpreter.wasm`:

```text
VerifiedBatchContext + TransitionIntent + Authenticated Pre-State S
  │
  ├─ Stage 1: Structural, Profile & Bounds Precheck
  │    1a. Strict Ledger CBOR validity, depth/byte caps                 -> codec:invalid_cbor
  │    1b. Phase 0–1 profile gate (no NFTs, no DelegateCap, depth == 0) -> resource:nft_deferred | capability:delegation_deferred | profile:unsupported_feature
  │    1c. Height window (validFromHeight <= H <= validUntilHeight)     -> bounds:invalid_window
  │    1d. Output count, datum sizes, Σ fuelLimit <= maxFuel <= remFuel -> bounds:exceeded
  │    1e. Sorted/unique requiredSigners & consumedInputs, sig count,
  │        valid/injective ProposedIdentity, valid outputOrdinal refs   -> intent:malformed_inputs
  │    1f. Optional commandId deduplication lookup in requestRoot       -> intent:duplicate_already_committed | intent:command_id_conflict
  │
  ├─ Stage 2: Existence, Ordering-Mode & Ownership-Class Check
  │    (Missing CAS/prolly node here -> FoldInterruptedError, NEVER Reject!)
  │    2a. Every consumedInput absent from consumedRoot & live at exact
  │        (objectId, version); every readOnlyRef live/verified         -> object:already_consumed | object:not_found | export:invalid_ref
  │    2b. No consumedInput has ownership.kind === 'immutable'          -> object:immutable_consumed
  │    2c. Successor version check (prev.version < U64_MAX)             -> object:version_overflow
  │    2d. Ordering-mode gate (Phases 0–4: require 'settled-sequence')  -> ordering:settled_sequence_required
  │
  ├─ Stage 3: Signatures, Authority Cut, Capabilities & Revocation
  │    (Missing authority CAS/prolly node -> FoldInterruptedError!)
  │    3a. Resolve every requiredSigners[i] at verified authorityCut    -> auth:unknown_principal
  │    3b. Verify ML-DSA-65 signatures[i] over sigPayload               -> auth:invalid_signature
  │    3c. Authorize every consumed ownedByPrincipal(p) via p in
  │        requiredSigners OR valid unrevoked SpendCap                  -> auth:missing_owner_signature
  │    3d. Check every exercised Capability: temporal bounds vs H &
  │        authorityHeight, minAuthorityHeight, unrevoked in authority,
  │        scope match, consumed if capped, AGGREGATE totalUsedInTx     -> capability:expired | capability:stale_authority | capability:revoked |
  │                                                                        capability:scope_violation | capability:missing_consumed_cap |
  │                                                                        capability:quantitative_exceeded
  │
  ├─ Stage 4: Universal Conservation Check (Kernel-Enforced, Predicate-Independent — §2.3)
  │    4a. Resource entries sorted, unique, strictly > 0, registered    -> conservation:zero_dust | conservation:unsorted_resources |
  │                                                                        conservation:duplicate_resource | conservation:unknown_resource
  │    4b. Checked U256 sums + capped supplyPolicy enforcement          -> conservation:u256_overflow | conservation:cap_exceeded
  │    4c. Exact fungible conservation: C(a) + M(a) === O(a) + B(a)     -> conservation:fungible_mismatch
  │    4d. Capability residual conservation & no fabrication            -> conservation:capability_mismatch
  │
  ├─ Stage 5: State-Derived Pure Predicate Validation & Payout Allocation (§2.4)
  │    5a. Derive RequiredPredicates(S, tx); enforce bijection with
  │        redeemersByTarget                                            -> predicate:missing_redeemer | predicate:duplicate_redeemer |
  │                                                                        predicate:unexpected_redeemer
  │    5b. Materialize non-circular txId, output ObjectIds, resolved
  │        OutputObjectRefs into frozen TransitionContext
  │    5c. Evaluate every required CRL predicate in canonical target
  │        order via crl-interpreter.wasm under its fuelLimit           -> predicate:fuel_exhausted | predicate:rejected(code)
  │    5d. Enforce transaction-level unencumbered payout allocation
  │        (restricted single-escrow shape in Phase 0–1; injective or
  │        aggregated obligation check in Phase 2+)                     -> escrow:restricted_shape_violation |
  │                                                                        escrow:encumbered_payout_rejected |
  │                                                                        allocation:insufficient_unencumbered_payout
  │
  └─ Stage 6: Atomic Commit, Durable Outbox & Rollback
       • All stages pass -> single atomic @chronolog/prolly batch update across LedgerTopicState
         (objectsRoot, consumedRoot, supplyRoot, allowancesRoot, outboxRoot) + DomainHeader registers.
       • Any deterministic rejection in Stages 1–5 -> Reject(code), ZERO LedgerTopicState mutation
         (consumed statement fuel up to failure is still accounted in ExecutionFrontier.statementFuelUsed).
       • Any missing CAS/prolly node or host I/O error -> FoldInterruptedError / HostFaultError, NEVER Reject.
```

**Why Mutable Reentrancy Is Eliminated by Construction:** Every predicate in Stage 5c inspects the **exact same immutable materialized `TransitionContext`**. Predicates have no write syscalls, no contract-to-contract calls, no mutable callbacks, and no access to partially mutated state.

---

### 2.3 The Universal Conservation Checker

The Universal Conservation Checker executes **unconditionally in Stage 4**, completely independent of `CRL` predicate code—even when every invoked predicate carries a Lean 4 proof certificate (`nanoda-lean4.wasm`).

For any `TransitionIntent` `tx` evaluated against authenticated live state `S`:

1. **Existence & Single-Consumption Exclusivity (enforced in Stage 2, relied on here):**
   * All refs in `tx.body.consumedInputs` are pairwise distinct, absent from `consumedRoot`, present in `objectsRoot` at exact `(objectId, version)`, and not `immutable`.
   * Successor outputs (`{ kind: 'successor', inputIndex }`) map injectively to consumed inputs with `version' = version + 1n`.
2. **Exact Fungible Conservation (per `ResourceId` $a$, active Phase 0–1):**
   Let:
   * $C(a) = \sum_{o \in \text{consumedInputs}} \text{amount}(o, a)$
   * $O(a) = \sum_{o \in \text{proposedOutputs}} \text{amount}(o, a)$
   * $M(a) = \sum_{d \in \text{mintDeltas}(a)} d.\text{fungibleAmount}$ (backed by authorized `MintCap`s verified under **aggregate** per-cap `totalUsedInTx` in Stage 3, and checked against `supplyRoot` when `supplyPolicy === 'capped'`)
   * $B(a) = \sum_{d \in \text{burnDeltas}(a)} d.\text{fungibleAmount}$ (backed by authorized `BurnCap`s verified under **aggregate** per-cap `totalUsedInTx` in Stage 3)

   All additions use **checked `U256`** arithmetic (any overflow rejects with `conservation:u256_overflow`). For every `ResourceId` $a$ occurring in inputs, outputs, or deltas:
   $$C(a) + M(a) = O(a) + B(a)$$
   Any mismatch rejects with `conservation:fungible_mismatch`. Any entry with `fungibleAmount === 0` rejects with `conservation:zero_dust`.
3. **Capability Quantitative Conservation:**
   * For every quantitatively capped `Capability` `c` exercised with aggregate `totalUsedInTx(c.capId) > 0`, `c` MUST be consumed and any successor residual capability `c'` MUST satisfy `totalUsedInTx(c.capId) + c'.remaining <= c.remaining` (checked `U256`). Unconsumed or fabricated capabilities reject with `conservation:capability_mismatch`.
4. **Non-Fungible 1-to-1 Preservation (deferred past Phase 0–1):**
   When NFTs are activated in a future profile, the checker enforces exact disjoint set preservation $(N_{\text{in}}(a) \setminus N_{\text{burn}}(a)) \cup N_{\text{mint}}(a) = N_{\text{out}}(a)$ with `mintedNftsRoot` absence proofs for every minted `TokenId`.

---

### 2.4 Canonical Escrow Lifecycle, Schema & Double-Satisfaction Elimination (`P0.6`)

To eliminate cross-spec drift between Specs `03`, `04`, and `06` AND close the multi-escrow double-satisfaction attack (`P0.6`), Spec `03` defines the **one canonical `EscrowDatum` and `EscrowRedeemer`** imported identically by Specs `04` and `06`:

```ts
// Canonical Escrow Schema (sole owner: Spec 03; imported verbatim by Specs 04 & 06)
interface EscrowDatum {
  agreementDigest: Bytes32;       // SHA-256("chronolog-ledger/agreement/v1" || encodeLedgerCbor(BilateralAgreementCore))
  buyer: Bytes32;                 // PrincipalId (bstr(32))
  seller: Bytes32;                // PrincipalId (bstr(32))
  arbiter: Bytes32 | null;        // Option<PrincipalId>: bstr(32) or null
  resourceId: Bytes32;            // Exact ResourceId locked in this escrow (bstr(32))
  amount: U256;                   // Exact U256 locked amount (bstr(32); must equal object balance)
  deadlineMs: u64;                // Consensus-time deadline compared strictly against batch effectiveTimeMs
}

type EscrowRedeemer =
  | { kind: 'Init' }
  | { kind: 'Release'; agreementSignedByBoth: boolean }
  | { kind: 'Refund' };
```

#### Canonical Three-Transition Escrow Lifecycle

1. **Funding (`Init`):**
   * Creates an output with `ownership = { kind: 'sharedByPredicate', domainId, predicateRef: escrow_v1, paramsDigest }`, `datum = encodeLedgerCbor(EscrowDatum)`, and exact single resource entry `(datum.resourceId, datum.amount)`.
   * Because `sharedByPredicate` unconditionally requires init validation (§2.2), the kernel automatically derives `{ kind: 'output', index: j }` → `escrow_v1` with `redeemer = { kind: 'Init' }`.
   * `escrow_v1` checks on `Init`:
     * Canonical `EscrowDatum` decoding, `amount > 0`, `buyer !== seller`, and `deadlineMs > txContext.effectiveTimeMs`;
     * Output holds **exactly** `[(datum.resourceId, datum.amount)]` and `capability === null`;
     * Bilateral `agreementDigest` matches the verified immutable agreement input (`readOnlyRefs`) signed by `buyer` and `seller` (binding `(logId, domainId, buyer, seller, arbiter, resourceId, amount, deadlineMs)`);
     * `buyer ∈ requiredSigners`.
2. **Release (`Release { agreementSignedByBoth }`):**
   * Consumes the `sharedByPredicate(domainId, escrow_v1)` object.
   * Requires **`txContext.effectiveTimeMs < datum.deadlineMs`** (strictly before expiry — resolving the Spec 02 / Spec 04 deadline contradiction!).
   * Requires authorization:
     * `buyer ∈ requiredSigners` (including mutual buyer+seller release when `agreementSignedByBoth === true`), **OR**
     * `datum.arbiter !== null && datum.arbiter ∈ requiredSigners` (dispute resolution by designated arbiter, with verified bilateral agreement binding `agreementSignedByBoth`).
   * Designates `beneficiary = datum.seller`.
3. **Refund (`Refund`):**
   * Consumes the `sharedByPredicate(domainId, escrow_v1)` object.
   * Requires **`txContext.effectiveTimeMs >= datum.deadlineMs`** (at or after expiry — deterministic boundary disjoint from `Release`!) **OR** `datum.seller ∈ requiredSigners` (voluntary seller cancellation before expiry).
   * Designates `beneficiary = datum.buyer`.

#### Eliminating the Double-Satisfaction Bug (`P0.6`)

Scanning all transaction outputs independently inside each consumed escrow's predicate allows two 100 USD escrows payable to Bob to both validate against a single 100 USD output to Bob while stealing the remaining 100 USD (`P0.6`). Furthermore, paying Bob into a predicate-encumbered output that Bob cannot spend violates payout finality. `chronolog-ledger` closes **both** vulnerabilities cleanly:

1. **Phase 0–1 Minimal Core Restricted Escrow Profile (mandatory for Phase 0–1 `escrow_v1`):**
   Every `Release` or `Refund` transaction consuming an `escrow_v1` object MUST satisfy all six structural invariants in Stage 5d:
   * **Exactly 1 consumed input** (the escrow object itself) and **0** other value-bearing inputs;
   * **0** mints and **0** burns (`resourceDeltas.length === 0`);
   * **Exactly 1 proposed output** (`proposedOutputs.length === 1`);
   * **Strictly unencumbered beneficiary ownership:** `proposedOutputs[0].ownership` MUST be `{ kind: 'ownedByPrincipal', principalId: beneficiary }` (no predicate, no `immutable`, no `sharedByPredicate`; any encumbered output rejects with `escrow:encumbered_payout_rejected`);
   * **Exact resource and amount:** `proposedOutputs[0].resources` MUST be `[{ resourceId: datum.resourceId, fungibleAmount: datum.amount }]` with `capability === null`;
   * **Kernel-derived durable outbox record:** Stage 6 atomically appends an `OutboxRecord` into `LedgerTopicState.outboxRoot` committing `{ effectKind: 'escrow.released' | 'escrow.refunded', escrowObjectId, agreementDigest, beneficiary, resourceId, amount, settledHeight, effectiveTimeMs }`.

   *Result:* **Two escrows, one payout** is rejected deterministically (`escrow:restricted_shape_violation`), and **locked beneficiary output** is rejected deterministically (`escrow:encumbered_payout_rejected`). Both are mandatory Phase 0 golden conformance vectors ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).

2. **General Multi-Escrow Composition (Phase 2+):**
   When composing multiple escrows or combining escrows with fee/change outputs in one `TransitionIntent`, predicates MUST NOT rely on global output sums alone. Stage 5d enforces **injective transaction-level payout allocation** via one of two equivalent kernel-checked mechanisms:
   * **Injective Output Assignment:** Each predicate redeemer specifies `payoutOutputIndex: u32`; the kernel verifies pairwise distinctness across all predicates in the transaction and verifies that `proposedOutputs[payoutOutputIndex]` has `ownership = ownedByPrincipal(beneficiary)` and carries at least `(resourceId, amount)`; **OR**
   * **Aggregated Kernel Obligation Check:** Each predicate emits declarative `PayoutObligation = { beneficiary, resourceId, amount }` requirements; the kernel aggregates them across the whole transaction and enforces (checked `U256`):
     $$\forall (b, r):\quad \sum_{\text{obl}(b, r)} \text{obl}.\text{amount} \;\le\; \sum_{\substack{o \in \text{proposedOutputs} \\ o.\text{ownership} = \text{ownedByPrincipal}(b)}} \text{amount}(o, r)$$
     counting **strictly unencumbered** `ownedByPrincipal(b)` outputs only. Any shortfall rejects with `allocation:insufficient_unencumbered_payout`.

#### Worked Non-Circular Escrow Funding Example (Phase 0–1)

Alice (Buyer) and Bob (Seller) sign an immutable bilateral agreement (`agreementDigest = D_agreement`, Spec `06`) for `1,000 USD` with arbiter Carol and deadline `T_deadline`. Alice funds the escrow in one atomic `TransitionIntent`:

* **`IntentBody.requiredSigners`:** `[Alice]`
* **`IntentBody.consumedInputs`:** `[coin_A]` (`ownedByPrincipal(Alice)`, `1,050 USD`)
* **`IntentBody.readOnlyRefs`:** `[{ kind: 'object', objectRef: bilateralAgreementObj }]` (`immutable`, committing `D_agreement`)
* **`IntentBody.proposedOutputs`:**
  1. `output[0]`: `identity: { kind: 'fresh' }`, `ownership: { kind: 'sharedByPredicate', domainId: 'settlement', predicateRef: escrow_v1, paramsDigest }`, `resources: [{ resourceId: USD, fungibleAmount: 1000 }]`, `datum: EscrowDatum({ agreementDigest: D_agreement, buyer: Alice, seller: Bob, arbiter: Carol, resourceId: USD, amount: 1000, deadlineMs: T_deadline })`.
  2. `output[1]`: `identity: { kind: 'fresh' }`, `ownership: { kind: 'ownedByPrincipal', principalId: Alice }`, `resources: [{ resourceId: USD, fungibleAmount: 50 }]` (unencumbered change).
  3. `output[2]`: `identity: { kind: 'fresh' }`, `ownership: { kind: 'immutable' }`, `resources: []`, `datum: { kind: 'EscrowFundedReceipt', escrowRef: { kind: 'outputOrdinal', index: 0 }, agreementDigest: D_agreement, amount: 1000 }`. *(Uses `outputOrdinal: 0` — zero circularity with `txId`!)*
* **`IntentBody.redeemersByTarget`:**
  * `[{ target: { kind: 'output', index: 0 }, redeemer: { kind: 'Init' }, fuelLimit: ... }]` — matching the single kernel-derived required predicate (`output[0]`'s `sharedByPredicate(..., escrow_v1)`).
* **Post-Hash Materialization:** Kernel computes `txId`, derives `escrowObjectId = SHA-256("chronolog-ledger/obj/v1" || txId || uint32be(0))`, resolves `output[2].datum.escrowRef` to `(escrowObjectId, 0n)`, verifies Stage 4 conservation (`1,050 = 1,000 + 50`) and Stage 5 `escrow_v1(Init)`, and commits atomically in Stage 6.

---

## 3. Execution Lanes & Incremental Offline Allowances

### 3.1 Ordered Execution in Phases 0–4 & Deferral of `'causal-object'` (`P0.9`)

| Pattern | `OwnershipGuard` Touched | Active `DomainOrderingMode` (Phases 0–4) | Agreement Mechanism |
| :--- | :--- | :--- | :--- |
| Definitions, agreements, receipts | `immutable` (read-only) | Any | Content-addressed / `@chronolog/prolly` proof |
| Transfers, coin merges, capabilities | `ownedByPrincipal` / `ownedByPredicate` | **`'settled-sequence'`** | Ordered consensus (`DomainSettlementTracker`: sequencer / Raft / Malachite BFT) |
| Escrows, registries, capped supply | `sharedByPredicate` | **`'settled-sequence'`** | Ordered consensus (`DomainSettlementTracker`: Malachite BFT / Raft) |
| Offline/agent micro-spends (Phase 2+) | Local spend inside carved `EscrowAllowance` | `'authored-crdt'` (local) → `'settled-sequence'` (parent settle) | Local chain verification + ordered parent suffix reconciliation (§3.2) |

#### Why `'causal-object'` Ownership Certification Is Explicitly Deferred (`P0.9`)

A naive ownership-certification fast path (`apply(apply(S, T1), T2) = apply(apply(S, T2), T1)` whenever `inputs(T1) ∩ inputs(T2) = ∅`) is **unsound** under the current domain state model for four concrete reasons identified in the Pass-2 review:

1. **Non-confluent metadata registers:** Updating `lastOps[topic]` or statement-wide fuel in different orders yields distinct `DomainHeader` roots even when coin objects are disjoint.
2. **Cross-lane exclusivity gap:** Locking an owned object `X` on the causal lane does not automatically exclude a transaction consuming `X` alongside a `sharedByPredicate` object on the ordered lane.
3. **Split-vote liveness deadlock:** With 4 equal validators (threshold 3), an equivocating owner sending conflicting intents `A` and `B` for `X` can cause validators `{1, 2}` to lock `A` and `{3, 4}` to lock `B`, deadlocking `X` permanently without a separately proven timeout/recovery protocol.
4. **Incomplete certificate context:** Signing only `(logId, domainId, txId)` omits committee epoch, pinned `authorityCut`, certification time, causal closure, and contract configuration.

**Mandatory Activation Gate:** `'causal-object'` remains a reserved `DomainOrderingMode` variant and is **inactive throughout Phases 0–4**. Any ledger domain configured with `'causal-object'` rejects deterministically (`ordering:settled_sequence_required`) until a dedicated future specification and TLA+/Lean qualification gate proves all eight requirements: (1) complete conflict footprints, (2) unified cross-lane exclusion, (3) atomic multi-input locking, (4) liveness/progress under split votes, (5) safe lock transfer across committee epochs, (6) order-independent/confluent domain metadata updates, (7) explicit certification-time semantics, and (8) clean separation of per-object closure from global state-root certification.

---

### 3.2 `EscrowAllowance`: Complete `SettledAllowanceState` & Incremental Suffix Reconciliation (`P0.10`, Phase 2+)

To support bounded offline spending on disconnected devices, autonomous agents, or `'authored-crdt'` domains without online round-trips per spend, a grantor locks backing fungible funds on a `'settled-sequence'` parent domain inside a **`SettledAllowanceState`** record (committed in `LedgerTopicState.allowancesRoot`; canonical `null` in Phase 0–1, active in Phase 2+):

```ts
// Sole canonical allowance state schema (active Phase 2+; null root in Phase 0–1)
interface SettledAllowanceState {
  allowanceId: Bytes32;             // Stable ObjectId of the locked backing allowance object
  parentLogId: Bytes32;             // Parent settlement log identity
  parentDomainId: string;           // Parent 'settled-sequence' domain holding the locked backing funds
  targetScope: {
    logId: Bytes32;                 // Target eventual domain or device scope logId
    domainId: string;               // Target domain identifier
  };
  grantorPrincipalId: Bytes32;      // Principal who funded the allowance and may reclaim after grace window
  delegate: Bytes32;                // Single device/agent PrincipalId authorized to sign local spends
  resourceId: Bytes32;              // Exact fungible ResourceId locked
  grantEpoch: u64;                  // Monotonic grant epoch distinguishing re-grants / key resets
  originalBudget: U256;             // Exact U256 initially carved and locked
  remaining: U256;                  // Unsettled backing funds remaining (MUST equal backing object balance)
  nextSequence: u64;                // Starts at 1n; next contiguous spend sequence eligible to settle
  acceptedSpendHash: Bytes32;       // spendHash of last settled body (Bytes32(0) when nextSequence === 1n)
  expiryHeight: u64;                // Parent settled height closing new allowance validity
  graceWindowHeights: u64;          // Post-expiry parent heights reserved for recipients to settle signed chains
  closed: boolean;                  // True once remaining == 0 or grantor reclaim has executed
}

// Canonical unsigned spend body (used for hashing AND equivocation comparison — NEVER raw sig bytes!)
interface AllowanceSpendBody {
  allowanceId: Bytes32;
  parentLogId: Bytes32;
  parentDomainId: string;
  grantEpoch: u64;
  sequence: u64;                    // Strictly monotonic 1n, 2n, 3n, ...
  prevSpendHash: Bytes32;           // spendHash(prevBody), or Bytes32(0) iff sequence === 1n
  recipientPrincipalId: Bytes32;
  amount: U256;                     // Strictly > 0 (bstr(32))
  remainingAfter: U256;             // Must equal prevRemaining - amount (checked U256)
  memoDigest: Bytes32 | null;
}

interface LocalAllowanceSpend {
  body: AllowanceSpendBody;
  delegateSig: Bytes;               // ML-DSA-65 signature (bstr(3309)) by state.delegate over spendHash(body)
}
```

**Canonical Spend Hash:**
```text
spendHash(body) = SHA-256("chronolog-ledger/allowance-spend/v1" || encodeLedgerCbor(body))
```

#### Four-Phase Lifecycle with Incremental Contiguous-Suffix Reconciliation

1. **Carve (Parent Domain, `'settled-sequence'`):**
   Grantor locks `originalBudget = B` of `resourceId` into a `sharedByPredicate(parentDomainId, allowance_v1)` object and initializes `SettledAllowanceState` with `remaining = B`, `nextSequence = 1n`, `acceptedSpendHash = Bytes32(0)`, `closed = false`. Disjoint per-device allowances never contend offline.
2. **Local Spend (Offline / Eventual Domain):**
   The delegate signs sequential `LocalAllowanceSpend` records extending its local hash chain (`sequence = 1, 2, ...`). Any recipient verifies the full prefix from `sequence = 1` (or from a verified parent `SettledAllowanceState` cursor) and confirms local conservation:
   $$\sum_{j=1}^{n} s_j.\text{body.amount} + s_n.\text{body.remainingAfter} = \text{originalBudget}$$
3. **Incremental Suffix Reconciliation (Parent Domain, `'settled-sequence'`):**
   Any holder of a valid spend chain may submit a parent-domain reconciliation transition at any parent height **`settledHeight <= expiryHeight + graceWindowHeights`** while `closed === false`. The transition supplies a non-empty contiguous suffix `[s_k, s_{k+1}, ..., s_m]` and the kernel enforces:
   * **Exact cursor continuity (`P0.10`):**
     * `s_k.body.sequence === state.nextSequence` and `s_k.body.prevSpendHash === state.acceptedSpendHash`;
     * Every `s_i` matches `(allowanceId, parentLogId, parentDomainId, grantEpoch)`, carries a valid ML-DSA-65 signature from `state.delegate` over `spendHash(s_i.body)`, has `s_i.body.amount > 0`, and chains `s_{i+1}.body.sequence === s_i.body.sequence + 1n` and `s_{i+1}.body.prevSpendHash === spendHash(s_i.body)`;
     * Exact balance progression: `s_k.body.remainingAfter === state.remaining - s_k.body.amount`, and `s_{i+1}.body.remainingAfter === s_i.body.remainingAfter - s_{i+1}.body.amount` (checked `U256`).
   * **Pay ONLY the contiguous suffix:** The transition materializes unencumbered `ownedByPrincipal(s_i.body.recipientPrincipalId)` payouts **strictly for `[s_k ... s_m]`** (total `Δ = state.remaining - s_m.body.remainingAfter`). Previously settled spends `1 .. k-1` are NEVER paid again!
   * **Advance cursor atomically:** Update `remaining' = s_m.body.remainingAfter`, `nextSequence' = s_m.body.sequence + 1n`, `acceptedSpendHash' = spendHash(s_m.body)`, and `closed' = (remaining' === 0)`.
4. **Deterministic Expiry, Grace Window & Reclaim Ordering (`P0.10`):**
   Submission ordering is strictly the parent domain's committed `(settledHeight, batchIndex)` — never an unobservable local receipt queue:
   * **Active & Grace Window (`settledHeight <= expiryHeight + graceWindowHeights`):** Valid suffix reconciliations are accepted; grantor reclaim is **rejected** (`allowance:grace_window_active`). Pending off-log receipts do **not** reserve funds beyond the grace window.
   * **Reclaim Window (`settledHeight > expiryHeight + graceWindowHeights`):** Suffix reconciliations are **rejected** (`allowance:grace_window_expired`). Grantor (authenticated by `grantorPrincipalId ∈ requiredSigners`) may submit a reclaim transition while `closed === false`, transferring exact `state.remaining` to `ownedByPrincipal(grantorPrincipalId)` and setting `remaining' = 0`, `closed' = true`.
   * Because the reconciliation window (`<= expiryHeight + graceWindowHeights`) and reclaim window (`> expiryHeight + graceWindowHeights`) are **strictly disjoint** by committed parent height, reconciliation-before-reclaim precedence is deterministic on every replica with zero ambiguity.

---

### 3.3 Explicit Adversarial Equivocation & Risk Model (`P0.10`)

A malicious `delegate` holding a `100 USD` allowance can sign two conflicting offline forks at `sequence = 1`—one paying Merchant A `100 USD` and another paying Merchant B `100 USD`.

1. **Global Conservation Never Breaks:** The locked parent allowance holds strictly `100 USD`. Regardless of how many conflicting offline forks the delegate signs, Stage 4 Universal Conservation and cursor continuity (`nextSequence`, `acceptedSpendHash`) guarantee total parent payouts NEVER exceed `originalBudget`.
2. **Canonical `AllowanceEquivocationProof` (Unsigned Body Comparison — Never Raw Signatures!):**
   Because ML-DSA-65 signing may be hedged/randomized, two different signature bytes over the *same* `AllowanceSpendBody` are **not** equivocation. An **`AllowanceEquivocationProof`** consists of two signed spends `(a, b)` plus their verified authenticated prefix (reaching the earliest diverging sequence `seq*`) such that:
   * Both `a.delegateSig` and `b.delegateSig` verify under `state.delegate` over `spendHash(a.body)` and `spendHash(b.body)`;
   * `a.body` and `b.body` share identical `(allowanceId, parentLogId, parentDomainId, grantEpoch, sequence, prevSpendHash)` (identical authenticated prefix);
   * **`encodeLedgerCbor(a.body) !== encodeLedgerCbor(b.body)`** (distinct canonical unsigned spend bodies!).

   Submitting a valid `AllowanceEquivocationProof` on `parentDomainId` (or `authority`) objectively proves delegate compromise so `authority` can revoke the delegate's remaining capabilities.
3. **Explicit Risk Assignment & Bond Deferral (`P0.10`):**
   * **Initial implementation policy (`recipient-bears-offline-risk`):** Until a spend is settled on `parentDomainId`, its `VerifiedClaim` stability is `'provisional'`; the accepting merchant bears offline equivocation risk up to its own `AcceptancePolicy` offline credit limit. Once settled on `parentDomainId` (`'settled-sequence'`), its cursor advances and conflicting branches reject (`allowance:cursor_mismatch`).
   * **Bond underwriting explicitly deferred:** Because a malicious delegate can sign arbitrarily many competing offline promises against one finite bond, safe bond underwriting requires a shared depletion record, claim deduplication, eligible loss assessment, and deterministic payout priority. `bond-underwritten` allowances are **excluded from the initial implementation** (`allowance:bond_deferred`).

---

## 4. Economic Interpretation of Forks, Issuance & Authorized Migration

### 4.1 Preserving Unrestricted Forkability Without Corrupting External Claims

Chronolog's fork model (`docs/FORKS.md`) guarantees that any participant can fork any log (`branchId ≠ parentId`) with an authenticated fork origin and perform an unrestricted genesis rewrite. That property is vital for local-first sovereignty, software evolution, forensic auditing, and escape hatches—and **must remain unrestricted**.

However, **general-purpose forkability and preservation of externally redeemable economic claims are separate guarantees.** Reproducing a balance sheet on a child branch never automatically entitles holders of child balances to redeem collateral, fiat, goods, or bridge escrows controlled by the parent log's redemption authority.

---

### 4.2 Five Distinct Economic Identities

| Identity | Normative Definition | Where It Lives | Changes on Unrestricted Fork? |
| :--- | :--- | :--- | :--- |
| **1. `ResourceId`** | `SHA-256("chronolog-ledger/resource/v1" \|\| originLogId[32] \|\| encodeUtf8LenPrefixed(originDomainId) \|\| issuerPrincipalId[32] \|\| salt[32])` (matches §1.2 & [Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)) | Immutable `ResourceDescriptor` in `resourceDefinitionsRoot` | **No** for copied descriptors; **Yes** (`originLogId = branchId`) for newly minted child assets |
| **2. `ResourceRepresentation`** | Concrete `VersionedObject` records committed in `LedgerTopicState.objectsRoot` | `(logId, domainId)` state tree | **Yes** — child branch holds a separate representation under `branchId` |
| **3. `IssuanceAuthority`** | Principal(s), Datalog policy, or `MintCap` holder authorized to issue canonical units and sign `MigrationDirective`s | Origin `authority` domain & `MintCap` objects | Controlled by issuer ML-DSA-65 keys, independent of third-party forks |
| **4. `RedemptionAuthority`** | Off-log custodian, legal issuer, parent settlement vault, or counterparty honoring `ResourceRepresentation` for external value | External policy / parent vault / counterparty `AcceptancePolicy` | **Never** automatically transfers to a child fork |
| **5. `RecognizedSettlementHistory`** | Exact `(logId, domainId, genesisHash, settlementPolicy, recoveryRules)` recognized by a `RedemptionAuthority` or verifier | `AcceptancePolicy` (Spec `01`) | Remains pinned to `parentId` unless updated by an **Authorized Migration** |

---

### 4.3 Five-Way Classification of Fork & Continuity Operations

| Operation | `branchId` vs `parentId` | Purpose | Effect on Parent `RedemptionAuthority` | Required Authorization |
| :--- | :--- | :--- | :--- | :--- |
| **1. Application Fork** | `branchId ≠ parentId` | Independent software/reducer evolution, feature branching, private customization | **None.** Child representations carry zero claim on parent redemption. | Anyone (unrestricted Chronolog fork) |
| **2. Audit Fork** | `branchId ≠ parentId` | Reproducing historical state, regulatory audit, dry-running `CRL` upgrades or counterfactuals | **None.** Simulation / inspection only; non-redeemable. | Anyone (unrestricted Chronolog fork) |
| **3. Economic Fork** | `branchId ≠ parentId` | Deliberate community split creating independently valued successor assets | **None** on parent's `RedemptionAuthority`. Parent and child trade solely under voluntary counterparty recognition. | Anyone (economic value determined solely by voluntary recognition) |
| **4. Authorized Migration** | `branchId ≠ parentId` | Planned transition of canonical economic recognition to a successor log (e.g., cryptographic suite upgrade or domain consolidation) | **Transfers recognition** cleanly at exact `cutoffFrontier`, carrying over consumed-claim tombstones, honored redemptions, and open obligations while terminating post-cutoff `parentId` recognition. | Authenticated **`MigrationDirective`** signed by `IssuanceAuthority` / `RedemptionAuthority` and accepted by verifier `AcceptancePolicy` |
| **5. Settlement Recovery** | **Same `logId`** (`branchId === parentId`) | Recovering liveness after permanent validator loss via pre-committed Chronolog takeover fence (Spec `02`; timed takeover excluded from protected economic profiles per `P0.17`) | **Preserves recognition seamlessly** because the recovery rule was committed *ex ante* in genesis/governance and preserves `logId` + certified prefix. | Pre-committed recovery authority executing a unique prefix-protecting handoff in `DomainSettlementTracker` |

#### Working Schema for `MigrationDirective` & Consumed-Claim Continuity (`§4.4`)

An Authorized Migration needs more than a `cutoffFrontier`: if previously honored redemptions, consumed `(objectId, version)` markers, consumed foreign `exportId`s, or outstanding escrows/allowances/outbox records were dropped at migration, historical claims could be replayed on the successor log or open obligations silently orphaned. Therefore `MigrationDirective` explicitly commits **consumed-claim and obligation continuity**:

```ts
// Working schema (Strict Ledger CBOR)
interface MigrationDirective {
  resourceIds: Bytes32[];
  fromLogId: Bytes32;
  fromDomainId: string;
  cutoffFrontier: CertifiedFrontier;          // Exact parent InputFrontier + ExecutionFrontier where parent recognition freezes
  toLogId: Bytes32;
  toDomainId: string;
  toGenesisHash: Bytes32;                     // Must match fork origin committing cutoffFrontier & all carried roots below
  carriedState: {
    carriedObjectsRoot: ProllyRoot;           // Live objects at cutoffFrontier (including open escrows & capabilities)
    carriedConsumedRoot: ProllyRoot;          // Exact consumed (objectId, version) tombstones through cutoffFrontier
    carriedConsumedExportsRoot: ProllyRoot;   // Exact previously honored redemption / consumed exportId registry
    carriedAllowancesRoot: ProllyRoot;        // Exact SettledAllowanceState cursors through cutoffFrontier
    carriedOutboxRoot: ProllyRoot;            // Exact durable OutboxRecord history (including unfulfilled obligations)
  };
  effectiveAtAuthorityHeight: u64;
  authoritySignatures: Array<{ principalId: Bytes32; mldsa65Sig: Bytes }>;
}
```

**Continuity Invariant:** A `RedemptionAuthority` accepts `MigrationDirective` ONLY if:
1. `toGenesisHash` initializes `toDomainId`'s genesis `LedgerTopicState` with `carriedObjectsRoot`, `carriedConsumedRoot`, `carriedAllowancesRoot`, `carriedOutboxRoot`, and `carriedConsumedExportsRoot` matching `cutoffFrontier`'s authenticated state;
2. No redemption or `exportId` already present in `carriedConsumedExportsRoot` or `carriedConsumedRoot` can be honored again on `toLogId`;
3. Open escrows, active allowance cursors, and unfulfilled `OutboxRecord` obligations at `cutoffFrontier` remain live and enforceable on `toLogId`;
4. Recognition of any transition on `fromLogId` strictly after `cutoffFrontier` is permanently terminated.

### 4.4 Normative Fork Non-Redemption Rule

> **Rule (Fork Non-Redemption):** An unrestricted Chronolog fork (`branchId ≠ parentId`) may reproduce any parent balance sheet for auditing, experimentation, or independent community continuation, but **never** automatically mints externally redeemable claims against `parentId`'s `RedemptionAuthority`. Every `CertifiedExport` (Spec `06`) cryptographically binds `(logId, domainId, CertifiedFrontier)` into its `exportId`; a `RedemptionAuthority` verifies `export.logId` against its `RecognizedSettlementHistory` and accepts a different `branchId` **only** upon verifying an explicit `MigrationDirective` that simultaneously bounds recognition of `parentId` at `cutoffFrontier` and preserves consumed-claim, redemption, and obligation continuity in `toGenesisHash`.

---

## 5. Wallet & UX Ergonomics (Account-Shaped Views over Versioned Objects)

End-users expect simple balances ("You have 1,250 USD"), not manual UTXO management. `chronolog-ledger` layers account-shaped wallet views cleanly on top of versioned objects using Chronolog's reactive view primitives (`createViewStore`, `createLiveView`, and `@chronolog/prolly` prefix scans), preserving strict structural linearity underneath.

### 5.1 Evidence-Partitioned Aggregated Balances

The wallet indexes live objects in each domain owned by `principalId` (or controllable via an owned `SpendCap` / `EscrowAllowance`) and exposes an account-shaped summary partitioned per domain by **`VerifiedClaim`** evaluated against the wallet's **`AcceptancePolicy`** ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md), `CR-5`):

* **`confirmedBalance(domainId, resourceId)`:** Sum (`U256`) of unencumbered `ownedByPrincipal(principalId)` objects whose creating transitions satisfy the wallet's confirmation `AcceptancePolicy` (`stability === 'prefix'`).
* **`provisionalBalance(domainId, resourceId)`:** Net delta of locally authored or unsettled incoming/outgoing transitions (`stability === 'provisional'`).
* **`escrowedBalance(domainId, resourceId)`:** Funds locked in `sharedByPredicate` escrows, `ownedByPredicate` objects, or active `EscrowAllowance`s (surfaced separately with deadlines/expiry heights and counterparties so locked funds are never confused with freely spendable cash).
* **`spendableObjects(domainId, resourceId)`:** Live unencumbered object list and fragmentation count (`N_live`) driving coin selection and consolidation.

### 5.2 Deterministic Coin Selection, Witness Assembly & Dry-Run

When an application calls `wallet.transfer({ to, resourceId, amount })` or `wallet.fundEscrow(...)`:

1. **Coin Selection Strategy:**
   * *Exact-match fast path:* Prefer a single unencumbered `ownedByPrincipal` object with `amount === target` (eliminates change output).
   * *Bounded subset / Branch-and-Bound:* Select the minimal set of confirmed objects minimizing excess change within `domain.maxInputsPerTx`.
   * *Consolidation-opportunistic:* When `N_live` exceeds a configurable high-water mark (e.g., `> 16` small objects), fold 1–2 small objects into `consumedInputs`.
2. **Parallel Offline Preparation:**
   * Maintaining a small pool of disjoint unencumbered coin objects (e.g., 2–4 objects) or per-device carved `EscrowAllowance`s (§3.2, Phase 2+) allows a phone and laptop to author concurrent `IntentBody`s offline without nonce collisions; in Phases 0–4, all resulting transitions settle cleanly in `'settled-sequence'` batches without conflicting on inputs.
3. **Non-Circular Construction & Local Dry-Run:**
   * The wallet constructs `IntentBody` (with `requiredSigners`, `ProposedIdentity`, `outputOrdinal` refs, and `redeemersByTarget`), computes `txId` and `sigPayload`, runs the authoritative 6-stage pipeline locally (including `crl-interpreter.wasm` in Phase 3+) to catch deterministic rejections before submission, and signs `sigPayload` once with ML-DSA-65.

### 5.3 Background Object Consolidation & Dust Hygiene

* **Periodic Consolidation:** When `N_live(resourceId)` exceeds threshold, the wallet proposes a self-transfer `TransitionIntent` on the domain's `'settled-sequence'` lane (and, if a future `'causal-object'` lane passes its qualification gate in §3.1, on that lane) consolidating up to `K_max` small objects into a small target pool.
* **Dust Avoidance:** Because the kernel forbids `amount === 0` (`conservation:zero_dust`), the wallet never emits zero-value change outputs.

---

## 6. Formal Verification Obligations (Lean 4 & TLA+)

Every safety invariant in this specification maps to a machine-checked proof obligation aligned with **[Spec 06's authoritative Phase 0–7 roadmap](06-COMPOSITION-AND-MINIMAL-CORE.md)**: **Lean 4** proves deterministic state-transition, conservation, authorization, escrow payout-allocation, and fork-isolation theorems over the executable reference semantics (Spec `04`), while **TLA+** proves distributed concurrency, quorum-intersection, and equivocation-accountability properties across asynchronous Byzantine replicas.

### 6.1 Core Theorems

#### Theorem 1 — Universal Conservation (`Lean 4`)
> **Statement:** For every well-formed `LedgerTopicState` `S`, every `VerifiedBatchContext` `ctx`, every `TransitionIntent` `tx`, and every `ResourceId` `a`: if `step(S, ctx, tx) = .ok (S', outbox)` then:
> 1. *(Fungible `U256`, Phase 0–1)* $\text{totalFungible}(S', a) + \text{authorizedBurn}(tx, a) = \text{totalFungible}(S, a) + \text{authorizedMint}(tx, a)$ in exact $\mathbb{N}$ (with every intermediate sum proven `< 2^{256}`).
> 2. *(Predicate Independence)* Property (1) holds universally for **all** `CRL` predicate ASTs `p` without any assumption on `p`'s semantics.
> 3. *(Non-Fungible, deferred to NFT activation phase)* Exact 1-to-1 `TokenId` set preservation against `mintedNftsRoot`.

#### Theorem 2 — Unique Consumption / No Double-Spend (`Lean 4` + `TLA+`)
> **Statement (Local — Lean 4, Phase 0–1):** For every valid domain transition trace $S_0 \xrightarrow{tx_1} S_1 \dots \xrightarrow{tx_n} S_n$, if `(objectId, version) ∈ tx_i.body.consumedInputs` and `(objectId, version) ∈ tx_j.body.consumedInputs`, then $i = j$. Furthermore, no `immutable` object ever appears in `consumedInputs` of an accepted transition.
>
> **Statement (Distributed `'settled-sequence'` — TLA+, Phase 4):** Under weighted validator committee `V` with total weight $W$ and Byzantine faulty weight $f < W/3$ (`CR-7`), no two honest replicas accept conflicting settled batches at height `h`, and therefore no `(objectId, version)` is ever consumed by distinct transactions `tx_1 ≠ tx_2` across honest replicas. *(Distributed `'causal-object'` exclusivity is explicitly deferred to its own post-Phase-4 protocol specification and qualification gate per §3.1.)*

#### Theorem 3 — State-Derived Authorization, Aggregate Capability Bounds, Sound Escrow Allocation & Atomic Rollback (`Lean 4`)
> **Statement (Phase 0–1):**
> 1. *(Unified Ownership & State-Derived Predicates)* If `step(S, ctx, tx) = .ok (S', outbox)`, then: (a) every consumed `ownedByPrincipal(p)` is authorized by `p ∈ requiredSigners` (valid ML-DSA-65 over `sigPayload`) or a valid unrevoked `SpendCap`; (b) every predicate in kernel-derived `RequiredPredicates(S, tx)` (consumed `ownedByPredicate`/`sharedByPredicate`, initialized `sharedByPredicate` or `checkOnInit` outputs, and resource-policy predicates) was invoked with its exact state-derived `predicateRef` and returned `Accept`; and (c) no unexpected/missing/duplicate redeemer was accepted.
> 2. *(Aggregate Capability Bounds)* For every exercised capability `c`, the transaction-wide sum `totalUsedInTx(c.capId)` satisfies `totalUsedInTx <= min(c.maxPerTx, c.remaining)` and `totalUsedInTx + residual <= c.remaining`.
> 3. *(Sound Escrow Payout Allocation — `P0.6`)* Under the Phase 0–1 restricted escrow profile, every accepted `escrow_v1` `Release` (requires `effectiveTimeMs < deadlineMs` and buyer/arbiter auth) or `Refund` (requires `effectiveTimeMs >= deadlineMs` or seller auth) produces **exactly one unencumbered `ownedByPrincipal(beneficiary)` output** of exact `(resourceId, amount)` and one deterministic `OutboxRecord` in `outboxRoot`. In particular, **two escrows sharing one payout** and **encumbered beneficiary outputs** are provably rejected. *(In Phase 2+, general composition satisfies the transaction-level injective / aggregated unencumbered payout inequality.)*
> 4. *(Deterministic Rollback & Fault Isolation)* `step` is a pure total function with canonical rejection precedence (§2.2). Whenever `step(S, ctx, tx) = .err code`, `S'` is bit-identical to `S`. Missing CAS/prolly nodes raise `FoldInterruptedError` strictly outside `step` and never produce `.err code`.

#### Theorem 4 — Fork Non-Redemption & Post-Migration Claim Continuity (`Lean 4`)
> **Statement (Phase 1–2):** Let `P` be a `RedemptionAuthority` acceptance policy recognizing `(parentId, domainId, genesis_parent)`, and let `branchId ≠ parentId` be any unrestricted Chronolog fork. No `CertifiedExport` produced solely under `branchId` satisfies `P` unless an authenticated `MigrationDirective` explicitly transitions `P` to `(branchId, cutoffFrontier, carriedState)`—in which case (a) no post-`cutoffFrontier` transition on `parentId` satisfies `P`, (b) no previously honored redemption or consumed object in `carriedConsumedRoot` / `carriedConsumedExportsRoot` can be replayed on `branchId`, and (c) all open escrows, allowances, and unfulfilled outbox obligations at `cutoffFrontier` remain enforceable on `branchId`.

#### Theorem 5 — Settled Allowance Suffix Reconciliation, Budget Safety & Equivocation Detection (`Lean 4` + `TLA+`, Phase 2+)
> **Statement (Budget & Suffix Safety — Lean 4):** For any `SettledAllowanceState` initialized with `originalBudget = B` on `parentDomainId`, every sequence of accepted suffix reconciliations pays each sequence index at most once, total settled payouts satisfy $\text{settledPayouts} \le B$, reconciliation is accepted iff `settledHeight <= expiryHeight + graceWindowHeights`, reclaim is accepted iff `settledHeight > expiryHeight + graceWindowHeights`, and upon close $\text{settledPayouts} + \text{reclaimedByGrantor} = B$.
>
> **Statement (Objective Equivocation — Lean 4 + TLA+):** Two validly signed spends by `delegate` with distinct randomized ML-DSA-65 signatures over the *same* `AllowanceSpendBody` NEVER form a valid `AllowanceEquivocationProof`; any two validly signed spends sharing `(allowanceId, parentLogId, parentDomainId, grantEpoch, sequence, prevSpendHash)` with distinct `encodeLedgerCbor(body)` ALWAYS form a valid `AllowanceEquivocationProof`.

### 6.2 Verification Matrix (Aligned with Spec 06 Phase 0–7 Roadmap)

| Theorem | Scope | Tool | Key Assumptions | Target Phase (Spec 06) |
| :--- | :--- | :--- | :--- | :--- |
| **T1 — Universal Conservation** | Single-domain transitions (all predicates, `U256`) | Lean 4 | Checked `U256` arithmetic; Strict Ledger CBOR | **Phase 0–1** |
| **T2a — Local Unique Consumption** | Single-domain trace | Lean 4 | `@chronolog/prolly` map correctness | **Phase 0–1** |
| **T3 — Auth, Aggregate Caps, Escrow & Rollback** | Single-domain transitions (`escrow_v1`, 18 vectors) | Lean 4 | Pinned `authorityCut`, unforgeable ML-DSA-65, total `CRL` evaluator | **Phase 0–1** |
| **T4 — Fork Non-Redemption & Migration Continuity** | Cross-branch & `MigrationDirective` | Lean 4 | Collision-resistant SHA-256 `logId` binding in `CertifiedExport` | **Phase 1–2** |
| **T5 — Allowance Suffix, Grace & Equivocation** | Offline spend + ordered parent reconciliation | Lean 4 + TLA+ | Locked parent `SettledAllowanceState`, unforgeable ML-DSA-65 | **Phase 2+** |
| **T2b — Distributed `'settled-sequence'` Exclusivity** | Fixed-committee weighted BFT (`f < W/3`) | TLA+ | Weighted Malachite safety (`CR-7`), unforgeable ML-DSA-65 | **Phase 4** |
| **T2c — Distributed `'causal-object'` Exclusivity & Liveness** | Future ownership certification protocol | TLA+ + Lean 4 | 8-point qualification gate (§3.1) | **Deferred (Post-Phase 4)** |

### 6.3 Mechanization Status (`formal/lean`, 2026-12-14)

This table records what the Lean model proves today. A row that is not listed as proved is still an obligation.

| Obligation | Lean statement | Status |
| :--- | :--- | :--- |
| T1 (1)+(2) state-level conservation, for every predicate interpreter | `state_conservation` (`Conservation.lean`): `objectSum r next.objects + burns = objectSum r s.objects + mints`, where the mint and burn lists are the transaction's own deltas | **Proved.** The theorem quantifies over every `PredicateInterpreter`. Its one hypothesis is the state invariant `UniqueRefs s.objects`: each `ObjectRef` names at most one live object. Preservation of that invariant by `transition` is **not yet proved**. The duplicate-free consumed-input fact it needs is derived from `precheck` (`precheck_nodup`). |
| T1 accounting record balances | `conservedResource`, `conservation_holds` | Proved. These only restate the stage 4 check on the returned `Flows` record. `state_conservation` is the theorem that binds that record to the committed state. |
| T2a single-step consumption | `unique_consumption`, `consumed_retry_rollback` | One step only. The trace-level statement is not proved. |
| T3 (3) escrow allocation | `escrow_spend_sound`, `escrow_pays_only_parties`, `escrow_init_input_rejected` (`EscrowLedger.lean`); the kernel-guard lemmas `escrow_no_double_satisfaction`, `escrow_no_locked_payout`, `escrow_deadline_boundary` | **Proved over `transition (escrowInterpreter pinned)`**, under `UniqueRefs s.objects`. Spending a predicate-guarded input requires the pinned predicate ref, an accepting run of the checked `escrow_v1` program, and the escrow decision: a release before the deadline pays the seller exactly the escrowed resource; a refund after the deadline (or with the seller's signature) pays the buyer. `Init` against a consumed input is rejected by evaluating the checked program itself. Release authorization (buyer or arbiter) is still enforced only by the CRL program. |
| Domain non-interference | `transition_preserves_other_domains` | Proved: a transition leaves the objects of every other domain unchanged (under `UniqueRefs`). It replaces `collab_edit_noninterference`, which held by definition. |
| T3 (1), (2), (4) authorization, capability bounds, rollback | none | Rollback holds by construction (`transition` returns `s` on rejection). The rest is not proved. |
| T4 fork non-redemption | `fork_non_redemption`, `export_source_pinned` | Proved for `verifyCertifiedExport` under any admission policy: an export whose source log differs from the policy's pinned log is never redeemed. Migration continuity is not modelled. |
| Quorum intersection | `weighted_quorum_intersection`, `weighted_quorum_honest`, `weighted_accept_refuse_overlap`, `qc_quorums_intersect`, `qc_quorums_share_honest` (`WeightedQuorum.lean`) | Proved in general for weighted rosters: two quorums of weight ≥ q with `W + f < 2q` overlap in weight > f and share an honest member of positive weight; accepting at weight ≥ q and refusing at vetoing weight > W − q cannot both happen without a member doing both. `weighted_quorum_4111` remains as an instance. |
| CRL cost bound | `step_cost_sound` | Proved by construction. `Measured` carries the bound in its type, and the evaluator's value and step count come from the same run. |

---

## 7. Cross-Specification Interfaces

* **Upstream Chronolog & Registry ([00-CHRONOLOG-REFACTORS.md](00-CHRONOLOG-REFACTORS.md)):** Imports Normative Hash Preimage Registry (§2.2), Strict Ledger CBOR Profile (§2.3), `CR-2` (domain-isolated commitments), `CR-3` (32-byte `principalId` + `@chronolog/prolly` + typed value envelopes), `CR-4` (`VerifiedDomainInput`, batch-atomic folding, 3 frontiers), `CR-5` (`ClaimBundle`/`VerifiedClaim`/`AcceptancePolicy`), and `CR-7` (binary CBOR settlement QC + weighted Malachite).
* **Evidence ([01-COMPUTATION-AND-EVIDENCE.md](01-COMPUTATION-AND-EVIDENCE.md)):** Wallet confirmation states, offline allowance risk boundaries, and `RedemptionAuthority` recognition are expressed solely as per-domain `AcceptancePolicy` evaluations over `VerifiedClaim` / `ClaimBundle`.
* **Time & Recovery ([02-TEMPORAL-SEMANTICS.md](02-TEMPORAL-SEMANTICS.md)):** `LedgerTopicState` nests inside `DomainHeader.topicsRoot`; `EscrowDatum.deadlineMs` binds strictly to committed batch `effectiveTimeMs`; `TemporalBound` and `SettledAllowanceState` heights bind to settled domain/authority heights; Settlement Recovery protects certified prefixes globally (excluding timed takeovers and local dispatch state per `P0.17`).
* **Execution ([04-EXECUTABLE-TRANSITION-SEMANTICS.md](04-EXECUTABLE-TRANSITION-SEMANTICS.md)):** Imports `U256`, `OwnershipGuard`, `IntentBody`, `EscrowDatum`, `EscrowRedeemer`, and the authoritative 6-stage pipeline (§2.2) from Spec `03`, and defines the `CRL` AST, `crl-interpreter.wasm`, exact cost semantics, and extended `nanoda-lean4.wasm` verifier invoked in Stage 5.
* **State & Witnesses ([05-AUTHENTICATED-STATE-AND-WITNESSES.md](05-AUTHENTICATED-STATE-AND-WITNESSES.md)):** Imports `LedgerTopicState`, `VersionedObject`, `OutboxRecord`, and `SettledAllowanceState` from Spec `03`, and defines exact `@chronolog/prolly` key encodings, typed `['cas', bstr(32)]` value envelopes, and 2-layer `TransitionWitness` (`verifyStep`) matching the Stage 1–6 pipeline.
* **Composition ([06-COMPOSITION-AND-MINIMAL-CORE.md](06-COMPOSITION-AND-MINIMAL-CORE.md)):** Imports `EscrowDatum`, `EscrowRedeemer`, `OutboxRecord`, and `MigrationDirective` from Spec `03`, defines `CertifiedExport` and the authoritative Phase 0–7 roadmap, and exercises this entire model in the **18 Phase 0 golden conformance vectors** (including *two escrows, one payout → rejected* and *locked beneficiary output → rejected*).
