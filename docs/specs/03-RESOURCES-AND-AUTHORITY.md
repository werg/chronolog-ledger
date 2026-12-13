# 03 — Resources and Authority

**Status:** Active Foundational Specification (Working Draft — working schemas only; no wire tags are frozen prior to Phase 0 executable reference semantics and conformance vectors)  
**Central Question:** *What constitutes ownership, exclusive consumption, conservation, bounded delegation, and economic forks?*  
**Architectural Basis:** Path B Economic Core layered over Path A Universal Distributed Computing ([2026-12-13-gpt-astra-6.3-review.md](../reviews/2026-12-13-gpt-astra-6.3-review.md), Part I §§3 & 5, Part III §14, Part VII Path B) and Chronolog's unified Domain / CALM runtime ([00-CHRONOLOG-REFACTORS.md](00-CHRONOLOG-REFACTORS.md), `CR-1`–`CR-8`).

---

## 1. Resource-Oriented Hybrid Object Model (Path B Core)

### 1.1 Why Versioned Capability Objects Fit Chronolog Better Than Account-Nonce Ledgers

Global account-nonce ledgers assume a single total transaction order over a shared mutable balance map. That assumption conflicts directly with Chronolog's core strengths: local-first offline authoring, domain-isolated commitments (`CR-2`), replayable authenticated input cuts, and selective consensus (`CR-4`).

A **hybrid versioned capability-object / extended-UTXO model** aligns natively with Chronolog:

| Property | Global Account-Nonce Ledger | Pure UTXO | Hybrid Versioned Capability Objects (Path B) |
| :--- | :--- | :--- | :--- |
| **Linearity & conservation** | Runtime balance-map invariant across global state | Structural (single-use outputs) | **Structural AND kernel-enforced** across both linear UTXOs and versioned objects |
| **Offline preparation** | Fragile (account nonces serialize unrelated intents) | Natural (spend disjoint UTXOs) | **Natural** (disjoint owned objects & carved `EscrowAllowance`s prepare offline in parallel) |
| **Transaction dependencies** | Implicit (discovered only during sequential execution) | Explicit input references | **Explicit** (`consumedObjects` + `readOnlyRefs` form a static causal dependency graph) |
| **Stateless witnesses** | Requires opening large global account & nonce tables | Compact per-UTXO proofs | **Compact `@chronolog/prolly` proofs** over exact consumed/read keys (`CR-3`, Spec `05`) |
| **Selective coordination** | Forces total global order on unrelated transfers | Contention on shared state | **Owned objects certify in partial order (`'causal-object'`); only contested `shared` objects require `'settled-sequence'`** |
| **Formal verification** | Must reason over global mutable state & reentrancy | Clean local predicates | **Local pure predicates + kernel-enforced conservation**, zero mutable call trees |
| **Chronolog integration** | Requires synthetic global `$assets` partition (conflicts with `CR-2`) | Signed consumption facts | **Signed object transitions scoped cleanly to `(logId, domainId)`** |

**Domain Ownership Invariant (`CR-2`):** Every resource object belongs to exactly one execution and commitment domain `(logId, domainId)` committed inside that domain's `@chronolog/prolly` authenticated tree (`domainStateRoot(d)`). There is no ambient global `$assets` table cutting across consensus scopes. Cross-domain or cross-log value movement occurs exclusively through explicit `CertifiedExport` statements (Spec `06`) or bounded `EscrowAllowance` delegation (§3.2).

---

### 1.2 Canonical Identifiers & Numeric Discipline

All cryptographic hashes use SHA-256 with explicit ASCII domain separators. All numeric quantities are exact, unsigned 256-bit integers (`U256`, encoded canonically as 32-byte big-endian unsigned buffers on the wire and in canonical CBOR hashing—one representation everywhere, zero floating-point types, zero decimal-string ambiguity, and zero zero-amount dust).

#### Principal Identity (`CR-3`)
```text
principalId = SHA-256("chronolog/principal/v1" || mldsa65PubKeyBytes)   // 32 bytes
```
Full 1,952-byte ML-DSA-65 public keys are stored once in the log's `authority` domain key directory and resolved at the transaction's pinned `authorityHeight`. Every resource owner, capability holder, and issuer reference uses 32-byte `principalId`s.

#### Resource Identity (`ResourceId`)
```text
ResourceId = SHA-256(
  "chronolog-ledger/resource/v1"
  || originLogId          // 32 bytes (genesis/branch hash of origin log)
  || len_u32be(originDomainId) || utf8(originDomainId)
  || issuerPrincipalId    // 32 bytes
  || salt                 // 32 bytes (caller/issuer chosen uniqueness salt)
)                         // 32 bytes
```

A `ResourceId` is anchored by an **`immutable` `ResourceDescriptor`** object created once in `(originLogId, originDomainId)`:

```ts
// Working schema (not frozen until Phase 0 conformance vectors)
interface ResourceDescriptor {
  resourceId: Bytes32;
  kind: 'fungible' | 'non-fungible';
  originLogId: Bytes32;
  originDomainId: string;
  issuerPrincipalId: Bytes32;
  salt: Bytes32;
  displayDecimals: number;        // UI display hint only; kernel operates on atomic U256 integers
  supplyPolicy: 'fixed-genesis' | 'capability-controlled' | 'capped';
  maxSupply?: U256;               // Required when supplyPolicy === 'capped'
  metadataDigest: Bytes32;        // CAS digest of off-kernel display/legal metadata
}
```

* **Fungible units:** Represented as strictly positive `U256` (`amount >= 1`). Any zero-valued resource entry in an object is invalid (`conservation:zero_dust`).
* **Non-fungible token IDs (`TokenId`):** 32-byte identifiers unique within a given `ResourceId`. Fresh mints either derive deterministically:
  ```text
  TokenId = SHA-256("chronolog-ledger/nft/v1" || resourceId || mintTxId || uint32be(mintOrdinal))
  ```
  or supply an issuer-chosen 32-byte key verified absent from the domain's minted-NFT registry (`@chronolog/prolly` absence proof) to guarantee global uniqueness within `ResourceId`.

#### Object Identity & Version (`ObjectId`, `ObjectVersion`)
Every live object in a domain is uniquely addressed by an `ObjectRef = { objectId: Bytes32, version: u64 }`:

1. **Consumed-Output UTXO Form (default for `owned` value objects, single-use capabilities, and receipts):**
   * When a transaction `txId` creates an output at ordinal `outputIndex` (`uint32`), its deterministic identity is:
     ```text
     objectId = SHA-256("chronolog-ledger/obj/v1" || txId || uint32be(outputIndex))
     version  = 0
     ```
   * Consuming the output retires `(objectId, 0)` permanently and produces new successor outputs with fresh `objectId`s.
2. **Versioned Identity Form (for `shared` objects and long-lived stateful escrows/registries requiring a stable address):**
   * Created once with deterministic `objectId` at `version = 0`.
   * Each accepted state transition consumes `(objectId, v)` and emits the successor with the **same** `objectId` and strictly incremented `version = v + 1` (checked `u64`, never wraps).

Both forms obey one uniform consumption invariant: **no `(objectId, version)` pair may ever be consumed more than once in any valid domain history.**

---

### 1.3 Three Ownership Classes of `VersionedObject`

```ts
// Working schema
type PrincipalOrPredicate =
  | { kind: 'principal'; principalId: Bytes32 }
  | { kind: 'predicate'; predicateRef: PredicateRef; paramsDigest: Bytes32 }
  | { kind: 'authority-role'; role: string; scope?: string }; // Resolved via @chronolog/datalog at authorityHeight

type OwnershipClass =
  | { kind: 'immutable' }
  | { kind: 'owned'; owner: PrincipalOrPredicate }
  | { kind: 'shared'; domainId: string; settlementPolicy: SettlementPolicyRef };

interface ResourceEntry {
  resourceId: Bytes32;
  fungibleAmount?: U256;          // Present iff ResourceDescriptor.kind === 'fungible' (strictly > 0)
  nonFungibleIds?: Bytes32[];     // Present iff kind === 'non-fungible' (strictly sorted, unique, non-empty)
}

interface VersionedObject {
  objectId: Bytes32;
  version: u64;
  domainId: string;
  ownership: OwnershipClass;
  resources: ResourceEntry[];     // Canonically sorted by resourceId, no duplicate resourceId
  datum: CanonicalCborBytes;      // Bounded application state (size <= domain.maxDatumBytes)
  predicateRef?: PredicateRef;    // Optional CRL predicate AST CAS hash (Spec 04) governing consumption
  capability?: CapabilityPayload; // Present iff this object carries a bounded Capability (§1.4)
  provenance: {
    originLogId: Bytes32;
    originDomainId: string;
    createdTxId: Bytes32;
  };
}
```

The three ownership classes directly encode an object's coordination requirement:

1. **`immutable`** — *Read-only shared definitions, document digests, and published records.*
   * Created at `version = 0`, never included in `consumedObjects`, and never mutated.
   * Referenced via `readOnlyRefs` with **zero coordination**: any replica holding the object or its `@chronolog/prolly` inclusion witness can verify reads offline.
   * Primary uses: `ResourceDescriptor`s, pinned `CRL` predicate ASTs, agreed collaborative document digests (Review §23), and immutable payment receipts.

2. **`owned(owner: PrincipalOrPredicate)`** — *Exclusively owned coins, NFTs, capabilities, personal allowances, and bilateral escrows.*
   * Consuming `(objectId, version)` requires satisfying `owner` (ML-DSA-65 signature for `principal`, `@chronolog/datalog` proof at `authorityHeight` for `authority-role`, or pure `CRL` predicate evaluation for `predicate`) **plus** unambiguous single consumption.
   * Because only the exclusive owner (or linear predicate) can authorize consumption, transitions on disjoint `owned` objects never contend and **do not require global total ordering against unrelated objects**. They execute under `DomainOrderingMode: 'causal-object'` (`CR-4`), closing consumption via single-round **ownership certification** (§3.1).

3. **`shared(domainId, settlementPolicy)`** — *Contested multi-party objects (order books, pools, multi-party registries, issuance supply trackers, auctions).*
   * Multiple independent principals may concurrently submit transitions referencing the same `(objectId, version)`.
   * Any `TransitionIntent` whose `consumedObjects` includes **at least one** `shared` object **must** execute in `domainId` under `DomainOrderingMode: 'settled-sequence'` (`CR-4`), ordered by `DomainSettlementTracker` according to `settlementPolicy` (e.g., Malachite BFT or Raft).

#### Ownership Transition Rules
| Transition | Allowed? | Required Agreement |
| :--- | :--- | :--- |
| `owned` → `owned` (transfer / split / merge / escrow) | Yes | `'causal-object'` certification (or `'settled-sequence'` if domain is fully ordered) |
| `owned` → `immutable` (freeze) | Yes | Owner auth + `'causal-object'` (irreversible) |
| `owned` → `shared` (publish into contested state) | Yes | Owner auth + target domain `'settled-sequence'` settlement |
| `shared` → `shared` (state update) | Yes | `'settled-sequence'` + object predicate satisfaction |
| `shared` → `owned` / `immutable` (unshare / close) | Conditional | `'settled-sequence'` + explicit authorization by the `shared` object's `CRL` predicate |
| `immutable` → *any other class* | **Forbidden** | Permanently rejected (`object:immutable_consumed`) |

---

### 1.4 `Capability` Objects (Bounded, Revocable, Expirable Authority)

Authority in `chronolog-ledger` is explicit, bounded, and object-carried—never an ambient global permission on a caller address. A `Capability` is a `VersionedObject` (typically `owned`) whose `capability` field binds exact quantitative, temporal, and revocation limits:

```ts
// Working schema
type CapabilityKind =
  | { kind: 'MintCap'; resourceIds: Bytes32[]; nftNamespacePrefix?: Bytes }
  | { kind: 'BurnCap'; resourceIds: Bytes32[] }
  | { kind: 'SpendCap'; resourceIds: Bytes32[]; allowedRecipients?: Bytes32[] }
  | { kind: 'ReleaseCap'; targetObjectId?: Bytes32; boundDocumentDigest?: Bytes32; allowedBranch: string }
  | { kind: 'DelegateCap'; delegatableKinds: Array<'MintCap' | 'BurnCap' | 'SpendCap' | 'ReleaseCap' | 'DelegateCap'> };

interface TemporalBound {
  validFromHeight?: u64;          // Domain height (settled domains; Spec 02)
  expiresAtHeight?: u64;          // Hard domain-height expiry (never spoofable wall clock on settled domains)
  expiresAtAuthorityHeight?: u64; // Authority-domain height expiry
  expiresAtAuthoredMs?: u64;      // Advisory bound for offline/eventual contexts only (Spec 02)
}

interface RevocationAnchor {
  authorityLogId: Bytes32;
  revocationKey: Bytes32;         // Checked absent in authority Datalog relation `revoked_cap(revocationKey)` at authorityHeight
  minAuthorityHeight: u64;        // Prevents stale authorityHeight replay to bypass recent revocation
}

interface CapabilityPayload {
  capId: Bytes32;
  spec: CapabilityKind;
  quantitativeCap?: {
    remaining: U256;              // Strictly decremented on each use; cap retires when remaining == 0
    maxPerTx: U256;               // Per-transaction ceiling (<= remaining)
  };
  temporalBound: TemporalBound;
  revocationAnchor: RevocationAnchor;
  delegationDepth: number;        // u8; 0 = non-delegatable leaf; each delegation strictly decrements depth
}
```

**Monotonic Attenuation Invariant:** Consuming a `DelegateCap` (or splitting a `SpendCap`/`MintCap`) to mint child capability outputs `c_1, ..., c_m` is accepted **only if**:
1. `parent.delegationDepth > 0` and every child has `c_i.delegationDepth <= parent.delegationDepth - 1`.
2. Every child's resource scope, allowed recipients, and delegatable kinds are subsets of the parent's.
3. Every child's temporal window is contained within the parent's (`c_i.validFrom >= parent.validFrom`, `c_i.expiresAt <= parent.expiresAt`).
4. Every child inherits the parent's `revocationAnchor` (or chains to it so revoking the parent invalidates descendants when checked against `authority` at `authorityHeight`).
5. Total quantitative capacity is conserved: `Σ_i c_i.remaining + exercisedInTx <= parent.remaining` (checked `U256`), and `c_i.maxPerTx <= parent.maxPerTx`.

---

## 2. Transaction-Level Composition (No Nested Mutable Call Trees)

### 2.1 Exact `TransitionIntent` Working Schema

Rather than invoking contract A which mutates state and synchronously calls contract B (introducing reentrancy, partial-rollback bugs, and hidden state dependencies), every economic state transition is declared upfront as a single atomic **`TransitionIntent`**:

```ts
// Working schema (canonical CBOR encoded; no wire tags frozen prior to Phase 0)
interface ReadOnlyRef {
  kind: 'object' | 'certified-export';
  objectRef?: ObjectRef;                  // When kind === 'object' (must be immutable or domain-allowed read snapshot)
  certifiedExportDigest?: Bytes32;        // When kind === 'certified-export' (Spec 06)
}

interface ResourceDelta {
  resourceId: Bytes32;
  mintFungible?: U256;                    // Mutually exclusive with burnFungible
  burnFungible?: U256;
  mintNonFungibleIds?: Bytes32[];         // Strictly sorted, unique
  burnNonFungibleIds?: Bytes32[];         // Strictly sorted, unique
  authorizingCapRef: ObjectRef;           // Must appear in consumedObjects when quantitatively capped (or in authEvidence.capabilityRefs if uncapped) with valid MintCap/BurnCap
}

interface PredicateInvocation {
  target: { kind: 'consumed'; ref: ObjectRef } | { kind: 'output'; outputIndex: number };
  predicateRef: PredicateRef;             // CAS hash of canonical CRL program (Spec 04)
  redeemer: CanonicalCborBytes;           // Caller-supplied witness/action payload for this predicate
  fuelLimit: u64;                         // Explicitly allocated slice of declaredBounds.maxFuel
}

interface AuthEvidence {
  signatures: Array<{
    principalId: Bytes32;
    mldsa65Sig: Bytes;                    // 3,309-byte FIPS 204 signature over domain-separated txId
  }>;
  capabilityRefs: ObjectRef[];            // Capabilities consumed or exercised (must be live & unrevoked)
  authorityCutDigest?: Bytes32;           // Optional Datalog witness digest for authority-role checks at authorityHeight
}

interface TransitionIntent {
  logId: Bytes32;                         // Target log identity (prevents cross-log / fork replay)
  domainId: string;                       // Target execution & commitment domain (CR-2)
  authorityHeight: u64;                   // Pinned authority-domain height for keys, roles & revocations (CR-3)
  consumedObjects: ObjectRef[];           // Strictly unique, canonically sorted inputs to consume atomically
  readOnlyRefs: ReadOnlyRef[];            // Non-consumed supporting objects & verified foreign exports
  authEvidence: AuthEvidence;
  proposedOutputs: ProposedObject[];      // Complete successor objects (objectId derived for UTXOs or preserved for versioned)
  resourceDelta: ResourceDelta[];         // Explicit authorized mints & burns (empty for pure transfers)
  predicateInvocations: PredicateInvocation[];
  declaredBounds: {
    maxFuel: u64;                         // Total SovereignFuelMeter budget across all predicates
    maxOutputs: number;                   // u16
    maxDatumBytes: number;                // u32
    validFromHeight?: u64;
    validUntilHeight?: u64;
  };
}
```

**Canonical Transaction Identity & Signing Payload:**
```text
txId       = SHA-256("chronolog-ledger/tx/v1"     || canonicalCbor(intentWithoutSignatures))
sigPayload = SHA-256("chronolog-ledger/tx-sig/v1" || logId || len_u32be(domainId) || utf8(domainId) || txId)
```
Binding `logId` and `domainId` inside `sigPayload` ensures a signature authored for one log or branch can never be replayed on a fork or sibling domain.

---

### 2.2 Atomic Multi-Predicate Composition & Structural Elimination of Reentrancy

#### Six-Stage Deterministic Execution Pipeline

```text
TransitionIntent
  │
  ├─ 1. Structural & Bounds Precheck  (canonical CBOR, unique inputs, height window, fuel sum <= maxFuel)
  ├─ 2. Existence & Ownership-Class   (every consumed (objectId, version) live in @chronolog/prolly;
  │                                    if any consumed object is `shared`, require 'settled-sequence')
  ├─ 3. Auth, Capability & Revocation (ML-DSA-65 sigs vs authority[authorityHeight]; Datalog roles;
  │                                    capability expiry, minAuthorityHeight, revocation & attenuation)
  ├─ 4. Universal Conservation Check  (kernel-enforced U256 fungible, 1:1 NFT & capability conservation — §2.3)
  ├─ 5. Pure Predicate Validation     (each CRL predicate runs on the SAME frozen TransitionIntent view
  │                                    via crl-interpreter.wasm under SovereignFuelMeter; returns Accept | Reject)
  └─ 6. Atomic Commit or Rollback     (all pass -> single @chronolog/prolly batch commit + effect intent;
                                       any fail -> deterministic Reject(code), ZERO state change;
                                       missing CAS node / host I/O error -> FoldInterruptedError, NEVER Reject)
```

#### Concrete Composition Example: Defining Escrow Demonstration (Review §23)

Suppose Alice (Buyer) and Bob (Seller) collaboratively finalize a purchase agreement offline in an `'authored-crdt'` workspace domain, pinning its immutable snapshot digest `D_agreement`. Alice now funds an escrow in the settled resource domain in **one single atomic `TransitionIntent`**:

* **`consumedObjects`:** Alice's owned coin `(coin_A, 0)` holding `1,050 USD`.
* **`readOnlyRefs`:** Immutable `AgreementSnapshot` object (`digest = D_agreement`) and immutable `FeeSchedule` object (`fee = 50 USD`).
* **`authEvidence`:** Alice's ML-DSA-65 signature over `sigPayload`.
* **`proposedOutputs`:**
  1. `output[0]` (`owned` by `predicate: escrowPredicate`): `1,000 USD`, datum `{ buyer: Alice, seller: Bob, arbiter: Carol, documentDigest: D_agreement, timeoutHeight: H + 1000 }`.
  2. `output[1]` (`owned` by `principal: FeeCollector`): `50 USD`.
  3. `output[2]` (`immutable` receipt): `0` resources, datum `{ kind: 'EscrowFundedReceipt', escrowId: objId(txId, 0), documentDigest: D_agreement, amount: 1000 }`.
* **`predicateInvocations`:**
  * `escrowInitPredicate` validates `output[0]`'s initial datum against `D_agreement` and checks `timeoutHeight > currentHeight`.
  * `feePolicyPredicate` validates `output[1]` pays `>= FeeSchedule.fee` and `output[2]` records the matching `documentDigest`.

**Why Mutable Reentrancy Is Eliminated by Construction:**
* Both `escrowInitPredicate` and `feePolicyPredicate` inspect the **exact same immutable proposed transition** `(consumedObjects, readOnlyRefs, proposedOutputs, resourceDelta, txContext)`.
* Predicates have **no** write syscalls, **no** synchronous contract-to-contract calls, **no** mutable callbacks, and **no** access to half-mutated intermediate state.
* Therefore, neither classic reentrancy nor read-only reentrancy can occur, predicate order is irrelevant (predicates can even be evaluated in parallel), and rollback is trivial because state is committed only after every stage succeeds.

---

### 2.3 The Universal Conservation Checker

The Universal Conservation Checker executes **unconditionally in the resource kernel** (Stage 4), completely independent of `CRL` predicate code—even when every invoked predicate carries a Lean 4 proof certificate (`nanoda-lean4.wasm`).

For any `TransitionIntent` `tx` evaluated against live state `S`:

1. **Existence & Single-Consumption Exclusivity:**
   * All refs in `tx.consumedObjects` are pairwise distinct.
   * For every `r ∈ tx.consumedObjects`, `S.liveObjects.get(r.objectId)` exists with `obj.version === r.version` and `obj.ownership.kind !== 'immutable'`.
   * Every `proposedOutput` with versioned continuity (`v + 1`) corresponds 1-to-1 with a consumed object at `(objectId, v)`.

2. **Exact Fungible Conservation (per `ResourceId` $a$):**
   Let:
   * $C(a) = \sum_{o \in \text{consumed}} \text{amount}(o, a)$
   * $O(a) = \sum_{o \in \text{outputs}} \text{amount}(o, a)$
   * $M(a) = \sum_{d \in \text{resourceDelta}} d.\text{mintFungible}(a)$ (each term backed by a valid, unrevoked `MintCap` covering $a$ with $d.\text{mintFungible}(a) \le \min(\text{cap.remaining}, \text{cap.maxPerTx})$ and, if `supplyPolicy === 'capped'`, checked against the domain's `shared` supply tracker)
   * $B(a) = \sum_{d \in \text{resourceDelta}} d.\text{burnFungible}(a)$ (each term backed by a valid, unrevoked `BurnCap` covering $a$)

   All additions use **checked `U256`** arithmetic (any overflow rejects deterministically with `conservation:u256_overflow`). For every `ResourceId` $a$ occurring in inputs, outputs, or deltas:
   $$C(a) + M(a) = O(a) + B(a)$$
   Any mismatch rejects deterministically with `conservation:fungible_mismatch`. Any entry with `fungibleAmount === 0` rejects with `conservation:zero_dust`.

3. **Exact Non-Fungible 1-to-1 Preservation (per `ResourceId` $a$):**
   Let $N_{\text{in}}(a)$, $N_{\text{out}}(a)$, $N_{\text{mint}}(a)$, and $N_{\text{burn}}(a)$ be the respective token-ID sequences for resource $a$. The checker enforces:
   * No duplicate `TokenId` inside any of the four sets (`conservation:duplicate_nft`).
   * $N_{\text{in}}(a) \cap N_{\text{mint}}(a) = \emptyset$, and every $t \in N_{\text{mint}}(a)$ is proven absent from the domain's historical minted-NFT set and backed by a valid `MintCap`.
   * $N_{\text{burn}}(a) \subseteq N_{\text{in}}(a)$ and backed by a valid `BurnCap`.
   * Exact set equality:
     $$(N_{\text{in}}(a) \setminus N_{\text{burn}}(a)) \cup N_{\text{mint}}(a) = N_{\text{out}}(a)$$

4. **Capability Conservation:**
   * Every `Capability` with a `quantitativeCap` that is exercised by $u > 0$ (`SpendCap` spend, `MintCap` mint, `BurnCap` burn) or delegated to child capabilities $c_1, \dots, c_m$ **must** appear in `consumedObjects` (never merely read-only, preventing concurrent cap replay) and must satisfy:
     $$u + \sum_{i=1}^{m} c_i.\text{remaining} \le \text{parent.remaining}$$
     with exact checked `U256` arithmetic and strict monotonic attenuation (§1.4). No `TransitionIntent` may fabricate a new `Capability` out of thin air except at domain genesis or via an explicitly authorized `DelegateCap` / issuer root capability.

---

## 3. Selective Coordination & Bounded Escrow Allowances for Eventual Domains

### 3.1 Selective Coordination: Ownership Certification vs. Ordered Consensus

Chronolog's three `DomainOrderingMode` values (`CR-4`) map directly onto resource contention:

| Pattern | `OwnershipClass` Touched | `DomainOrderingMode` | Agreement Mechanism | Offline / Parallelism |
| :--- | :--- | :--- | :--- | :--- |
| Definitions, receipts, docs | `immutable` (read-only) | Any | None (content-addressed / prolly proof) | Full offline reads |
| Ordinary transfers, coin merges, bilateral escrows | `owned` only (+ `immutable` reads) | `'causal-object'` | **Ownership certification** (single-round quorum cert over `(objectId, version) -> txId`) | Parallel across disjoint objects; zero global order needed |
| Order books, pools, auctions, capped minting | $\ge 1$ `shared` object | `'settled-sequence'` | **Ordered consensus** (`DomainSettlementTracker`: Malachite BFT / Raft) | Serialized per domain batch |
| Offline/agent micro-spends, local budgets | Local spend inside carved `EscrowAllowance` | `'authored-crdt'` | Local conservation until parent close/settlement | Full offline authoring; explicit reconciliation risk (§3.3) |

#### Ownership Certification Protocol (`'causal-object'`)
For a `TransitionIntent` `tx` consuming only `owned` objects:
1. The owner signs `tx` and broadcasts it to the domain's certification committee (weighted ML-DSA-65 validators, `CR-7`).
2. Each honest validator independently validates Stages 1–5 (§2.2) against its verified view of the input objects, checks that it has **not** previously signed a lock for any `r ∈ tx.consumedObjects` with a different `txId' ≠ tx.txId`, durably persists the lock `(r.objectId, r.version) -> tx.txId`, and returns a partial ML-DSA-65 vote over `(logId, domainId, txId)`.
3. Once partial votes reach quorum weight $> \frac{2}{3} W$, they assemble into a compact binary CBOR **`ConsumptionCertificate`** (`CR-7`), which constitutes `CertifiedFrontier` evidence (`CR-4`, Spec `01`) closing consumption of every `r ∈ tx.consumedObjects`.
4. By weighted quorum intersection, if Byzantine weight is $< \frac{1}{3} W$, no two conflicting transactions consuming the same `(objectId, version)` can both obtain valid `ConsumptionCertificate`s; any equivocating validator produces self-contained `EquivocationEvidence`.
5. Independent transfers (`Alice -> Bob` and `Carol -> Dave`) execute and certify completely concurrently, forming a causal object DAG with **zero global ordering bottleneck**.

---

### 3.2 `EscrowAllowance`: Bounded-Counter Delegation to Eventual Domains

To support genuine economic activity on offline devices, autonomous agents, and `'authored-crdt'` collaborative domains without requiring online round-trips per action, an owner carves a fungible resource into one or more **disjoint `EscrowAllowance`** allocations (adapting the bounded-counter / escrow CRDT pattern to adversarial participants):

```ts
// Working schema
interface EscrowAllowanceDatum {
  allowanceId: Bytes32;           // Stable ObjectId of the locked allowance object in parentDomainId
  parentDomainId: string;         // Settled or certified resource domain holding the backing funds
  targetDomainId: string;         // Eventual ('authored-crdt') domain or offline device scope
  grantorPrincipalId: Bytes32;
  delegatePrincipalId: Bytes32;   // Single device/agent key authorized to sign local spends
  resourceId: Bytes32;
  budget: U256;                   // Exact ceiling locked in this object's resourceBundle (budget == resources[resourceId])
  expiryHeight: u64;              // Parent domain height after which grantor may reclaim unspent balance
  reconciliationPolicy:
    | { kind: 'recipient-bears-offline-risk' }
    | { kind: 'bond-underwritten'; bondObjectId: Bytes32; maxUnderwritten: U256 };
}

interface LocalAllowanceSpend {
  allowanceId: Bytes32;
  localSeq: u64;                  // Strictly monotonic 1, 2, 3, ... per delegatePrincipalId
  prevSpendHash: Bytes32;         // Hash chain binding full prior spend prefix (Bytes32(0) for localSeq === 1)
  recipientPrincipalId: Bytes32;
  amount: U256;                   // Strictly > 0
  remainingAfter: U256;           // Must equal prevRemaining - amount (checked U256)
  memoDigest?: Bytes32;
  delegateSig: Bytes;             // ML-DSA-65 signature by delegatePrincipalId
}
```

#### Four-Phase Allowance Lifecycle
1. **Carve (Parent Domain):** Grantor submits a `TransitionIntent` on `parentDomainId` consuming an owned coin of value $V \ge \sum_{i=1}^k B_i$ and creating $k$ disjoint `EscrowAllowance` objects (one per offline device or agent, each holding exact locked budget $B_i$, plus change $V - \sum B_i$). Because each device holds its own disjoint `allowanceId` and `budget`, **honest offline devices never contend with one another**.
2. **Local Spend (Offline / Eventual Domain):** The delegate signs a sequential `LocalAllowanceSpend` chain inside `targetDomainId` (or directly peer-to-peer). Any recipient or replica verifies the chain from `localSeq = 1` and enforces exact local conservation:
   $$\sum_{j=1}^{n} \text{spend}_j.\text{amount} + \text{spend}_n.\text{remainingAfter} = \text{budget}$$
3. **Settle / Reconcile (Parent Domain):** Either the delegate or any recipient submits the verified `LocalAllowanceSpend` chain in a parent-domain `TransitionIntent` consuming `(allowanceId, v)` to materialize concrete owned outputs on `parentDomainId` for every recipient in the chain, and either emit an updated allowance `(allowanceId, v + 1)` with the remaining unspent budget or close it completely.
4. **Reclaim on Expiry (Parent Domain):** Once `parentDomainHeight >= expiryHeight` (plus any configured dispute/settlement grace window), the grantor can submit a reclaim transition consuming `(allowanceId, v)` to recover any unspent remainder after honoring all already-submitted valid spend receipts.

---

### 3.3 Explicit Adversarial Equivocation & Reconciliation Risk Model

Unlike cooperative CRDT databases, mutually distrustful devices can attempt to **equivocate offline**: a malicious `delegatePrincipalId` holding a `100 USD` allowance can sign two conflicting forks at `localSeq = 1`—one paying Merchant A `100 USD` and another paying Merchant B `100 USD`—while both merchants are offline.

The protocol enforces three hard guarantees and an explicit risk-assignment boundary:

1. **Global Conservation Never Breaks:** The locked `EscrowAllowance` object on `parentDomainId` holds strictly `100 USD`. No matter how many conflicting offline spend chains the delegate signs, the Universal Conservation Checker (§2.3) guarantees total settled outputs on `parentDomainId` **never exceed `budget = 100 USD`**. Supply inflation is structurally impossible.
2. **Objective, Publicly Verifiable Equivocation Proof:** Any pair of validly signed `LocalAllowanceSpend` records `(s_1, s_2)` from the same `delegatePrincipalId` for the same `allowanceId` with `s_1.localSeq === s_2.localSeq` and `s_1 !== s_2` (or incompatible `prevSpendHash` chains) constitutes a self-contained **`AllowanceEquivocationProof`**.
3. **Who Bears Double-Spend / Reconciliation Risk:**

| Settlement State of the Spend | `ClaimEvidence.stability` (Spec `01`) | Who Bears Offline Equivocation Risk? | Protocol Resolution |
| :--- | :--- | :--- | :--- |
| **Uncertified offline spend receipt** (`recipient-bears-offline-risk`) | `'provisional'` | **The accepting counterparty (recipient/merchant)** | Acceptable only up to the merchant's own `AcceptancePolicy` offline credit limit. When the two conflicting chains race to `parentDomainId`, the first chain closed by ownership certification / domain settlement wins; the losing receipt rejects with `allowance:already_consumed`. |
| **Uncertified offline spend receipt** (`bond-underwritten`) | `'provisional'` (with bond dependency) | **The grantor / bond underwriter** (up to `maxUnderwritten`) | Presenting `AllowanceEquivocationProof` on `parentDomainId` unlocks the pre-locked `bondObjectId` to compensate the defrauded recipient up to `min(loss, maxUnderwritten)`. |
| **Closed by Ownership Certification (`'causal-object'`) or Domain Settlement (`'settled-sequence'`)** | `'prefix'` | **Zero double-spend risk** (under domain's `< 1/3` Byzantine fault model) | Consumption of `(allowanceId, v)` is closed unambiguously; subsequent conflicting spends cannot settle. Submitting `AllowanceEquivocationProof` still records delegate compromise in `authority` to revoke remaining capabilities. |

---

## 4. Economic Interpretation of Forks, Issuance & Redemption

### 4.1 Preserving Unrestricted Forkability Without Corrupting External Claims

Chronolog's fork model (`docs/FORKS.md`) guarantees that any participant can fork any log (`branchId ≠ parentId`) with an authenticated fork origin and perform an unrestricted genesis rewrite. That property is vital for local-first sovereignty, software evolution, forensic auditing, and disaster escape hatches—and **must remain unrestricted**.

However, **general-purpose forkability and preservation of externally redeemable economic claims are separate guarantees.** Reproducing a balance sheet on a child branch never automatically entitles holders of child balances to redeem collateral, fiat, goods, or bridge escrows controlled by the parent log's redemption authority.

---

### 4.2 Five Distinct Economic Identities

Every economic asset lifecycle separates five concepts that conventional blockchains conflate:

| Identity | Definition | Where It Lives | Changes on Unrestricted Fork? |
| :--- | :--- | :--- | :--- |
| **1. `ResourceId`** | Cryptographic asset identifier `SHA-256("chronolog-ledger/resource/v1" \|\| originLogId \|\| originDomainId \|\| issuerPrincipalId \|\| salt)` | Immutable `ResourceDescriptor` | **No** for copied descriptors; **Yes** (`originLogId = branchId`) for any newly minted child asset |
| **2. `ResourceRepresentation`** | Concrete `VersionedObject` records holding fungible/NFT balances in a domain's `@chronolog/prolly` tree | `(logId, domainId)` state tree | **Yes** — child branch holds a separate representation under `branchId` |
| **3. `IssuanceAuthority`** | The principal(s), Datalog policy, or `MintCap` holder authorized to issue canonical units and sign `MigrationDirective`s | Origin `authority` domain & `MintCap` objects | Controlled by the issuer's ML-DSA-65 keys, independent of arbitrary third-party forks |
| **4. `RedemptionAuthority`** | Off-log custodian, legal issuer, parent settlement vault, or counterparty honoring `ResourceRepresentation` for external value | External policy / parent vault contract / counterparty `AcceptancePolicy` | **Never** automatically transfers to a child fork |
| **5. `RecognizedSettlementHistory`** | The exact `(logId, domainId, genesisHash, settlementPolicy, recoveryRules)` recognized by a `RedemptionAuthority` or verifier | `AcceptancePolicy` (Spec `01`) | Remains pinned to `parentId` unless explicitly updated by an **Authorized Migration** |

---

### 4.3 Five-Way Classification of Fork & Continuity Operations

| Operation | `branchId` vs `parentId` | Purpose | Effect on Parent `RedemptionAuthority` | Required Authorization |
| :--- | :--- | :--- | :--- | :--- |
| **1. Application Fork** | `branchId ≠ parentId` | Independent software/reducer evolution, feature branching, private customization | **None.** Child representations carry zero claim on parent redemption. | Anyone (unrestricted Chronolog fork) |
| **2. Audit Fork** | `branchId ≠ parentId` | Reproducing historical state, regulatory audit, dry-running `CRL` upgrades or counterfactuals | **None.** Simulation / inspection only; non-redeemable. | Anyone (unrestricted Chronolog fork) |
| **3. Economic Fork** | `branchId ≠ parentId` | Deliberate community split creating independently valued successor assets | **None** on parent's `RedemptionAuthority`. Parent and child assets trade and settle strictly under independent market / counterparty `AcceptancePolicy` recognition. | Anyone (economic value determined solely by voluntary recognition) |
| **4. Authorized Migration** | `branchId ≠ parentId` | Planned transition of canonical economic recognition to a successor log (e.g., cryptographic suite upgrade or domain consolidation) | **Transfers recognition** from `parentId` to `branchId` cleanly at an exact `cutoffFrontier`, terminating recognition of post-cutoff `parentId` state to prevent double redemption. | Authenticated **`MigrationDirective`** signed by the `IssuanceAuthority` / `RedemptionAuthority` and accepted by verifier `AcceptancePolicy` |
| **5. Settlement Recovery** | **Same `logId`** (`branchId === parentId`) | Recovering liveness after permanent validator loss (`>= 1/3` keys lost) via pre-committed Chronolog takeover / recovery fence (`CR-4`, Spec `02`) | **Preserves recognition seamlessly** because the recovery rule was committed *ex ante* in the domain's genesis/governance policy and binds the existing `logId`. | Pre-committed recovery authority executing a takeover fence in `DomainSettlementTracker` |

#### Working Schema for `MigrationDirective`
```ts
// Working schema
interface MigrationDirective {
  resourceIds: Bytes32[];
  fromLogId: Bytes32;
  fromDomainId: string;
  cutoffFrontier: CertifiedFrontier;    // Exact parent InputFrontier + ExecutionFrontier where parent recognition freezes
  toLogId: Bytes32;
  toDomainId: string;
  toGenesisHash: Bytes32;               // Must match fork origin committing cutoffFrontier
  effectiveAtAuthorityHeight: u64;
  authoritySignatures: Array<{ principalId: Bytes32; mldsa65Sig: Bytes }>;
}
```

### 4.4 Normative Fork Non-Redemption Rule

> **Rule (Fork Non-Redemption):** An unrestricted Chronolog fork (`branchId ≠ parentId`) may reproduce any parent balance sheet for auditing, experimentation, or independent community continuation, but **never** automatically mints externally redeemable claims against `parentId`'s `RedemptionAuthority`. Every `CertifiedExport` (Spec `06`) cryptographically binds `(logId, domainId, CertifiedFrontier)` into its statement; a `RedemptionAuthority` verifies `export.logId` against its `RecognizedSettlementHistory` and accepts a different `branchId` **only** upon verifying an explicit `MigrationDirective` that simultaneously bounds recognition of `parentId` at `cutoffFrontier`.

---

## 5. Wallet & UX Ergonomics (Account-Shaped Views over Versioned Objects)

End-users expect simple balances ("You have 1,250 USD"), not manual UTXO management. `chronolog-ledger` layers account-shaped wallet views cleanly on top of versioned objects using Chronolog's existing reactive view primitives (`createViewStore`, `createLiveView`, and `@chronolog/prolly` prefix scans), preserving strict structural linearity underneath.

### 5.1 Evidence-Partitioned Aggregated Balances

The wallet indexes all live objects in a domain owned by `principalId` (or controllable via an owned `SpendCap` / `EscrowAllowance`) and exposes an account-shaped summary partitioned by `ClaimEvidence` (Spec `01`):

* **`confirmedBalance(resourceId)`:** Sum of `owned` objects whose creating transitions satisfy the wallet's confirmation `AcceptancePolicy` (`stability === 'prefix'`).
* **`provisionalBalance(resourceId)`:** Net delta of locally authored or uncertified incoming/outgoing transitions (`stability === 'provisional'`).
* **`escrowedBalance(resourceId)`:** Funds locked in active `EscrowAllowance`s or predicate-owned escrows (surfaced separately with expiry heights and counterparties so locked funds are never confused with freely spendable cash).
* **`spendableObjects(resourceId)`:** Live object list and fragmentation count (`N_live`) driving automatic coin selection and background hygiene.

### 5.2 Deterministic Coin Selection & Parallel Spending

When an application calls a high-level wallet API (e.g., `wallet.transfer({ to, resourceId, amount })` or `wallet.fundEscrow(...)`):

1. **Coin Selection Strategy:**
   * *Exact-match fast path:* Prefer a single owned object with `amount === target` (eliminates change output).
   * *Bounded subset / Branch-and-Bound:* Select the minimal set of confirmed objects minimizing excess change while staying within `domain.maxInputsPerTx`.
   * *Consolidation-opportunistic:* When `N_live` exceeds a configurable high-water mark (e.g., `> 16` small objects), opportunistically fold 1–2 small dust-adjacent objects into the payment's `consumedObjects` to keep object counts bounded.
2. **Parallel Multi-Device & Concurrent Payments:**
   * Unlike account-nonce wallets—where two simultaneous payments from a phone and laptop collide on `nonce = k`—a wallet maintaining a small pool of owned coins (e.g., 2–4 active coin objects) or per-device carved `EscrowAllowance`s (§3.2) selects disjoint `consumedObjects` for concurrent intents and certifies them **in parallel** with zero contention.
3. **Witness Assembly & Local Dry-Run:**
   * The wallet builder automatically fetches minimal `@chronolog/prolly` inclusion proofs for `consumedObjects` and `readOnlyRefs` (Spec `05`), pins `authorityHeight`, runs every `CRL` predicate locally in `crl-interpreter.wasm` (Spec `04`) to catch rejections before network submission, and signs `sigPayload` once with ML-DSA-65.

### 5.3 Automatic Background Object Merging & Change Hygiene

* **Zero-Contention Consolidation:** Whenever `N_live(resourceId)` exceeds the wallet's consolidation threshold, the wallet proposes a self-transfer `TransitionIntent` consuming up to `K_max` small owned objects and emitting a small target pool (e.g., 1 primary object + optional small-denomination reserve for parallel spends). Because it touches only `owned` objects, consolidation completes in a single `'causal-object'` round-trip without touching any `shared` domain consensus queue.
* **Dust Avoidance:** Because the kernel forbids `amount === 0` (`conservation:zero_dust`), the wallet folds sub-threshold change back into an existing denomination or fee budget rather than proliferating tiny fragments.

---

## 6. Formal Verification Obligations (Lean 4 & TLA+)

Every safety invariant in this specification maps to an explicit machine-checked proof obligation split cleanly by verification domain: **Lean 4** proves deterministic state-transition, conservation, authorization, and fork-isolation theorems over the executable reference semantics (Spec `04`), while **TLA+** proves distributed concurrency, quorum-intersection, and equivocation-accountability properties across asynchronous Byzantine replicas.

### 6.1 Core Theorems

#### Theorem 1 — Universal Conservation (`Lean 4`)
> **Statement:** For every well-formed domain state `S`, every `TransitionIntent` `tx`, and every `ResourceId` `a`: if `step(S, tx) = .ok S'`, then:
> 1. *(Fungible)* $\text{totalFungible}(S', a) + \text{authorizedBurn}(tx, a) = \text{totalFungible}(S, a) + \text{authorizedMint}(tx, a)$ in exact $\mathbb{N}$ (with all intermediate sums proven `< 2^{256}`).
> 2. *(Non-Fungible)* $\text{liveNfts}(S', a) = (\text{liveNfts}(S, a) \setminus \text{burnedNfts}(tx, a)) \cup \text{mintedNfts}(tx, a)$ with $\text{liveNfts}(S, a) \cap \text{mintedNfts}(tx, a) = \emptyset$ and $\text{burnedNfts}(tx, a) \subseteq \text{liveNfts}(S, a)$.
> 3. *(Predicate Independence)* Properties (1) and (2) hold universally for **all** `CRL` predicate ASTs `p` without any assumption on `p`'s semantics.

#### Theorem 2 — Unique Consumption / No Double-Spend (`Lean 4` + `TLA+`)
> **Statement (Local — Lean 4):** For every valid domain transition trace $S_0 \xrightarrow{tx_1} S_1 \dots \xrightarrow{tx_n} S_n$, if `(objectId, version) ∈ tx_i.consumedObjects` and `(objectId, version) ∈ tx_j.consumedObjects`, then $i = j$. Furthermore, no `immutable` object ever appears in `consumedObjects` of an accepted transition.
>
> **Statement (Distributed — TLA+):** Under weighted validator committee `V` with total weight $W$ and Byzantine faulty weight $f < W/3$ (`CR-7`), no two honest replicas ever accept conflicting `ConsumptionCertificate`s (`'causal-object'`) or settled batches (`'settled-sequence'`) consuming the same `(objectId, version)` in distinct transactions `tx_1 ≠ tx_2`.

#### Theorem 3 — Authorization, Capability Attenuation & Atomic Rollback (`Lean 4`)
> **Statement:**
> 1. *(Authorization Soundness)* If `step(S, tx) = .ok S'`, then: (a) every consumed `owned` object satisfies its `PrincipalOrPredicate` owner under `authority(tx.authorityHeight)` (valid ML-DSA-65 signature, satisfied Datalog role, active unrevoked `SpendCap`/`ReleaseCap`, or accepted `CRL` predicate); (b) every positive `mint` or `burn` in `tx.resourceDelta` is authorized by an active, unexpired, unrevoked `MintCap` or `BurnCap` respecting `remaining` and `maxPerTx`; and (c) every newly emitted `Capability` satisfies monotonic attenuation (`child ⊑ parent`) and quantitative conservation.
> 2. *(Deterministic Rollback & Fault Isolation)* `step` is a pure total function. Whenever `step(S, tx) = .err reason`, the resulting domain state is bit-identical to `S`. Host/storage faults (`HostFaultError` / `FoldInterruptedError`) are modeled strictly outside `step` and can never produce a deterministic `.err reason`.

#### Theorem 4 — Fork Non-Redemption (`Lean 4`)
> **Statement:** Let `P` be a `RedemptionAuthority` acceptance policy recognizing `(parentId, domainId, genesis_parent)`, and let `branchId ≠ parentId` be any unrestricted Chronolog fork of `parentId` (including arbitrary genesis rewrites of `ResourceRepresentation` objects). For every reachable state `S_child` of `branchId`, no `CertifiedExport` produced solely under `branchId` satisfies `P` unless an authenticated `MigrationDirective` signed by `P`'s designated migration authority explicitly transitions `P` to `(branchId, cutoffFrontier)`—in which case no post-`cutoffFrontier` transition on `parentId` can also satisfy `P` (no double redemption across migration).

#### Theorem 5 — Escrow Allowance Budget Preservation & Accountability (`Lean 4` + `TLA+`)
> **Statement (Budget Safety — Lean 4):** For any `EscrowAllowance` carved with `budget = B` on `parentDomainId` and any arbitrary sequence of local spend chains (including conflicting/equivocating chains signed by a compromised `delegatePrincipalId`), total settled parent-domain payouts materialized from that allowance satisfy $\text{settledPayouts} \le B$, and upon final close/reclaim $\text{settledPayouts} + \text{reclaimedByGrantor} = B$.
>
> **Statement (Disjoint Progress & Equivocation Detection — TLA+):** Disjoint per-device allowances never block one another while offline; if a single `delegatePrincipalId` signs two conflicting `LocalAllowanceSpend` receipts at the same `(allowanceId, localSeq)`, any honest observer receiving both receipts deterministically constructs a valid `AllowanceEquivocationProof` that is accepted by `parentDomainId`.

### 6.2 Verification Matrix

| Theorem | Scope | Tool | Key Assumptions | Target Phase |
| :--- | :--- | :--- | :--- | :--- |
| **T1 — Universal Conservation** | Single-domain transitions (all predicates) | Lean 4 | Checked `U256` arithmetic; canonical sorting | Phase 0–1 |
| **T2a — Local Unique Consumption** | Single-domain trace | Lean 4 | `@chronolog/prolly` map correctness | Phase 0–1 |
| **T2b — Distributed Exclusivity** | `'causal-object'` certs + `'settled-sequence'` | TLA+ | Weighted BFT `f < W/3`, durable validator locks, unforgeable ML-DSA-65 | Phase 1 & 4 |
| **T3 — Auth, Attenuation & Rollback** | Single-domain transitions | Lean 4 | Pinned `authorityHeight`, unforgeable ML-DSA-65, total `CRL` evaluator | Phase 0–1 |
| **T4 — Fork Non-Redemption** | Cross-branch & `MigrationDirective` | Lean 4 | Collision-resistant SHA-256 `logId` binding in `CertifiedExport` | Phase 1 |
| **T5 — Allowance Budget & Equivocation** | Offline spend + parent reconciliation | Lean 4 + TLA+ | Locked parent `EscrowAllowance`, unforgeable ML-DSA-65 | Phase 2 |

---

## 7. Cross-Specification Interfaces

* **Upstream Chronolog (`00-CHRONOLOG-REFACTORS.md`):** Requires `CR-2` (domain-isolated state commitments), `CR-3` (32-byte `principalId` + `@chronolog/prolly`), `CR-4` (`InputFrontier`/`ExecutionFrontier`/`CertifiedFrontier` + `'causal-object'`/`'settled-sequence'`/`'authored-crdt'`), `CR-5` (`ClaimEvidence` + `AcceptancePolicy`), and `CR-7` (binary CBOR quorum certs & `EquivocationEvidence`).
* **Evidence (`01-COMPUTATION-AND-EVIDENCE.md`):** Wallet confirmation states, offline allowance risk boundaries, and `RedemptionAuthority` recognition are expressed solely as `AcceptancePolicy` predicates over `ClaimEvidence`.
* **Time & Recovery (`02-TEMPORAL-SEMANTICS.md`):** `TemporalBound.expiresAtHeight` and `EscrowAllowance.expiryHeight` bind to domain/authority heights (never spoofable local clocks); Settlement Recovery uses pre-committed takeover fences.
* **Execution (`04-EXECUTABLE-TRANSITION-SEMANTICS.md`):** Defines the `CRL` AST, `crl-interpreter.wasm`, `SovereignFuelMeter` schedule, and Lean 4 executable semantics invoked in Stage 5 (§2.2).
* **State & Witnesses (`05-AUTHENTICATED-STATE-AND-WITNESSES.md`):** Defines the exact `@chronolog/prolly` key layout for live objects, tombstones/versions, minted-NFT registries, and compact inclusion/absence witnesses for stateless verification.
* **Composition (`06-COMPOSITION-AND-MINIMAL-CORE.md`):** Defines `CertifiedExport` statements referenced in `readOnlyRefs` and `MigrationDirective`, and exercises this entire model in the Phase 0–2 Sharpest Minimal Core escrow demonstration.
