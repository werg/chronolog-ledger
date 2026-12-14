# 03 — Resources and Authority

**Status:** Active Foundational Specification (Working Draft — Pass 2, addressing all P0/P1/P2 findings from [2026-12-13-gpt-astra-6.3-review-pass2.md](../reviews/2026-12-13-gpt-astra-6.3-review-pass2.md); no wire tags are frozen prior to Phase 0 Lean 4 + TypeScript golden conformance vectors)  
**Central Question:** *What constitutes ownership, exclusive consumption, conservation, bounded authority, sound escrow settlement, and economic forks?*  
**Sole Canonical Owner Of (per [Spec 00 §2.1](00-CHRONOLOG-REFACTORS.md)):** `ResourceId`, `ResourceDescriptor`, `ObjectRef`, `OwnershipGuard`, `VersionedObject`, `CapabilityPayload`, the contents of the ledger's seven tables (the topic's storage, `LedgerStateJson`, and the tree layout are Spec 05's), `ConsumedMarker`, `ExportMarker`, `SupplyRecord`, `IntentBody`, `ProposedIdentity`, `ProposedObject`, `TransitionIntent`, `EscrowDatum`, `EscrowRedeemer`, the Universal Conservation Checker, and the six-stage transition kernel (`executeTransition`, `packages/ledger-program/src/kernel.ts`). All other specifications (`01`, `02`, `04`, `05`, `06`) MUST import these schemas rather than redefining them. Code types live in `packages/core/src/types.ts`.

---

## 1. Resource-Oriented Hybrid Object Model (Path B Core)

### 1.1 Why Versioned Capability Objects Fit Chronolog Better Than Account-Nonce Ledgers

Global account-nonce ledgers assume a single total transaction order over a shared mutable balance map. That assumption conflicts directly with Chronolog's core strengths: local-first offline authoring, per-domain topics and state, replayable authenticated input cuts, and per-domain finality ([Spec 00 §3](00-CHRONOLOG-REFACTORS.md)).

A **hybrid versioned capability-object / extended-UTXO model** aligns natively with Chronolog:

| Property | Global Account-Nonce Ledger | Pure UTXO | Hybrid Versioned Capability Objects (Path B) |
| :--- | :--- | :--- | :--- |
| **Linearity & conservation** | Runtime balance-map invariant across global state | Structural (single-use outputs) | **Structural AND kernel-enforced** across both linear UTXOs and versioned objects |
| **Offline preparation** | Fragile (account nonces serialize unrelated intents) | Natural (spend disjoint UTXOs) | **Natural** (disjoint owned objects prepare offline in parallel) |
| **Transaction dependencies** | Implicit (discovered only during sequential execution) | Explicit input references | **Explicit** (`consumedInputs` + `readOnlyRefs` form a static dependency graph) |
| **Stateless witnesses** | Requires opening large global account & nonce tables | Compact per-UTXO proofs | **The tables-tree nodes the transition reads**, and single-entry prolly proofs (§1.3, Spec `05`) |
| **Execution order** | Forces total global order on unrelated transfers | Contention on shared state | **Both `owned` and `shared` objects execute in the domain's authored order and count once in its final prefix** (§3) |
| **Formal verification** | Must reason over global mutable state & reentrancy | Clean local predicates | **State-derived pure predicates + kernel-enforced conservation & payout allocation**, zero mutable call trees |
| **Chronolog integration** | Requires a synthetic global `$assets` partition across domains | Signed consumption facts | **Signed transitions folded by a pinned page-log reducer on the domain's `ledger` topic** (§1.3) |

**Domain Ownership Invariant:** Every resource object belongs to exactly one ledger binding `(logId, domainId)`: the page log's id and the domain whose `ledger` topic holds it. The kernel refuses an intent naming another log or domain (`intent:wrong_domain`). There is no ambient global `$assets` table cutting across domains. Cross-domain or cross-log value movement is designed to go through `CertifiedExport` statements (Spec `06`; the page-log reducer refuses export refs today, §2.2).

---

### 1.2 Phase 0–1 Profile Scope, Strict Ledger CBOR & Canonical Identifiers (`P0.2`, `P0.8`)

All canonical ledger structures in this specification use the closed **Strict Ledger CBOR** profile (`encodeLedgerCbor` / `decodeLedgerCbor`, [Spec 00 §2.3](00-CHRONOLOG-REFACTORS.md)) and the **Normative Hash Preimage Registry** ([Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)):

* **RFC 8949 Deterministic CBOR:** Definite lengths only, shortest integer encodings, unique sorted map keys, canonical round-trip equality check on decode, max depth `32`, zero floating-point types (`f16`/`f32`/`f64` or tagged floats rejected).
* **Universal `U256` fungible representation (`P0.8`):** Every fungible resource quantity across Specs `03`, `04`, `05`, and `06` is an exact unsigned 256-bit integer **`U256`**, encoded canonically as **`bstr(32)` unsigned big-endian** (no leading-zero stripping; exact 32 bytes everywhere). Every `U64` is decoded strictly as exact `bigint` (`0 .. 2^64 - 1`).
* **Binary primitives:** `PrincipalId`, `ObjectId`, `ResourceId`, `txId`, and digests are `bstr(32)`. ML-DSA-65 public keys are `bstr(1952)`; signatures are `bstr(3309)`. `CasRef` is the explicitly typed 2-element CBOR array `['cas', bstr(32)]` (rendered as `cas:sha256-<64-hex>` at JS/JSON boundaries). The ledger tables root is such a reference (§1.3).
* **Length-prefixed UTF-8 helper:** `encodeUtf8LenPrefixed(s) = uint32be(utf8ByteLen(s)) || utf8(s)`.

#### Explicit Phase 0–1 vs. Deferred Feature Profile (`P0.8`)

To keep Phase 0–1 formally verifiable and bit-identical across Lean 4, TypeScript, and `crl-interpreter.wasm` without sacrificing forward-compatible schema layout:

| Feature | Phase 0–1 Status | Canonical Commitment / Runtime Rule |
| :--- | :--- | :--- |
| **Fungible `U256` resources** | **Active** | Strictly positive `U256` (`>= 1`); zero-amount entries reject (`conservation:zero_dust`). |
| **`OwnershipGuard` (4 canonical variants)** | **Active** | `immutable`, `ownedByPrincipal`, `ownedByPredicate`, `sharedByPredicate` (§1.4). |
| **Ordered execution (final prefix of an authored-order domain)** | **Active** | Applies to **both** owned and shared objects (§3). |
| **Canonical `escrow_v1` restricted profile** | **Active** | Single-escrow shape + unencumbered payout + payout effect (§2.4). |
| **Single-level capabilities (`MintCap`/`BurnCap`/`SpendCap`/`ReleaseCap`)** | **Active** | Aggregate per-tx `U256` accounting; `delegationDepth = 0` (§1.5). |
| **Payout effects** | **Active** | An effect intention in the ledger topic, released by the closed `chronolog/effects` program in the same fact (§1.3). |
| **Non-fungible tokens (`kind: 'non-fungible'`)** | **Deferred past Phase 0–1** | No minted-NFT table exists. Any NFT descriptor/entry/delta deterministically rejects (`resource:nft_deferred`). |
| **Generalized `DelegateCap`** | **Deferred past Phase 0–1** | Any `DelegateCap` or `delegationDepth > 0` deterministically rejects (`capability:delegation_deferred`) until the formal scope-attenuation lattice is proven. |

> **Fail-Closed Projection Rule (`P0.8`):** Restricted evaluators (Phase 0–1 kernel and `crl-interpreter.wasm` ABI) MUST deterministically reject any unsupported or deferred object shape (`profile:unsupported_feature`, `resource:nft_deferred`, `capability:delegation_deferred`). They MUST NEVER silently drop, truncate, or erase authority-bearing or resource-bearing fields.

#### Principal Identity (`CR-3`, `P0.4`)
```text
principalId = SHA-256("chronolog/principal/v1" || mldsa65PubKeyBytes[1952])   // bstr(32)
```
Consistent with [Spec 00 §5.2 `CR-3`](00-CHRONOLOG-REFACTORS.md): resource ownership, capability holders and escrow participants use 32-byte `principalId`s (`principalId` in `packages/core/src/ids.ts`). A transition fact carries the full 1,952-byte ML-DSA-65 key of each required signer (`TransitionPayload.keys`, `packages/ledger-program/src/reducer.ts`); because a principal id is the hash of its key, the key proves itself and needs no directory lookup. The ledger authority is the binding's signed config (`LedgerProgramConfig`): it pins `authorityCutMs`, the authority domain's final cut (author time, ms) that intents must name, lists revoked principals and capabilities, names the scope capabilities CRL predicates see (`caps`) and caps declared statement fuel (`maxFuel`). Changing it is a rebind, a Chronolog authority act. TODO(upstream: shared authority model): read keys, roles and revocations from the log's authority domain instead of the binding config.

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

A `ResourceId` is anchored by an immutable `ResourceDescriptor` in the ledger's `definitions` table. Descriptors enter only through the binding's genesis (`genesisState`, `packages/ledger-program/src/state.ts`), which refuses a non-fungible kind (`resource:nft_deferred`), a `resourceId` that does not match the preimage above or repeats (`resource:invalid_descriptor`), and `maxSupply` set other than exactly when `supplyPolicy === 'capped'` (`resource:invalid_descriptor`):

```ts
// packages/core/src/types.ts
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
  with historical uniqueness to be tracked in a minted-NFT table, which does not exist today.

#### Object Identity & Version (`ObjectId`, `ObjectVersion`)
Every live object in a domain is uniquely addressed by `ObjectRef = { objectId: Bytes32, version: u64 }`:

1. **Fresh UTXO Form (`ProposedIdentity = { kind: 'fresh' }`):**
   * Derived strictly *after* `txId` is computed from the unsigned `IntentBody` (§2.1 — zero circularity):
     ```text
     objectId = SHA-256("chronolog-ledger/obj/v1" || txId[32] || uint32be(outputIndex))   // bstr(32)
     version  = 0n
     ```
   * Consuming `(objectId, 0n)` permanently records it in the `consumed` table and retires it.
2. **Versioned Successor Form (`ProposedIdentity = { kind: 'successor', inputIndex: u32 }`):**
   * Retains `objectId = consumedInputs[inputIndex].objectId` and strictly increments `version = consumedInputs[inputIndex].version + 1n` (checked `u64`; overflow at `2^64 - 1` rejects with `object:version_overflow`).
   * At most one proposed output in a transaction may name a given `inputIndex` (injective successor continuity; otherwise `intent:malformed_inputs`).

An output whose `(objectId, version)` is already consumed, or a fresh output whose `objectId` is live, is refused (`object:already_exists`); an `immutable` output must have version `0` (`object:invalid_version`).

Both forms obey one uniform consumption invariant: **no `(objectId, version)` pair may ever be consumed more than once in any valid domain history.**

---

### 1.3 Ledger State on a Page Log: the Tables Tree and Payout Effects (`P0.1`, `P0.17`)

The ledger runs as one pinned program on a Chronolog page log: the bundled transition kernel (`bundleLedgerReducer`, `packages/ledger-program/src/bundle.ts`) bound to the ledger domain's `ledger` topic. Chronolog orders facts, authenticates authors, folds, decides finality and checkpoints the log; the ledger contributes only the topic's content. That content is small JSON, `LedgerStateJson` (`packages/ledger-program/src/state.ts`; Spec `05` §2.1 owns its storage): the format `chronolog-ledger-state/v2`, the tables root `tables` (`cas:sha256-<hex>`), the genesis entries not yet in the tree (`pending`), and the effect intentions (`intentions`, payout effects below).

**The seven tables.** `tables` is the root of one order-keyed Chronolog prolly tree that holds all seven ledger tables. Each entry is keyed by its table name and table key and holds the record's canonical Strict Ledger CBOR. Spec `05` §2.2 owns the tree layout: the key and value strings, the domain, the chunker and the node encodings. This specification owns what each table holds:

| Table | Table key | Value |
| :--- | :--- | :--- |
| `objects` | `objectId` | `VersionedObject` (`encodeVersionedObject`) |
| `consumed` | `encodeLedgerCbor([objectId, version])` (`consumedKey`, `kernel.ts`) | `ConsumedMarker` |
| `definitions` | `resourceId` | `ResourceDescriptor` (`maxSupply` as `bstr(32)` or `null`) |
| `supply` | `resourceId` | `SupplyRecord` (each `U256` as `bstr(32)`) |
| `consumed-exports` | `exportId` | `ExportMarker` |
| `requests` | `requestKey` (§2.1) | `{ txId, outcomeDigest }` |
| `receipts` | `txId` | `{ txId, outcomeDigest }` |

`intentions` stay in the JSON beside the tree: they are the source half the closed `chronolog/effects` program reads (payout effects below). `genesisState` (`state.ts`) returns the binding's genesis objects, definitions and supply records as `pending` entries over the empty tree, so a replica's CAS needs no genesis nodes; the first accepted transition commits them.

The ledger counts no heights. A transition's position is its fact's place in the domain's authored order, `(authorTimeMs, factId)`, and the time the kernel compares with bounds and deadlines is the fact's author time (`effectiveTimeMs`).

```ts
// packages/core/src/types.ts
interface ConsumedMarker { txId: Bytes32; factId: Bytes32; authorTimeMs: U64 }   // the consuming fact
interface SupplyRecord { resourceId: ResourceId; totalMinted: U256; totalBurned: U256; circulating: U256 }
// packages/ledger-program/src/state.ts
interface ExportMarker { consumedTxId: Bytes32; consumedAtMs: bigint; sourceLogId: Bytes32; sourceDomainId: string }
```

`ConsumedMarker.authorTimeMs` and `ExportMarker.consumedAtMs` are the consuming fact's author time. The kernel writes an `ExportMarker` only for a single-use export it admitted; on a page log it admits none (§2.2), so `consumed-exports` stays empty there. The Lean model (`LedgerState`, `tableEntries`, `Resources.lean`) has the other six tables and computes the same root (`tablesRoot`), which the golden and transition-parity vectors compare.

**The ledger state commitment** is the tables root: the 32 bytes of the CAS hash of the tree's root header (`ledgerStateRoot`, `state.ts`; `cas:sha256-<hex>` in the JSON). It is the `domainStateRoot` wherever a ledger state is named: `ExecutionFrontier`, transition witnesses, `LedgerStepStatement` pre- and post-state, certified exports, and the committee's `ExecutionSignable.domainStateRoot` (Specs `05`, `06`). There is one commitment chain: the checkpoint `stateRoot` commits to the topic JSON, the JSON names the tables root, and the tables root commits to every entry. A tree with no entries still has a root header (`EMPTY_TABLES_ROOT`, Spec `05`).

**Two backings, one root.** The kernel reads and writes the tables through one interface (`LedgerTablesBackend`, `state.ts`) with two backings: the `chronolog:prolly` builtin inside the QuickJS reducer, and Chronolog's prolly as `@chronolog/peer-session` exports it, over a memory CAS, in Node (`prollyTablesBackend`, `packages/ledger-program/src/node-tables.ts`; kernel tests, witnesses, Lean parity). Both produce byte-identical roots (`conformance/prolly-parity.test.ts`). The fold charges prolly calls to the fact's fuel: funding an escrow takes 9 table calls and 50 fuel, releasing it 8 calls and 44 fuel, against the 1,000,000 fuel of a page-log fact (`conformance/prolly-parity.test.ts`).

**Witnesses and openings.** A transition witness (`chronolog-ledger-witness/v3`, `packages/runtime/src/witness.ts`) is the CAS nodes of the tables tree that the transition reads, plus the predicate programs it runs. A verifier seeds a memory CAS with exactly those nodes, re-runs the kernel from the trusted pre-root and compares the post-root; a missing node is `WITNESS_INCOMPLETE`, never a host fault. A single entry (an object version, a certified export's source object) opens with a `chronolog-prolly-proof/v1` inclusion or absence proof under the tables root (`verifyProllyProof`, `@chronolog/peer-session`; Spec `05`).

#### Payout effects (`P0.17`)

A transition that pays out (an accepted `escrow_v1` `Release` or `Refund`, §2.4) returns an `EffectIntent { slot, topic, payload }` (`kernel.ts`). The reducer stores it as `intentions[ctx.effectId(slot)] = { id, topic, payload }`; Chronolog derives the effect id from the request identity and the slot (`escrow:<escrowObjectId hex>:<version>`), so a retried request names the same effect. `topic` is `escrow.released` or `escrow.refunded`; `payload` is JSON `{ kind, txId, escrowObjectId, agreementDigest, beneficiary, resourceId, amount }` (hex digests, decimal amount).

The release is a second part of the same fact: `LedgerSession.submit` (`packages/runtime/src/ledger-session.ts`) simulates the transition, then authors one fact holding the `ledger` transition and one `effects` `release` per new intention (`effectId`, `payloadDigest`, `destination`). The closed `chronolog/effects` program, bound on the same domain, refuses a release whose intention or digest does not match, which refuses the whole fact. Chronolog hands a release out once it is final (`LedgerSession.finalRelease`). Local delivery state never affects the ledger. TODO(upstream: `createSessionEffects` over a hostless `LogSession`; `finalRelease` then returns its `VerifiedEffectRelease`).

The ledger has no outbox table: a payout's record is its effect intention, and a certified export's source table is always `objects` (Spec `06`).

---

### 1.4 Unified `OwnershipGuard` & `VersionedObject` (`P0.7`, `P0.8`)

To eliminate dual-authority ambiguity and guarantee that ordinary beneficiary payouts are genuinely unencumbered (`P0.6`, `P0.7`), every `VersionedObject` has **exactly one** canonical `OwnershipGuard` — there is **no** separate top-level `predicateRef` field on `VersionedObject`:

```ts
// packages/core/src/types.ts (no separate top-level predicateRef)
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
      domainId: string;           // Contested multi-party economic domain (authored order, final prefix)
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
  datum: CanonicalCborBytes;      // Strict Ledger CBOR, size <= min(declaredBounds.maxDatumBytes, 4096)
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
   * Consuming `(objectId, version)` requires **either** `principalId ∈ IntentBody.requiredSigners` (with a valid ML-DSA-65 signature over `sigPayload`) **or**, for each resource it holds, a `SpendCap` with `grantorPrincipalId = principalId` that names the resource, is held by a required signer, and whose `allowedRecipients` (if not `null`) cover every output carrying that resource while no resource delta names it; the cap is exercised for the resource's amount (§1.5). An input with no resources or carrying a capability cannot be spent through a `SpendCap` (`auth:missing_owner_signature`).
   * **Unencumbered Payout Guarantee (`P0.6`):** Because `ownedByPrincipal(bob)` has no hidden predicate slot, any output created with `ownership = { kind: 'ownedByPrincipal', principalId: bob }` is guaranteed spendable by Bob's ML-DSA-65 signature alone.
3. **`ownedByPredicate(predicateRef, paramsDigest, checkOnInit)`** — *Predicate-guarded single-party or bilaterally governed objects.*
   * Consuming ALWAYS requires `predicateRef` to return `Accept` in Stage 5.
   * Creating an output with `checkOnInit === true` ALWAYS requires `predicateRef` to return `Accept` in init mode in Stage 5.
4. **`sharedByPredicate(domainId, predicateRef, paramsDigest)`** — *Contested multi-party objects (escrows, registries, pools, supply trackers).*
   * `domainId` MUST equal the intent's `domainId` when the object is created (`profile:unsupported_feature`).
   * Creating an output ALWAYS requires `predicateRef` to return `Accept` in **init** mode; consuming ALWAYS requires `predicateRef` to return `Accept` in **consume** mode.
   * Any authorization by principals or roles (buyer, seller, arbiter) is checked inside `predicateRef` against `CtxSigners` (the intent's `requiredSigners`) and `CtxHasCap` (the scope capabilities in the binding config plus any `ReleaseCap` grant, §2.4).

#### Ownership Transition Matrix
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
// packages/core/src/types.ts (DelegateCap deferred past Phase 0–1)
type CapabilityKind =
  | { kind: 'MintCap'; resourceIds: Bytes32[] }
  | { kind: 'BurnCap'; resourceIds: Bytes32[] }
  | { kind: 'SpendCap'; grantorPrincipalId: Bytes32; resourceIds: Bytes32[]; allowedRecipients: Bytes32[] | null }
  | { kind: 'ReleaseCap'; targetObjectId: Bytes32 | null; boundAgreementDigest: Bytes32 | null };

interface TemporalBound {
  validFromMs: U64 | null;              // earliest fact author time (effectiveTimeMs) at which the cap may be exercised (inclusive)
  expiresAtMs: U64 | null;              // latest such author time (inclusive)
  expiresAtAuthorityCutMs: U64 | null;  // highest intent authorityCutMs (inclusive)
}

interface RevocationAnchor {
  authorityLogId: Bytes32;              // must equal the intent's logId
  revocationKey: Bytes32;               // revoked when listed in the binding config's revokedCaps
  minAuthorityCutMs: U64;               // intent authorityCutMs must be >= this
}

interface CapabilityPayload {
  capId: Bytes32;
  spec: CapabilityKind;
  quantitativeCap: {
    remaining: U256;
    maxPerTx: U256;
  } | null;
  temporalBound: TemporalBound;
  revocationAnchor: RevocationAnchor;
  delegationDepth: number;              // u8; MUST be 0 (> 0 rejects with capability:delegation_deferred)
}
```

**Exercising a capability** (`exercise` in `authorize`, `kernel.ts`; `exercise` in `Resources.lean`). A capability object may be a consumed input or a read-only reference. Uses are exercised one at a time, as they are met: each resource of each `ownedByPrincipal` input whose owner does not sign (input order, then resource order), then each resource delta, then the `ReleaseCap` grant (§2.4); the first refusal decides the code. Each exercise checks, in order:

1. The capability object is `ownedByPrincipal` by a required signer (`capability:scope_violation`).
2. `validFromMs <= effectiveTimeMs <= expiresAtMs` and the intent's `authorityCutMs <= expiresAtAuthorityCutMs`, each bound skipped when `null` (`capability:expired`).
3. `revocationAnchor.authorityLogId` equals the intent's `logId` and `authorityCutMs >= minAuthorityCutMs` (`capability:stale_authority`).
4. `revocationKey` is not in the binding config's `revokedCaps` (`capability:revoked`).
5. The amount exercised is greater than 0 (`capability:zero_amount`).
6. The aggregate rule below, when `quantitativeCap !== null`.

**Zero-amount uses (O12).** A use of a capability for an amount of 0 (a `SpendCap` over a 0-amount resource entry, a `MintCap` or `BurnCap` for a 0-amount delta, a `ReleaseCap` grant for a 0 escrow amount) is refused, whatever the cap's `quantitativeCap`. Such a use never enters `totalUsedInTx`, so a quantitatively capped capability exercised for 0 is not consumed and need not be: before this rule, the same use through a capped cap held as a read-only ref refused with `capability:missing_consumed_cap` while one through a consumed or uncapped cap reached Stage 4 (`conservation:zero_dust`). The check comes after steps 1–4 because those decide whether the signer may use the capability at all, independent of what the use is for; a holder of an expired, stale, revoked or unheld cap learns that, whatever amount it names. It comes before step 6 because the aggregate rule accounts amounts, and a refused use has none to account. The Lean model (`exercise`, `Resources.lean`) runs the same steps in the same order on the same uses; `conformance/arbiter-release-cap.test.ts` runs the zero and smallest-positive cases through the Lean oracle (`crl-oracle cap-check`) and the kernel with both CRL engines.

A capability object consumed without being exercised is not checked by these steps; only its continuation is (§1.5 aggregate rule, Stage 4). A `SpendCap` is exercised for each resource of an input it authorizes (§1.4); a `MintCap` or `BurnCap` for each resource delta whose `authorizingCapRef` names it (the cap must have the delta's direction and name its resource, else `capability:scope_violation`); a `ReleaseCap` as in §2.4.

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
   * Compute `residual = cap.quantitativeCap.remaining - totalUsedInTx(capId)`. If `residual > 0`, the capability's successor output (`identity: { kind: 'successor', inputIndex }` of the capability input) may carry the same `capId` with identical `spec`, `temporalBound`, `revocationAnchor`, `maxPerTx <= parent.maxPerTx`, and `0 < remaining <= residual`. If `residual === 0`, no output may carry `capId` (the capability retires). A consumed capability that no output continues retires, whatever its residual; an uncapped one may likewise be consumed without a successor. A successor of an uncapped capability must stay uncapped. Violations reject in Stage 4 with `conservation:capability_mismatch`, checked after fungible conservation (`checkConservation`, `kernel.ts`; `checkCapabilityOutputs`, `Resources.lean`), output by output.
3. **No Fabrication:** In Phase 0–1, no `TransitionIntent` may mint a brand-new `CapabilityPayload` out of thin air; capabilities exist only from the binding's genesis (`genesisState` refuses a repeated `capId`, `conservation:capability_mismatch`) or as residual continuations of consumed capabilities. Generalized `DelegateCap` attenuation (`child ⊑ parent`) is explicitly deferred past Phase 0–1 (`capability:delegation_deferred`).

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
          • Derive provenance.createdTxId = txId, effect slots, and receipts
```

`txId`, `sigPayload`, `freshObjectId` and `agreementDigest` are in `packages/core/src/ids.ts` and `types.ts`. A required signer signs the UTF-8 bytes of the 64-character lowercase hex text of `sigPayload`, not its 32 raw bytes (`signedMessage`, `kernel.ts`); agreement parties sign the hex text of `agreementDigest` the same way. The digests are unchanged. TODO(upstream: `chronolog:crypto` `verifyMLDSA65` over `Uint8Array` messages); then signers sign the raw digest bytes again, a deliberate preimage change.

#### Exact Canonical Schemas (Sole Owner: Spec 03)

```ts
// packages/core/src/types.ts
type ProposedIdentity =
  | { kind: 'fresh' }
  | { kind: 'successor'; inputIndex: number }; // u32 index into IntentBody.consumedInputs

interface ProposedObject {
  identity: ProposedIdentity;
  ownership: OwnershipGuard;
  resources: ResourceEntry[];          // Canonically sorted by resourceId, strictly positive U256, unique
  datum: CanonicalCborBytes;           // Strict Ledger CBOR (may contain output references, below)
  capability: CapabilityPayload | null;
}

type ReadOnlyRef =
  | { kind: 'object'; objectRef: ObjectRef }                 // must be live and not also consumed
  | { kind: 'certified-export'; certifiedExportId: Bytes32 }; // Spec 06 exportId; refused on a page log (§2.2)

interface ResourceDelta {
  resourceId: Bytes32;
  direction: 'mint' | 'burn';
  fungibleAmount: U256;                // Strictly > 0 (bstr(32))
  authorizingCapRef: ObjectRef;        // A consumed input if quantitatively capped, else a consumed input or read-only ref
}

type PredicateTarget =
  | { kind: 'input'; index: number }          // u32 index into consumedInputs
  | { kind: 'output'; index: number }         // u32 index into proposedOutputs
  | { kind: 'resourceDelta'; index: number }; // u32 index into resourceDeltas

interface TargetedRedeemer {
  target: PredicateTarget;             // In RequiredPredicates order (inputs, outputs, deltas, each by index); Stage 5b
  redeemer: CanonicalCborBytes;        // Caller-supplied witness/action payload
  fuelLimit: u64;                      // Allocated slice of declaredBounds.maxFuel
}

interface IntentBody {
  logId: Bytes32;                      // Target log identity (prevents cross-log / fork replay)
  domainId: string;                    // Target ledger domain; must equal the binding's domainId
  authorityCutMs: U64;                 // Authority domain's final cut (author time, ms); must equal the binding config's authorityCutMs
  requiredSigners: Bytes32[];          // Strictly sorted, unique PrincipalIds (fixes signer set in unsigned body!)
  consumedInputs: ObjectRef[];         // Strictly sorted by (objectId, version), unique
  readOnlyRefs: ReadOnlyRef[];         // Non-consumed supporting objects (capabilities, records)
  proposedOutputs: ProposedObject[];   // Ordered successor / fresh objects
  resourceDeltas: ResourceDelta[];     // Explicit authorized mints & burns (empty for pure transfers)
  redeemersByTarget: TargetedRedeemer[]; // ONLY redeemers — NEVER caller-selected predicate code!
  declaredBounds: {
    maxFuel: u64;                      // CRL statement fuel; >= Σ fuelLimit and <= the binding config's maxFuel
    maxOutputs: number;                // u16
    maxDatumBytes: number;             // u32
    validFromMs: U64 | null;           // the fact's effectiveTimeMs must be >= this (inclusive)
    validUntilMs: U64 | null;          // and <= this (inclusive)
  };
  commandId: Bytes32 | null;           // Optional logical retry / deduplication identifier
}

interface TransitionIntent {
  body: IntentBody;
  signatures: Bytes[];                 // Positional 1:1 ML-DSA-65 signatures (bstr(3309)) matching body.requiredSigners
}
```

**Output references in datums.** A datum map `{ kind: 'outputOrdinal', index }` names another output of the same intent; `materializeOutputs` (`kernel.ts`) replaces it after `txId` with `{ kind: 'existing', objectRef }`. A map `{ kind: 'existing', objectRef: { objectId, version } }` is kept as is. Any other shape of either map, or an ordinal out of range, refuses with `intent:malformed_inputs`. There is no TypeScript type for these maps.

#### Retry Identity & Duplicate-Command Semantics (Aligned with Chronolog's `computeIntentId`, `packages/kernel/src/codec.ts`)

In upstream Chronolog, hedged ML-DSA-65 signatures mean re-signing the exact same `UnsignedFact` produces a different outer `factId = SHA-256(unsignedFactBytes || signature)`, whereas the semantic `intentId` (`computeIntentId`) is independent of randomized signatures, outer notice headers, and relay evidence wrappers. `TransitionIntent` preserves the exact same separation:

1. **`txId` is signature-independent:** Two submissions of the identical `IntentBody` with freshly hedged ML-DSA-65 signatures have different outer `factId`s but the **exact same `txId`**, deterministic output `ObjectId`s, and the same payout effect slots (§1.3).
2. **Double-execution impossibility:** Once `txId` commits, every `r ∈ body.consumedInputs` is recorded in the `consumed` table. Any re-submission of the same `IntentBody` fails consumption exclusivity (`object:already_consumed`) unless matched first by `commandId` deduplication below.
3. **Explicit `commandId` idempotency (the ledger's `requests` and `receipts` tables):**
   * When `body.commandId !== null`, the canonical request key is `requestKey = SHA-256("chronolog-ledger/request/v1" || logId[32] || encodeUtf8LenPrefixed(domainId) || encodeLedgerCbor(body.requiredSigners) || commandId[32])` (`requestKey`, `types.ts`).
   * On accepted commit, the kernel records `requests[requestKey] = receipts[txId] = { txId, outcomeDigest }` with `outcomeDigest = SHA-256(encodeLedgerCbor(['accepted', txId]))`.
   * A later intent with the same `requestKey` and the **same `txId`** is refused in Stage 1 with `intent:duplicate_already_committed` (no state change; the original receipt stands).
   * A later intent with the same `requestKey` and a **different `txId`** is refused in Stage 1 with `intent:command_id_conflict` (preventing accidental double-spend from a retried client submitting mutated change outputs under the same `commandId`).
   * This is separate from Chronolog's own `commandId` on the fact, which `LedgerSession.submit` also sets and which names the payout effect ids (§1.3).

---

### 2.2 State-Derived Required Predicates & Authoritative 6-Stage Execution Pipeline (`P0.7`, `§4.4`)

#### State-Derived Predicate Rule (Zero Caller-Selected Predicates)

Callers **NEVER** choose which predicates execute. Before Stage 5 runs, the kernel deterministically derives the exact sorted list `RequiredPredicates(S, tx)` solely from authenticated state, proposed output ownership, and `ResourceDescriptor`s:

1. **Consumed inputs (`kind: 'input'`):** For each `i ∈ [0, consumedInputs.length)`, if `S.objects[consumedInputs[i].objectId].ownership` is `ownedByPredicate` or `sharedByPredicate`, require `(target: { kind: 'input', index: i }, predicateRef: obj.ownership.predicateRef, mode: 'consume')`.
2. **Proposed outputs (`kind: 'output'`):** For each `j ∈ [0, proposedOutputs.length)`, if `proposedOutputs[j].ownership` is `sharedByPredicate`, OR `ownedByPredicate` with `checkOnInit === true`, require `(target: { kind: 'output', index: j }, predicateRef: out.ownership.predicateRef, mode: 'init')`.
3. **Resource deltas (`kind: 'resourceDelta'`):** For each `k ∈ [0, resourceDeltas.length)`, if `S.definitions[resourceDeltas[k].resourceId].policyPredicateRef !== null`, require `(target: { kind: 'resourceDelta', index: k }, predicateRef: def.policyPredicateRef, mode: delta.direction)`.

The kernel (`requiredPredicates`, `kernel.ts`) lists them in that order: inputs, then outputs, then deltas. `redeemersByTarget` must match that list position by position: duplicate targets, too few or too many redeemers, or a target out of place are refused. Because `predicateRef` comes exclusively from authenticated state/output/descriptor records, predicate substitution is structurally impossible. The program for `escrow_v1` is built in (`ESCROW_V1_REF`, `packages/ledger-program/src/escrow.ts`); any other program must be carried in the fact (`TransitionPayload.programs`) and is found by its `programRef`.

#### The Six-Stage Transition Kernel & Canonical Rejection Precedence

`executeTransition(state, intent, ctx)` (`packages/ledger-program/src/kernel.ts`) is the single execution specification, run by the page-log reducer on every replica and imported by Specs `04` and `05`. The first failing check in the order below determines the rejection code; the reducer reports it as `{ ok: false, code, detail: 'stage N' }`. The Lean model (`formal/lean/ChronologLedger/Resources.lean`, `transition`) and the oracle check the same order (`conformance/transition-parity.test.ts`, `conformance/golden-vectors.test.ts`).

```text
TransitionIntent + fact attachments (keys, agreements, programs) + binding config + ledger state
  │
  ├─ Stage 1: Codec, Profile, Domain, Bounds & Identity (syntax)
  │    1a. Output datums and redeemers decode; txId computes             -> codec:invalid_cbor
  │    1b. Profile of every proposed output: delegationDepth == 0,
  │        no DelegateCap; capability kind is Spend/Release/Mint/Burn;
  │        no NFT entries; <= 16 resources; guard has exactly its
  │        kind's fields; sharedByPredicate.domainId == intent domain   -> capability:delegation_deferred | profile:unsupported_feature |
  │                                                                        resource:nft_deferred | bounds:exceeded
  │    1c. Deltas: no NFT entries, direction mint|burn; intent re-encodes -> resource:nft_deferred | profile:unsupported_feature
  │    1d. logId and domainId equal the binding's                         -> intent:wrong_domain
  │    1e. Time window (validFromMs <= effectiveTimeMs <= validUntilMs)   -> bounds:invalid_window
  │    1f. Vector counts (Spec 04 §2.2), datum sizes, Σ fuelLimit <=
  │        maxFuel <= binding maxFuel                                     -> bounds:exceeded
  │    1g. Sorted unique requiredSigners and consumedInputs; one
  │        signature per signer                                           -> intent:malformed_inputs
  │    1h. Materialize outputs: successor index valid and injective,
  │        output references valid; successor version < U64_MAX;
  │        resolved datum size                                            -> intent:malformed_inputs | object:version_overflow | bounds:exceeded
  │    1i. commandId lookup in requests                                   -> intent:duplicate_already_committed | intent:command_id_conflict
  │
  ├─ Stage 2: Authority & Signatures (authenticate)
  │    2a. intent authorityCutMs == binding authorityCutMs                -> auth:authority_cut_mismatch
  │    2b. Each required signer's key is in the fact and hashes to it;
  │        signer not in revokedPrincipals                                -> auth:unknown_principal | auth:revoked
  │    2c. ML-DSA-65 signature over the hex text of sigPayload            -> auth:invalid_signature
  │    2d. Attached agreements (<= 32): authorityCutMs, target log and
  │        domain, agreementDigest, then the buyer's and the seller's
  │        key (as 2b) and signature                                      -> bounds:exceeded | auth:unknown_principal | auth:revoked |
  │                                                                        escrow:agreement_unverified
  │
  ├─ Stage 3: Existence, Ownership Class, Capabilities (read, authorize)
  │    3a. Every consumed input unconsumed and live at its version        -> object:already_consumed | object:not_found
  │    3b. Every object readOnlyRef live and not also consumed; every
  │        export ref admitted (refused on a page log, see below)         -> intent:malformed_inputs | object:not_found | export:invalid_ref |
  │                                                                        export:already_consumed | export:duplicate_in_tx | export verifier code
  │    3c. No consumed input is immutable                                 -> object:immutable_consumed
  │    3d. Outputs: immutable at version 0; not already consumed or live  -> object:invalid_version | object:already_exists
  │    3e. Owner authorization of every ownedByPrincipal input (§1.4),
  │        then every MintCap/BurnCap delta, then the ReleaseCap grant
  │        (§2.4); each exercise per §1.5                                 -> auth:missing_owner_signature | capability:scope_violation |
  │                                                                        capability:expired | capability:stale_authority | capability:revoked |
  │                                                                        capability:zero_amount |
  │                                                                        capability:missing_consumed_cap | capability:quantitative_exceeded |
  │                                                                        conservation:u256_overflow | predicate:bad_redeemer | predicate:bad_datum
  │
  ├─ Stage 4: Universal Conservation Check (predicate-independent, §2.3)
  │    4a. Entries of inputs and outputs, then of each delta: > 0,
  │        unique, sorted, registered                                     -> conservation:zero_dust | conservation:duplicate_resource |
  │                                                                        conservation:unsorted_resources | conservation:unknown_resource
  │    4b. No delta on a fixed-genesis resource; checked U256 supply sums;
  │        burned <= minted; circulating <= maxSupply                     -> conservation:cap_exceeded | conservation:u256_overflow |
  │                                                                        conservation:fungible_mismatch
  │    4c. C(a) + M(a) === O(a) + B(a) for every resource                 -> conservation:fungible_mismatch
  │    4d. Capability successors: residual conservation, no fabrication   -> conservation:capability_mismatch
  │
  ├─ Stage 5: Predicates & Payout
  │    5a. No output guarded by escrow_v1 is ownedByPredicate             -> escrow:invalid_escrow_output
  │    5b. redeemersByTarget matches RequiredPredicates(S, tx)            -> predicate:duplicate_redeemer | predicate:missing_redeemer |
  │                                                                        predicate:unexpected_redeemer
  │    5c. For each required predicate in order: program present; target
  │        datum and redeemer decode; each admitted export has final-cut
  │        coverage; context encodes (<= 64 KiB); evaluate under
  │        fuelLimit (Spec 04)                                            -> predicate:missing_program | predicate:bad_datum | predicate:bad_redeemer |
  │                                                                        export:invalid_ref | bounds:exceeded | predicate:fuel_exhausted |
  │                                                                        escrow:<code> (escrow_v1) | predicate:rejected(<code>)
  │    5d. Accepted escrow_v1 input: payout ownedByPrincipal(beneficiary)
  │        without capability, exact resource and amount; emit the payout
  │        effect (§1.3)                                                  -> escrow:encumbered_payout_rejected | escrow:exact_payout_mismatch
  │
  └─ Stage 6: Commit
       • Delete consumed inputs from objects; write a ConsumedMarker (txId, factId, authorTimeMs) for each;
         insert outputs; write changed SupplyRecords; write an ExportMarker (consumedAtMs) for each
         single-use export; write the request and receipt. The new tables root becomes the topic
         state's `tables`; the reducer then writes the effect intentions (§1.3).
       • Any rejection in Stages 1–5 returns the input state unchanged.
       • Any other exception (HostFaultError, a program digest mismatch, an unexpected interpreter
         response) is rethrown: it is a host fault, never a rejection.
```

Notes on the order as the code has it:

* Signatures (Stage 2) are checked before any state read (Stage 3).
* The restricted escrow shape is decided by `escrow_v1` itself (codes 1008–1010, §2.4); the kernel re-checks the payout after acceptance (5d).
* `TransitionResult.fuelUsed` is the CRL statement fuel of the predicates run, on a rejection as well as on acceptance: a refusal in Stage 5 reports the fuel its predicates consumed up to the refusal. The page-log reducer does not report it; Chronolog meters the fact's own fuel.
* There is no lane check in the kernel. A replica refuses to open a `LedgerSession` whose declaration names a lane other than `authored-order` (`LANE_UNSUPPORTED`, `declarationRefusal` in `packages/runtime/src/ledger-session.ts`). See [Spec 00 §3](00-CHRONOLOG-REFACTORS.md).
* **Export refs.** The reducer supplies no export policy or verifier, so every `certified-export` read-only ref is refused with `export:invalid_ref` (3b); `verifyCertifiedExport` works only as off-log evidence (Spec `06`). Open item. When a policy and verifier are supplied, Stage 3b admits an export through `verifyCertifiedExport`, and Stage 5c, when it builds a predicate context, requires each admitted export's coverage to be a `final-cut` input whose certificate cut is on the `authored-order` lane (`export:invalid_ref` otherwise); `ExportView.certifiedThroughMs` is that cut's `finalThroughMs` (`predicateContext`, `kernel.ts`; Spec `04` §2.4). A transition with no required predicate never makes that check.


**Why Mutable Reentrancy Is Eliminated by Construction:** Every predicate in Stage 5c inspects the **exact same immutable materialized `TransitionContext`**. Predicates have no write syscalls, no contract-to-contract calls, no mutable callbacks, and no access to partially mutated state.

---

### 2.3 The Universal Conservation Checker

The Universal Conservation Checker (`checkConservation`, `kernel.ts`) executes **unconditionally in Stage 4**, before any predicate runs and independent of `CRL` predicate code.

For any `TransitionIntent` `tx` evaluated against authenticated live state `S`:

1. **Existence & Single-Consumption Exclusivity (enforced in Stages 1 and 3, relied on here):**
   * All refs in `tx.body.consumedInputs` are pairwise distinct, absent from the `consumed` table, live in `objects` at exact `(objectId, version)`, and not `immutable`.
   * Successor outputs (`{ kind: 'successor', inputIndex }`) map injectively to consumed inputs with `version' = version + 1n`.
2. **Exact Fungible Conservation (per `ResourceId` $a$, active Phase 0–1):**
   Let:
   * $C(a) = \sum_{o \in \text{consumedInputs}} \text{amount}(o, a)$
   * $O(a) = \sum_{o \in \text{proposedOutputs}} \text{amount}(o, a)$
   * $M(a) = \sum_{d \in \text{mintDeltas}(a)} d.\text{fungibleAmount}$ (backed by authorized `MintCap`s verified under **aggregate** per-cap `totalUsedInTx` in Stage 3; the resource's `SupplyRecord` is updated and `circulating <= maxSupply` checked when `maxSupply !== null`; no delta is allowed on a `fixed-genesis` resource, `conservation:cap_exceeded`)
   * $B(a) = \sum_{d \in \text{burnDeltas}(a)} d.\text{fungibleAmount}$ (backed by authorized `BurnCap`s verified under **aggregate** per-cap `totalUsedInTx` in Stage 3)

   All additions use **checked `U256`** arithmetic (any overflow rejects with `conservation:u256_overflow`). For every `ResourceId` $a$ occurring in inputs, outputs, or deltas:
   $$C(a) + M(a) = O(a) + B(a)$$
   Any mismatch rejects with `conservation:fungible_mismatch`. Any entry with `fungibleAmount === 0` rejects with `conservation:zero_dust`.
3. **Capability Quantitative Conservation:**
   * For every quantitatively capped `Capability` `c` exercised with aggregate `totalUsedInTx(c.capId) > 0`, `c` MUST be consumed and any successor residual capability `c'` MUST satisfy `totalUsedInTx(c.capId) + c'.remaining <= c.remaining` (checked `U256`). Unconsumed or fabricated capabilities reject with `conservation:capability_mismatch`.
4. **Non-Fungible 1-to-1 Preservation (deferred past Phase 0–1):**
   When NFTs are activated in a future profile, the checker enforces exact disjoint set preservation $(N_{\text{in}}(a) \setminus N_{\text{burn}}(a)) \cup N_{\text{mint}}(a) = N_{\text{out}}(a)$ with a minted-NFT table proving every minted `TokenId` new.

---

### 2.4 Canonical Escrow Lifecycle, Schema & Double-Satisfaction Elimination (`P0.6`)

To eliminate cross-spec drift between Specs `03`, `04`, and `06` AND close the multi-escrow double-satisfaction attack (`P0.6`), Spec `03` defines the **one canonical `EscrowDatum` and `EscrowRedeemer`** imported identically by Specs `04` and `06`:

```ts
// packages/core/src/types.ts (CRL types EscrowDatumTy / EscrowRedeemerTy in packages/ledger-program/src/escrow.ts)
interface EscrowDatum {
  agreementDigest: Bytes32;       // SHA-256("chronolog-ledger/agreement/v1" || encodeLedgerCbor(BilateralAgreementCore))
  buyer: Bytes32;                 // PrincipalId (bstr(32))
  seller: Bytes32;                // PrincipalId (bstr(32))
  arbiter: Bytes32 | null;        // Option<PrincipalId>: bstr(32) or null
  resourceId: Bytes32;            // Exact ResourceId locked in this escrow (bstr(32))
  amount: U256;                   // Exact U256 locked amount (bstr(32); must equal object balance)
  deadlineMs: u64;                // Deadline compared strictly against the fact's effectiveTimeMs
}

type EscrowRedeemer =
  | { kind: 'Init' }
  | { kind: 'Release'; agreementSignedByBoth: boolean }
  | { kind: 'Refund' };
```

#### Canonical Three-Transition Escrow Lifecycle

`escrow_v1` is the built-in CRL program in `packages/ledger-program/src/escrow.ts` (its `programRef` is `ESCROW_V1_REF`; Spec `04` §6 gives its text). Its rejection codes map to kernel codes through `ESCROW_ERRORS`: 1001 `escrow:wrong_target_mode`, 1002 `escrow:invalid_init_params`, 1003 `escrow:agreement_unverified`, 1004 `escrow:invalid_escrow_output`, 1005 `escrow:expired`, 1006 `escrow:release_unauthorized`, 1007 `escrow:refund_unauthorized_or_early`, 1008 `escrow:restricted_shape_violation`, 1009 `escrow:encumbered_payout_rejected`, 1010 `escrow:exact_payout_mismatch`.

**The agreement.** The signed `BilateralAgreementCore` (Spec `06`) travels in the fact (`TransitionPayload.agreements`). Stage 2d verifies it: its `authorityCutMs`, `targetLogId` and `targetDomainId` match the intent, `agreementDigest` recomputes, and the buyer's and seller's ML-DSA-65 signatures over the digest's hex text verify under keys carried in the fact (`escrow:agreement_unverified`; a missing or revoked key refuses as in Stage 2b). Only verified agreements reach `escrow_v1`, as its `CtxRefInputs` (`agreementView`, `kernel.ts`), each with `signedByBuyer = signedBySeller = true`. `escrow_v1` never sees object `readOnlyRefs`, so an immutable datum cannot assert its own signatures.

1. **Funding (`Init`):**
   * Creates an output with `ownership = { kind: 'sharedByPredicate', domainId, predicateRef: ESCROW_V1_REF, paramsDigest }`, `datum = encodeLedgerCbor(EscrowDatum)`, and exact single resource entry `(datum.resourceId, datum.amount)`.
   * Because `sharedByPredicate` unconditionally requires init validation (§2.2), the kernel derives `{ kind: 'output', index: j }` → `escrow_v1`, and the intent must carry `redeemer = { kind: 'Init' }` for it.
   * `escrow_v1` checks on `Init`, in order:
     * `amount != 0`, `buyer != seller`, `effectiveTimeMs < deadlineMs`, and `buyer ∈ requiredSigners` (else 1002);
     * a verified agreement matching the datum's `agreementDigest`, `buyer`, `seller`, `arbiter`, `resourceId`, `amount` and `deadlineMs`, and the intent's `logId` and domain (else 1003);
     * the target output is `sharedByPredicate` in this domain, holds **exactly** `[(datum.resourceId, datum.amount)]`, and carries no capability (else 1004).
   * An escrow-guarded output that is `ownedByPredicate` is refused by the kernel before any predicate runs (Stage 5a, `escrow:invalid_escrow_output`).
2. **Release (`Release { agreementSignedByBoth }`):**
   * Consumes the escrow object.
   * Requires **`effectiveTimeMs < deadlineMs`** (else 1005).
   * Requires authorization (else 1006), either:
     * **buyer:** `buyer ∈ requiredSigners`, and if `agreementSignedByBoth` also `seller ∈ requiredSigners` or a matching verified agreement; or
     * **arbiter:** `datum.arbiter !== null`, `agreementSignedByBoth`, `arbiter ∈ requiredSigners`, `CtxHasCap(arbiter, "scope:arbiter")`, and a matching verified agreement.
   * Designates `beneficiary = datum.seller`.
3. **Refund (`Refund`):**
   * Consumes the escrow object.
   * Requires **`effectiveTimeMs >= deadlineMs`** **or** `seller ∈ requiredSigners` (voluntary seller cancellation before expiry) (else 1007).
   * Designates `beneficiary = datum.buyer`.

An `Init` redeemer on an input target, or a `Release`/`Refund` redeemer on an output target, is refused with 1001. `effectiveTimeMs` is the fact's author time (`ReducerTx.authorTimestampMs`; Spec `02`).

#### `ReleaseCap`: establishing the arbiter's scope (`authorize`, `kernel.ts`)

`CtxHasCap(arbiter, "scope:arbiter")` holds when the binding config's `caps` list `(arbiter, "scope:arbiter")`, or through a `ReleaseCap` grant. The grant applies to a transition with exactly one consumed input, guarded by `escrow_v1`, whose redeemer (`input` 0) is `Release`, where the escrow's arbiter is a required signer and the buyer is not, and the config does not already grant the scope. The kernel then takes the first `ReleaseCap` among the transition's capability objects (consumed inputs, then read-only refs) that is owned (`ownedByPrincipal`) by the arbiter, with `targetObjectId` `null` or equal to the escrow's `objectId` and `boundAgreementDigest` `null` or equal to the datum's `agreementDigest`. It exercises that cap for the escrowed `amount` (§1.5) and adds `(arbiter, "scope:arbiter")` to the context's caps for this transition's predicates. The grant cannot supply the arbiter's signature or the agreement; `escrow_v1`'s arbiter branch still requires both. Because an escrow spend has one input, a quantitatively capped `ReleaseCap` can only be a read-only ref and refuses with `capability:missing_consumed_cap`. `conformance/arbiter-release-cap.test.ts` runs every case through the Lean oracle (`arbiterGrant`, `Resources.lean`) and the kernel with both CRL engines. TODO(upstream: shared authority model): replace this rule with `escrow.arbiter` granted through roles and `ctx.can`, and derive `CtxHasCap` from the log's authority instead of the binding config.

#### Eliminating the Double-Satisfaction Bug (`P0.6`)

Scanning all transaction outputs independently inside each consumed escrow's predicate allows two 100 USD escrows payable to Bob to both validate against a single 100 USD output to Bob while stealing the remaining 100 USD (`P0.6`). Paying Bob into a predicate-encumbered output that Bob cannot spend violates payout finality. `chronolog-ledger` closes **both**:

1. **Phase 0–1 Restricted Escrow Profile (mandatory for `escrow_v1`):**
   Every transition consuming an `escrow_v1` object must satisfy:
   * **exactly 1 consumed input** (the escrow), **0** resource deltas and **exactly 1 proposed output** (`escrow_v1`, 1008 `escrow:restricted_shape_violation`);
   * **strictly unencumbered beneficiary ownership:** the output is `{ kind: 'ownedByPrincipal', principalId: beneficiary }` with no capability (`escrow_v1`, 1009 `escrow:encumbered_payout_rejected`; the kernel checks it again after acceptance, Stage 5d);
   * **exact resource and amount:** the output's resources are `[{ resourceId: datum.resourceId, fungibleAmount: datum.amount }]` (`escrow_v1`, 1010; kernel Stage 5d, `escrow:exact_payout_mismatch`);
   * **payout effect:** the kernel emits the payout effect intention (`escrow.released` or `escrow.refunded`, §1.3), released in the same fact.

   *Result:* **two escrows, one payout** is rejected (`escrow:restricted_shape_violation`, `GV-11`), and a **locked beneficiary output** is rejected (`escrow:encumbered_payout_rejected`, `GV-12`). Both are golden vectors ([Spec 06 §5](06-COMPOSITION-AND-MINIMAL-CORE.md)).

2. **General Multi-Escrow Composition (Phase 2+, no code):**
   When composing multiple escrows or combining escrows with fee/change outputs in one `TransitionIntent`, predicates MUST NOT rely on global output sums alone. Stage 5 would enforce **injective transaction-level payout allocation** via one of two equivalent kernel-checked mechanisms:
   * **Injective Output Assignment:** Each predicate redeemer specifies `payoutOutputIndex: u32`; the kernel verifies pairwise distinctness across all predicates in the transaction and verifies that `proposedOutputs[payoutOutputIndex]` has `ownership = ownedByPrincipal(beneficiary)` and carries at least `(resourceId, amount)`; **OR**
   * **Aggregated Kernel Obligation Check:** Each predicate emits declarative `PayoutObligation = { beneficiary, resourceId, amount }` requirements; the kernel aggregates them across the whole transaction and enforces (checked `U256`):
     $$\forall (b, r):\quad \sum_{\text{obl}(b, r)} \text{obl}.\text{amount} \;\le\; \sum_{\substack{o \in \text{proposedOutputs} \\ o.\text{ownership} = \text{ownedByPrincipal}(b)}} \text{amount}(o, r)$$
     counting **strictly unencumbered** `ownedByPrincipal(b)` outputs only. Any shortfall rejects with `allocation:insufficient_unencumbered_payout`.

#### Worked Non-Circular Escrow Funding Example (Phase 0–1)

Alice (Buyer) and Bob (Seller) sign a bilateral agreement (`agreementDigest = D_agreement`, Spec `06`) for `1,000 USD` with arbiter Carol and deadline `T_deadline`. Alice funds the escrow in one fact carrying the `TransitionIntent`, Alice's key, and the signed agreement:

* **`IntentBody.requiredSigners`:** `[Alice]`
* **`IntentBody.consumedInputs`:** `[coin_A]` (`ownedByPrincipal(Alice)`, `1,050 USD`)
* **`IntentBody.readOnlyRefs`:** `[]` (a ref to an immutable agreement record may be added, as the conformance fixtures do; `escrow_v1` does not read it)
* **`IntentBody.proposedOutputs`:**
  1. `output[0]`: `identity: { kind: 'fresh' }`, `ownership: { kind: 'sharedByPredicate', domainId: 'escrow', predicateRef: ESCROW_V1_REF, paramsDigest }`, `resources: [{ resourceId: USD, fungibleAmount: 1000 }]`, `datum: EscrowDatum({ agreementDigest: D_agreement, buyer: Alice, seller: Bob, arbiter: Carol, resourceId: USD, amount: 1000, deadlineMs: T_deadline })`.
  2. `output[1]`: `identity: { kind: 'fresh' }`, `ownership: { kind: 'ownedByPrincipal', principalId: Alice }`, `resources: [{ resourceId: USD, fungibleAmount: 50 }]` (unencumbered change).
  3. `output[2]`: `identity: { kind: 'fresh' }`, `ownership: { kind: 'immutable' }`, `resources: []`, `datum: { kind: 'EscrowFundedReceipt', escrowRef: { kind: 'outputOrdinal', index: 0 }, agreementDigest: D_agreement, amount: 1000 }`. *(The ordinal is resolved after `txId`.)*
* **`IntentBody.redeemersByTarget`:**
  * `[{ target: { kind: 'output', index: 0 }, redeemer: { kind: 'Init' }, fuelLimit: ... }]` — matching the single kernel-derived required predicate (`output[0]`'s `sharedByPredicate(..., escrow_v1)`).
* **Post-Hash Materialization:** The kernel computes `txId`, derives `escrowObjectId = SHA-256("chronolog-ledger/obj/v1" || txId || uint32be(0))`, resolves `output[2].datum.escrowRef` to `(escrowObjectId, 0n)`, verifies Stage 4 conservation (`1,050 = 1,000 + 50`) and Stage 5 `escrow_v1(Init)`, and commits in Stage 6.

---

## 3. Execution Order (`P0.9`)

Every ledger domain is an `authored-order` page-log domain: transitions apply in the order Chronolog folds them, and count once in the domain's final prefix as decided by its declared finality verifier ([Spec 00 §3](00-CHRONOLOG-REFACTORS.md)).

| Pattern | `OwnershipGuard` Touched | Agreement Mechanism |
| :--- | :--- | :--- |
| Definitions, agreements, receipts | `immutable` (read-only) | Content-addressed record |
| Transfers, coin merges, capabilities | `ownedByPrincipal` / `ownedByPredicate` | The domain's declared finality verifier (`anchor-quorum`: `decideDomain`) |
| Escrows, registries, capped supply | `sharedByPredicate` | The domain's declared finality verifier (`anchor-quorum`: `decideDomain`) |

---

## 4. Economic Interpretation of Forks, Issuance & Authorized Migration

### 4.1 Preserving Unrestricted Forkability Without Corrupting External Claims

Chronolog's fork model (`docs/FORKS.md`) guarantees that any participant can fork any log (`branchId ≠ parentId`) with an authenticated fork origin and perform an unrestricted genesis rewrite. That property is vital for local-first sovereignty, software evolution, forensic auditing, and escape hatches—and **must remain unrestricted**.

However, **general-purpose forkability and preservation of externally redeemable economic claims are separate guarantees.** Reproducing a balance sheet on a child branch never automatically entitles holders of child balances to redeem collateral, fiat, goods, or bridge escrows controlled by the parent log's redemption authority.

---

### 4.2 Five Distinct Economic Identities

| Identity | Normative Definition | Where It Lives | Changes on Unrestricted Fork? |
| :--- | :--- | :--- | :--- |
| **1. `ResourceId`** | `SHA-256("chronolog-ledger/resource/v1" \|\| originLogId[32] \|\| encodeUtf8LenPrefixed(originDomainId) \|\| issuerPrincipalId[32] \|\| salt[32])` (matches §1.2 & [Spec 00 §2.2](00-CHRONOLOG-REFACTORS.md)) | Immutable `ResourceDescriptor` in the `definitions` table of the ledger tables tree (§1.3) | **No** for copied descriptors; **Yes** (`originLogId = branchId`) for newly minted child assets |
| **2. `ResourceRepresentation`** | Concrete `VersionedObject` records in the `objects` table, committed by the tables root (§1.3) | `(logId, domainId)` ledger tables tree | **Yes** — child branch holds a separate representation under `branchId` |
| **3. `IssuanceAuthority`** | Principal(s), Datalog policy, or `MintCap` holder authorized to issue canonical units and sign `MigrationDirective`s | Origin `authority` domain & `MintCap` objects | Controlled by issuer ML-DSA-65 keys, independent of third-party forks |
| **4. `RedemptionAuthority`** | Off-log custodian, legal issuer, parent settlement vault, or counterparty honoring `ResourceRepresentation` for external value | External policy / parent vault / counterparty `AcceptancePolicy` | **Never** automatically transfers to a child fork |
| **5. `RecognizedSettlementHistory`** | Exact `(logId, domainId, genesisHash, domain declaration)` recognized by a `RedemptionAuthority` or verifier | `AcceptancePolicy` (Spec `01`) | Remains pinned to `parentId` unless updated by an **Authorized Migration** |

Identities 1 and 2 are in code (§1.2, §1.3). Identities 3–5 are roles a verifier's policy names; they have no code type, and `MigrationDirective` (§4.3) is a design.

---

### 4.3 Four-Way Classification of Fork & Continuity Operations

| Operation | `branchId` vs `parentId` | Purpose | Effect on Parent `RedemptionAuthority` | Required Authorization |
| :--- | :--- | :--- | :--- | :--- |
| **1. Application Fork** | `branchId ≠ parentId` | Independent software/reducer evolution, feature branching, private customization | **None.** Child representations carry zero claim on parent redemption. | Anyone (unrestricted Chronolog fork) |
| **2. Audit Fork** | `branchId ≠ parentId` | Reproducing historical state, regulatory audit, dry-running `CRL` upgrades or counterfactuals | **None.** Simulation / inspection only; non-redeemable. | Anyone (unrestricted Chronolog fork) |
| **3. Economic Fork** | `branchId ≠ parentId` | Deliberate community split creating independently valued successor assets | **None** on parent's `RedemptionAuthority`. Parent and child trade solely under voluntary counterparty recognition. | Anyone (economic value determined solely by voluntary recognition) |
| **4. Authorized Migration** | `branchId ≠ parentId` | Planned transition of canonical economic recognition to a successor log (e.g., cryptographic suite upgrade or domain consolidation) | **Transfers recognition** cleanly at exact `cutoffFrontier`, carrying over consumed-claim tombstones, honored redemptions, and open obligations while terminating post-cutoff `parentId` recognition. | Authenticated **`MigrationDirective`** signed by `IssuanceAuthority` / `RedemptionAuthority` and accepted by verifier `AcceptancePolicy` |

#### Working Schema for `MigrationDirective` & Consumed-Claim Continuity (`§4.4`)

An Authorized Migration needs more than a `cutoffFrontier`: if previously honored redemptions, consumed `(objectId, version)` markers, consumed foreign `exportId`s, open escrows or unreleased payout effects were dropped at migration, historical claims could be replayed on the successor log or open obligations silently orphaned. Therefore `MigrationDirective` explicitly commits **consumed-claim and obligation continuity**:

```ts
// Design (Phase 1–2): no code type
interface MigrationDirective {
  resourceIds: Bytes32[];
  fromLogId: Bytes32;
  fromDomainId: string;
  cutoffFrontier: CertifiedFrontier;          // Exact parent InputFrontier + ExecutionFrontier where parent recognition freezes
  toLogId: Bytes32;
  toDomainId: string;
  toGenesisHash: Bytes32;                     // Must match fork origin committing cutoffFrontier & the carried state below
  carriedState: {
    tablesRoot: Bytes32;                      // Ledger tables root at cutoffFrontier (§1.3): live objects including open
                                              // escrows & capabilities, consumed markers, consumed exports, definitions, supply
  };
  effectiveAtAuthorityCutMs: U64;
  authoritySignatures: Array<{ principalId: Bytes32; mldsa65Sig: Bytes }>;
}
```

**Continuity Invariant:** A `RedemptionAuthority` accepts `MigrationDirective` ONLY if:
1. `toGenesisHash` initializes `toDomainId`'s genesis ledger topic state with `carriedState.tablesRoot`, equal to `cutoffFrontier`'s `domainStateRoot`, and with the parent topic state's effect intentions not yet released at `cutoffFrontier` (the topic JSON, §1.3; no separate digest is defined);
2. No redemption, `exportId` or `(objectId, version)` already in the `consumed-exports` or `consumed` table under `carriedState.tablesRoot` can be honored again on `toLogId`;
3. Open escrows and unreleased payout effects at `cutoffFrontier` remain live and enforceable on `toLogId`;
4. Recognition of any transition on `fromLogId` strictly after `cutoffFrontier` is permanently terminated.

### 4.4 Normative Fork Non-Redemption Rule

> **Rule (Fork Non-Redemption):** An unrestricted Chronolog fork (`branchId ≠ parentId`) may reproduce any parent balance sheet for auditing, experimentation, or independent community continuation, but **never** automatically mints externally redeemable claims against `parentId`'s `RedemptionAuthority`. Every `CertifiedExport` (Spec `06`) binds its source `(sourceLogId, sourceDomainId)` into its `exportId`, and its claim bundle's coverage names the source domain's final cut; a `RedemptionAuthority` verifies `core.sourceLogId` against its `RecognizedSettlementHistory` and accepts a different `branchId` **only** upon verifying an explicit `MigrationDirective` that simultaneously bounds recognition of `parentId` at `cutoffFrontier` and preserves consumed-claim, redemption, and obligation continuity in `toGenesisHash`.

---

## 5. Wallet & UX Ergonomics (Account-Shaped Views over Versioned Objects)

End-users expect simple balances ("You have 1,250 USD"), not manual UTXO management. This section is a design: no wallet exists in this repository. A wallet would layer account-shaped views on versioned objects with Chronolog's reactive view primitives (`createViewStore`, `createLiveView` in `@chronolog/peer-session`) over `LedgerSession` reads (`read`, `readFinal`, the reducer's `object`, `supply` and `receipt` queries), preserving structural linearity underneath.

### 5.1 Evidence-Partitioned Aggregated Balances

The wallet indexes live objects in each domain owned by `principalId` (or controllable via an owned `SpendCap`) and exposes an account-shaped summary partitioned per domain by **`VerifiedClaim`** evaluated against the wallet's **`AcceptancePolicy`** ([Spec 01](01-COMPUTATION-AND-EVIDENCE.md), `CR-5`):

* **`confirmedBalance(domainId, resourceId)`:** Sum (`U256`) of unencumbered `ownedByPrincipal(principalId)` objects whose creating transitions satisfy the wallet's confirmation `AcceptancePolicy` (`stability === 'prefix'`).
* **`provisionalBalance(domainId, resourceId)`:** Net delta of locally authored or unsettled incoming/outgoing transitions (`stability === 'provisional'`).
* **`escrowedBalance(domainId, resourceId)`:** Funds locked in `sharedByPredicate` escrows or `ownedByPredicate` objects (surfaced separately with deadlines and counterparties so locked funds are never confused with freely spendable cash).
* **`spendableObjects(domainId, resourceId)`:** Live unencumbered object list and fragmentation count (`N_live`) driving coin selection and consolidation.

### 5.2 Deterministic Coin Selection, Witness Assembly & Dry-Run

For a transfer or an escrow funding, a wallet would:

1. **Coin Selection Strategy:**
   * *Exact-match fast path:* Prefer a single unencumbered `ownedByPrincipal` object with `amount === target` (eliminates change output).
   * *Bounded subset / Branch-and-Bound:* Select the minimal set of confirmed objects minimizing excess change within the kernel's `MAX_TX_INPUTS` (32).
   * *Consolidation-opportunistic:* When `N_live` exceeds a configurable high-water mark (e.g., `> 16` small objects), fold 1–2 small objects into `consumedInputs`.
2. **Parallel Offline Preparation:**
   * Maintaining a small pool of disjoint unencumbered coin objects (e.g., 2–4 objects) allows a phone and laptop to author concurrent `IntentBody`s offline without nonce collisions; all resulting transitions become final in the domain's final prefix without conflicting on inputs.
3. **Non-Circular Construction & Local Dry-Run:**
   * The wallet constructs `IntentBody` (with `requiredSigners`, `ProposedIdentity`, `outputOrdinal` refs, and `redeemersByTarget`), computes `txId` and `sigPayload`, and signs the hex text of `sigPayload` once with ML-DSA-65 (§2.1). `LedgerSession.submit` already simulates the fact on the replica's current state before authoring it (`simulateCommand`), which runs the same kernel and reports a deterministic rejection; it uses that simulation to find the payout effects the fact must release.

### 5.3 Background Object Consolidation & Dust Hygiene

* **Periodic Consolidation:** When `N_live(resourceId)` exceeds threshold, the wallet proposes a self-transfer `TransitionIntent` in the domain consolidating up to `K_max` small objects into a small target pool.
* **Dust Avoidance:** Because the kernel forbids `amount === 0` (`conservation:zero_dust`), the wallet never emits zero-value change outputs.

---

## 6. Formal Verification Obligations (Lean 4 & TLA+)

Every safety invariant in this specification maps to a machine-checked proof obligation aligned with **[Spec 06's authoritative Phase 0–7 roadmap](06-COMPOSITION-AND-MINIMAL-CORE.md)**: **Lean 4** proves deterministic state-transition, conservation, authorization, escrow payout-allocation, and fork-isolation theorems over the executable reference semantics (Spec `04`), while **TLA+** proves distributed concurrency, quorum-intersection, and equivocation-accountability properties across asynchronous Byzantine replicas.

### 6.1 Core Theorems

Theorems are stated over the Lean ledger transition `transition run c S tx` (`Resources.lean`), which returns `.accepted S' flows fuel` or `.rejected S code fuel` for a predicate interpreter `run` and a `BatchContext` `c`.

#### Theorem 1 — Universal Conservation (`Lean 4`)
> **Statement:** For every well-formed ledger state `S` (the tables of §1.3), every predicate interpreter `run`, every `BatchContext` `c`, every `TransitionIntent` `tx`, and every `ResourceId` `a`: if `transition run c S tx = .accepted S' flows fuel` then:
> 1. *(Fungible `U256`, Phase 0–1)* $\text{totalFungible}(S', a) + \text{authorizedBurn}(tx, a) = \text{totalFungible}(S, a) + \text{authorizedMint}(tx, a)$ in exact $\mathbb{N}$ (with every intermediate sum proven `< 2^{256}`).
> 2. *(Predicate Independence)* Property (1) holds universally for **all** `CRL` predicate ASTs `p` without any assumption on `p`'s semantics.
> 3. *(Non-Fungible, deferred to NFT activation phase)* Exact 1-to-1 `TokenId` set preservation against a minted-NFT table.

#### Theorem 2 — Unique Consumption / No Double-Spend (`Lean 4` + `TLA+`)
> **Statement (Local — Lean 4, Phase 0–1):** For every valid domain transition trace $S_0 \xrightarrow{tx_1} S_1 \dots \xrightarrow{tx_n} S_n$, if `(objectId, version) ∈ tx_i.body.consumedInputs` and `(objectId, version) ∈ tx_j.body.consumedInputs`, then $i = j$. Furthermore, no `immutable` object ever appears in `consumedInputs` of an accepted transition.
>
> **Statement (Distributed — TLA+, Phase 4):** Under the domain's anchor policy with quorum $q$ of total weight $W$ and faulty weight $f$ with $2q > W + f$ (`AnchorFinality.tla` upstream; the weighted-anchor consumption model is `formal/tla/AnchorConsumption.tla`), no two honest replicas hold conflicting final prefixes, and therefore no `(objectId, version)` is ever consumed by distinct transactions `tx_1 ≠ tx_2` across honest replicas.

#### Theorem 3 — State-Derived Authorization, Aggregate Capability Bounds, Sound Escrow Allocation & Atomic Rollback (`Lean 4`)
> **Statement (Phase 0–1):**
> 1. *(Unified Ownership & State-Derived Predicates)* If `transition run c S tx = .accepted S' flows fuel`, then: (a) every consumed `ownedByPrincipal(p)` is authorized by `p ∈ requiredSigners` (a valid ML-DSA-65 signature over the hex text of `sigPayload`) or a valid unrevoked `SpendCap`; (b) every predicate in kernel-derived `RequiredPredicates(S, tx)` (consumed `ownedByPredicate`/`sharedByPredicate`, initialized `sharedByPredicate` or `checkOnInit` outputs, and resource-policy predicates) was invoked with its exact state-derived `predicateRef` and returned `Accept`; and (c) no unexpected/missing/duplicate redeemer was accepted.
> 2. *(Aggregate Capability Bounds)* For every exercised capability `c`, the transaction-wide sum `totalUsedInTx(c.capId)` satisfies `totalUsedInTx <= min(c.maxPerTx, c.remaining)` and `totalUsedInTx + residual <= c.remaining`.
> 3. *(Sound Escrow Payout Allocation — `P0.6`)* Under the Phase 0–1 restricted escrow profile, every accepted `escrow_v1` `Release` (requires `effectiveTimeMs < deadlineMs` and buyer/arbiter auth) or `Refund` (requires `effectiveTimeMs >= deadlineMs` or seller auth) produces **exactly one unencumbered `ownedByPrincipal(beneficiary)` output** of exact `(resourceId, amount)` and one payout effect intention (§1.3). In particular, **two escrows sharing one payout** and **encumbered beneficiary outputs** are provably rejected. *(In Phase 2+, general composition satisfies the transaction-level injective / aggregated unencumbered payout inequality.)*
> 4. *(Deterministic Rollback & Fault Isolation)* `transition` is a pure total function with canonical rejection precedence (§2.2). Whenever it returns `.rejected S'' code fuel`, `S''` is `S`. Host faults are raised outside `transition` and never produce a rejection.

#### Theorem 4 — Fork Non-Redemption & Post-Migration Claim Continuity (`Lean 4`)
> **Statement (Phase 1–2):** Let `P` be a `RedemptionAuthority` acceptance policy recognizing `(parentId, domainId, genesis_parent)`, and let `branchId ≠ parentId` be any unrestricted Chronolog fork. No `CertifiedExport` produced solely under `branchId` satisfies `P` unless an authenticated `MigrationDirective` explicitly transitions `P` to `(branchId, cutoffFrontier, carriedState)`—in which case (a) no post-`cutoffFrontier` transition on `parentId` satisfies `P`, (b) no previously honored redemption or consumed object in the `consumed` or `consumed-exports` table under `carriedState.tablesRoot` can be replayed on `branchId`, and (c) all open escrows and unreleased payout effects at `cutoffFrontier` remain enforceable on `branchId`.
>
> The first sentence is `fork_non_redemption` (§6.3). Clauses (a)–(c) are design: `MigrationDirective` has no code.

### 6.2 Verification Matrix (Aligned with Spec 06 Phase 0–7 Roadmap)

| Theorem | Scope | Tool | Key Assumptions | Target Phase (Spec 06) |
| :--- | :--- | :--- | :--- | :--- |
| **T1 — Universal Conservation** | Single-domain transitions (all predicates, `U256`) | Lean 4 | Checked `U256` arithmetic; Strict Ledger CBOR | **Phase 0–1** |
| **T2a — Local Unique Consumption** | Single-domain trace | Lean 4 | Ledger table map correctness | **Phase 0–1** |
| **T3 — Auth, Aggregate Caps, Escrow & Rollback** | Single-domain transitions (`escrow_v1`, golden vectors) | Lean 4 | Binding-pinned authority cut, unforgeable ML-DSA-65, total `CRL` evaluator | **Phase 0–1** |
| **T4 — Fork Non-Redemption & Migration Continuity** | Cross-branch & `MigrationDirective` | Lean 4 | Collision-resistant SHA-256 `logId` binding in `CertifiedExport` | **Phase 1–2** |
| **T2b — Distributed Final-Prefix Exclusivity** | Anchor quorum (`2q > W + f`) | TLA+ | `AnchorFinality.tla` (upstream), `formal/tla/AnchorConsumption.tla`, unforgeable ML-DSA-65 | **Phase 4** |

### 6.3 Mechanization Status (`formal/lean`, 2026-12-14)

This table records what the Lean model proves today. A row that is not listed as proved is still an obligation.

| Obligation | Lean statement | Status |
| :--- | :--- | :--- |
| T1 (1)+(2) state-level conservation, for every predicate interpreter | `state_conservation` (`Conservation.lean`): `objectSum r next.objects + burns = objectSum r s.objects + mints`, where the mint and burn lists are the transaction's own deltas | **Proved.** The theorem quantifies over every `PredicateInterpreter`. Its one hypothesis is the state invariant `UniqueRefs s.objects`: each `ObjectRef` names at most one live object. Preservation of that invariant by `transition` is **not yet proved**. The duplicate-free consumed-input fact it needs is derived from `precheck` (`precheck_nodup`). |
| T1 accounting record balances | `conservedResource`, `conservation_holds` | Proved. These only restate the stage 4 check on the returned `Flows` record. `state_conservation` is the theorem that binds that record to the committed state. |
| T2a single-step consumption | `unique_consumption`, `consumed_retry_rollback` | One step only. The trace-level statement is not proved. |
| T3 (3) escrow allocation | `escrow_spend_sound`, `escrow_pays_only_parties`, `escrow_init_input_rejected` (`EscrowLedger.lean`); the kernel-guard lemmas `escrow_no_double_satisfaction`, `escrow_no_locked_payout`, `escrow_deadline_boundary` | **Proved over `transition (escrowInterpreter pinned)`**, under `UniqueRefs s.objects`. Spending a predicate-guarded input requires the pinned predicate ref, an accepting run of the checked `escrow_v1` program, and the escrow decision: a release before the deadline pays the seller exactly the escrowed resource; a refund after the deadline (or with the seller's signature) pays the buyer. `Init` against a consumed input is rejected by evaluating the checked program itself. Release authorization (buyer or arbiter) is still enforced only by the CRL program. |
| Domain non-interference | `transition_preserves_other_domains` | Proved: a transition leaves the objects of every other domain unchanged (under `UniqueRefs`). It replaces `collab_edit_noninterference`, which held by definition. |
| T3 (1), (2), (4) authorization, capability bounds, rollback | `transition_rejected_state` | Rollback is proved: a rejected `transition` returns the input state. Authorization and capability bounds are not proved; the `ReleaseCap` grant (`arbiterGrant`, `Resources.lean`) is modelled and checked against the kernel case by case (`conformance/arbiter-release-cap.test.ts`), not proved. |
| T4 fork non-redemption | `fork_non_redemption`, `export_source_pinned` | Proved for `verifyCertifiedExport` under any admission policy: an export whose source log differs from the policy's pinned log is never redeemed. Migration continuity is not modelled. |
| Quorum intersection | `weighted_quorum_intersection`, `weighted_quorum_honest`, `weighted_accept_refuse_overlap`, `qc_quorums_intersect`, `qc_quorums_share_honest` (`WeightedQuorum.lean`) | Proved in general for weighted rosters: two quorums of weight ≥ q with `W + f < 2q` overlap in weight > f and share an honest member of positive weight; accepting at weight ≥ q and refusing at vetoing weight > W − q cannot both happen without a member doing both. `weighted_quorum_4111` remains as an instance. |
| CRL cost bound | `step_cost_sound` | Proved by construction. `Measured` carries the bound in its type, and the evaluator's value and step count come from the same run. |

---

## 7. Cross-Specification Interfaces

* **Upstream Chronolog & Registry ([00-CHRONOLOG-REFACTORS.md](00-CHRONOLOG-REFACTORS.md)):** Imports the hash preimage registry (§2.2), the Strict Ledger CBOR profile (§2.3), the domain declaration (§3.1), anchor finality (§3.3), and from the port-branch items (§5.2) `CR-3`'s `principalIdSync` (32-byte `principalId`) and `CR-7` (weighted anchors). The ledger does not use `CR-2`: its commitment is the tables root inside its topic state.
* **Evidence ([01-COMPUTATION-AND-EVIDENCE.md](01-COMPUTATION-AND-EVIDENCE.md)):** Wallet confirmation states and `RedemptionAuthority` recognition are expressed solely as per-domain `AcceptancePolicy` evaluations over `VerifiedClaim` / `ClaimBundle`.
* **Time & Recovery ([02-TEMPORAL-SEMANTICS.md](02-TEMPORAL-SEMANTICS.md)):** `EscrowDatum.deadlineMs` is compared with the fact's `effectiveTimeMs` (its signed author time); the authority cut (`authorityCutMs`) is the one the binding config pins; intent and capability windows compare author time, inclusive; local dispatch state never affects finality (`P0.17`).
* **Execution ([04-EXECUTABLE-TRANSITION-SEMANTICS.md](04-EXECUTABLE-TRANSITION-SEMANTICS.md)):** Imports `U256`, `OwnershipGuard`, `IntentBody`, `EscrowDatum`, `EscrowRedeemer`, and the six-stage kernel (§2.2) from Spec `03`, and defines the `CRL` AST, both predicate engines (reference evaluator and `crl-interpreter.wasm`), exact cost semantics, and the Phase 3 `nanoda-lean4.wasm` verifier design.
* **State & Witnesses ([05-AUTHENTICATED-STATE-AND-WITNESSES.md](05-AUTHENTICATED-STATE-AND-WITNESSES.md)):** Imports the contents of the seven tables (§1.3), `VersionedObject`, `ConsumedMarker`, `ExportMarker` and `SupplyRecord` from Spec `03`, and defines the topic's storage (`LedgerStateJson`), the tables tree layout and node encodings, single-entry proofs, and transition witnesses matching the Stage 1–6 kernel.
* **Composition ([06-COMPOSITION-AND-MINIMAL-CORE.md](06-COMPOSITION-AND-MINIMAL-CORE.md)):** Imports `EscrowDatum`, `EscrowRedeemer`, the payout effect (§1.3), and `MigrationDirective` from Spec `03`, defines `CertifiedExport` and the authoritative Phase 0–7 roadmap, and exercises this model in the **11 golden conformance vectors** (`conformance/golden-vectors.test.ts`, including *two escrows, one payout → rejected* and *locked beneficiary output → rejected*).
