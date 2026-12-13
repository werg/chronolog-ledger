# 05 — Authenticated State & Stateless Witnesses

**Status:** Active Foundational Specification (Working Draft)  
**Central Question:** *What must a verifier possess to validate a transition or continue computation at scale?*  
**Upstream Dependencies:** `CR-2` (Domain = Commitment Boundary) & `CR-3` (32-byte `principalId` + `@chronolog/prolly` + `chronolog-checkpoint/v3`) in [00-CHRONOLOG-REFACTORS.md](00-CHRONOLOG-REFACTORS.md)  
**Companion Specs:** [01-COMPUTATION-AND-EVIDENCE.md](01-COMPUTATION-AND-EVIDENCE.md) · [02-TEMPORAL-SEMANTICS.md](02-TEMPORAL-SEMANTICS.md) · [03-RESOURCES-AND-AUTHORITY.md](03-RESOURCES-AND-AUTHORITY.md) · [04-EXECUTABLE-TRANSITION-SEMANTICS.md](04-EXECUTABLE-TRANSITION-SEMANTICS.md)

> **Non-Frozen Notice:** Consistent with [00-CHRONOLOG-REFACTORS.md §4](00-CHRONOLOG-REFACTORS.md#4-shared-naming-conventions-for-specs-0106), wire tags, CBOR tuple indices, and domain separators in this document are working identifiers until locked by Phase 0 executable reference semantics and cross-runtime conformance vectors.

---

## 1. Why a Dedicated Ledger State Tree Built on `@chronolog/prolly` (`CR-2`, `CR-3`)

The architectural review ([2026-12-13-gpt-astra-6.3-review.md, Part II §§6, 8, 9](../reviews/2026-12-13-gpt-astra-6.3-review.md)) identified two concrete structural flaws in attempting to build stateless ledger verification over Chronolog's legacy `TopicKernel` / `LiveExecutionPartition` state commitment layout:

### 1.1 Flaw 1 — The 66-Author Scaling Cliff (Solved by `principalId` + `@chronolog/prolly`, `CR-3`)

In upstream's legacy `LiveExecutionPartition` ([execution-state.ts](file:///home/werg/chronolog/packages/materializer/src/execution-state.ts#L304-L326)) and pre-`CR-3` `DomainFoldState` ([domain-fold.ts](file:///home/werg/chronolog/packages/kernel/src/domain-fold.ts#L435-L444)), `authorHeads` / `authorLastOps` are serialized inline as flat arrays keyed by **full 1,952-byte ML-DSA-65 public keys** (`3,904` lowercase hex characters in JSON wire form). Direct measurement in the review showed:

| Active Authors | Legacy Inline Descriptor (`chronolog-exec/v4`) | `CR-3` Prolly `headsRoot` Commitment |
|---:|---:|---:|
| 1 | 2,017 B | 32 B root hash (+ ~350 B proof) |
| 64 | 127,577 B | 32 B root hash (+ ~680 B proof) |
| **66** | **131,563 B (exceeds 128 KiB witness budget)** | **32 B root hash (+ ~680 B proof)** |
| 10,000 | ~19.9 MB (unusable for checkpoints or witnesses) | 32 B root hash (+ ~950 B proof) |

**Resolution (`CR-3`):**
1. Define canonical **32-byte principal identifiers**:
   $$\text{principalId} = \text{SHA-256}(\texttt{"chronolog/principal/v1"} \parallel \text{mldsa65PubKeyBytes})$$
   (encoded as 32-byte CBOR byte strings in binary trees and 64 lowercase hex chars in text APIs). Full 1,952-byte ML-DSA-65 public keys live **once** in the `authority` domain's key directory (`principalId -> mldsa65PubKeyBytes`), cutting every per-principal register entry by **61×** (1,952 B → 32 B).
2. Store all large register sets (`authorLastOps`, `topicLastOps`) and every ledger state table inside **`@chronolog/prolly`** authenticated trees rather than flat inline arrays.

### 1.2 Flaw 2 — Coupled Public Partitions & `$assets` Cross-Scope Rejection (Solved by `CR-2`)

In legacy `kernel-roots.ts` ([kernel-roots.ts](file:///home/werg/chronolog/packages/materializer/src/kernel-roots.ts#L68-L105)), all public topics share a single `'public'` storage partition. Mutating an eventually consistent `notes` topic changes `partitionRoot('public')`, coupling unrelated collaborative edits to a settled `escrow` topic; meanwhile `isControlTopic('$assets') === false` and jointly updating a settled topic scope + `$assets` fails with `settlement:cross_partition_write`.

**Resolution (`CR-2`):**
Every domain `d` is an independent execution and commitment boundary with its own canonical **`domainStateRoot(d)`** and **`domainFrontier(d)`**. Mutating collaborative domain `notes` never alters `domainStateRoot(escrow)`. Authority lives strictly in the dedicated `authority` domain referenced at an explicit `authorityHeight` (`authorityRoot`), never as magic `$`-prefixed topics overlaid on a shared public partition.

### 1.3 Why Converge on `@chronolog/prolly` Over `chronolog-cas-map/v1`

Chronolog upstream already maintains `@chronolog/prolly` ([chunker.ts](file:///home/werg/chronolog/packages/prolly/src/chunker.ts), [tree.ts](file:///home/werg/chronolog/packages/prolly/src/tree.ts), [proof.ts](file:///home/werg/chronolog/packages/prolly/src/proof.ts)) alongside the legacy 16-way HAMT `chronolog-cas-map/v1`. Converging on `@chronolog/prolly` as the single authenticated tree format provides five decisive advantages:

1. **Strict History Independence (Confluence):** Content-defined chunk boundaries (`isProllyBoundary(storageKey, level, config)`) depend solely on `(storageKey, level, targetSize)` — never on insertion history, batching, or deletion order. Two replicas that reach the same logical key-value set via different histories or checkpoint cuts always produce the **bit-identical** CAS root hash.
2. **Existing Production Selective-Disclosure Inclusion & Absence Proofs:** `packages/prolly/src/proof.ts` already implements `proveInclusion`, `proveAbsence`, and pure-JS `verifyProllyProof`, using counted RFC-6962 binary Merkle trees inside each Prolly chunk so absence proofs verify exact global index adjacency (`right.index === left.index + 1`) with zero SQLite, WASM, or CAS runtime dependencies (only `@chronolog/canonical`: SHA-256 + canonical CBOR).
3. **Dual Keying Modes in One Format:** `'hash-keyed'` mode (`SHA-256("chronolog-prolly-key/v1:" || domain || 0x00 || key)`) prevents key-distribution attacks and discloses **zero** plaintext neighbor keys even in absence proofs; `'order-keyed'` mode supports canonical lexicographic range queries and structural diffs (`rangeProllyEntries`, `diffProllyTreeHashes`) for secondary indexes and wallet queries.
4. **Incremental O(k log N) Splicing & Natural CAS Integration:** `mutateProllyTree` uses `OldLevelCursor` to splice only touched chunks and automatically emits `prollyValueLinks` so CAS garbage collection, sync, and checkpoint closures work uniformly across all domains.
5. **Reduced TCB & Smaller Edge Bundles:** Retiring `chronolog-cas-map/v1` (`CR-1`, `CR-3`) removes a duplicate cryptographic map implementation from the Tier-1 verification surface and shrinks browser and Cloudflare `workerd` bundles.

---

## 2. Canonical Authenticated Ledger Domain State Layout

### 2.1 Domain State Root Commitment

For any resource-ledger domain `d`, its canonical authenticated state commitment at an `ExecutionFrontier` is a single 32-byte digest over a fixed 7-element canonical CBOR tuple:

```text
domainStateHeader(d) := [
  domainId,        // tstr: UTF-8 domain identifier within the log
  objectsRoot,     // bstr(32): @chronolog/prolly root hash (active VersionedObjects)
  consumedRoot,    // bstr(32): @chronolog/prolly root hash (spent output markers)
  resourcesRoot,   // bstr(32): @chronolog/prolly root hash (ResourceDefs & supply totals)
  allowancesRoot,  // bstr(32): @chronolog/prolly root hash (bounded EscrowAllowances)
  headsRoot,       // bstr(32): @chronolog/prolly root hash (topicLastOps & authorLastOps)
  paramsRoot       // bstr(32): CAS hash of immutable/governed DomainParams CBOR record
]

domainStateRoot(d) := hashDomain('domainState', encodeCanonicalCbor(domainStateHeader(d)))
```

All root hashes inside `domainStateHeader(d)` are raw 32-byte CAS hashes (never 64-byte ASCII hex strings) so the entire serialized header is **~215 bytes** regardless of how many millions of objects or authors exist in the domain.

Every empty table commits to the canonical empty `@chronolog/prolly` root hash for its exact `(keyMode, domain, chunker)` header (`count = 0, height = 0, merkleRoot = EMPTY_TREE_MERKLE_HASH, nodeCasHash = ""`).

### 2.2 Per-Table Authenticated Schemas

Every mutable table in a ledger domain is backed by `@chronolog/prolly` in **`hash-keyed`** mode with a distinct Prolly `domain` separator (preventing cross-table proof replay even if two tables share a key shape). Values are stored as canonical CBOR blobs in CAS, referenced by `valueHash = computeCasHashPure(valueBytes, prollyValueLinks(valueBytes))`.

| Table Root | Key Mode & Prolly Domain | Unhashed Key (Canonical CBOR / Bytes) | Canonical Value Schema (CBOR) | Primary Purpose |
| :--- | :--- | :--- | :--- | :--- |
| **`objectsRoot`** | `hash-keyed`<br>`"ledger/objects/v1"` | `ObjectId` (32 B) | `VersionedObject`: `{ objectId: bstr(32), version: uint64, ownership: ['owned', principalId] \| ['shared'] \| ['immutable'], resources: [[ResourceId, uint128], ...], datumHash: bstr(32), predicateHash: bstr(32), createdAtHeight: uint64 }` | Live unspent objects; ownership & conservation source of truth. |
| **`consumedRoot`** | `hash-keyed`<br>`"ledger/consumed/v1"` | `cbor([objectId: bstr(32), version: uint64])` | `ConsumedMarker`: `{ intentId: bstr(32), settledHeight: uint64 }` | Monotonic spent-version set; zero-disclosure absence proofs prevent replay and double-spend. |
| **`resourcesRoot`** | `hash-keyed`<br>`"ledger/resources/v1"` | `ResourceId` (32 B) | `ResourceRecord`: `{ def: { resourceId, symbol, divisibility, issuanceAuth, redemptionAuth, forkRecognitionPolicy }, totalIssued: uint128, totalRedeemed: uint128, circulating: uint128 }` | Immutable resource definitions + conservation supply invariants (`circulating == totalIssued - totalRedeemed`). |
| **`allowancesRoot`** | `hash-keyed`<br>`"ledger/allowances/v1"` | `AllowanceId` (32 B) | `EscrowAllowance`: `{ allowanceId, resourceId, granter: principalId, grantee: principalId, cap: uint128, spent: uint128, expiryHeight: uint64 \| null, reconciliationMode }` | Bounded local spending rights for eventual/offline domains ([Spec 03](03-RESOURCES-AND-AUTHORITY.md)). |
| **`headsRoot`** | `hash-keyed`<br>`"ledger/heads/v1"` | Tagged key:<br>• `[0, topicName: tstr]`<br>• `[1, principalId: bstr(32)]` | • Tag `0`: `lastFactId: bstr(32)`<br>• Tag `1`: `[lastFactId: bstr(32), effectiveTimeMs: uint64]` | Replaces flat `DomainFoldState.lastOps` & `authorLastOps` (`CR-3`); scales to millions of principals. |
| **`paramsRoot`** | Direct CAS blob<br>(non-tree) | — | `DomainParams`: `{ domainId, orderingMode, prollyChunker, crlInterpreterHash, costScheduleHash, perStatementMaxFuel, authorityDomainId, authorityHeight, authorityRoot, proofBackendId \| null }` | Pinned protocol parameters, `CRL` interpreter digest, and explicit link to `authority` domain height. |

#### Keying Mode Rationale (`hash-keyed` vs `order-keyed`)

* **All five consensus-committed tables MUST use `hash-keyed` mode:**
  1. **Zero-disclosure absence proofs:** Proving an `(objectId, version)` is unspent in `consumedRoot` or a new `ObjectId` is unoccupied in `objectsRoot` exposes at most two 32-byte key hashes and two value CAS hashes—never plaintext object IDs, principal IDs, or resource IDs of unrelated participants.
  2. **Adversarial balance:** Hashing keys with SHA-256 guarantees uniform key distribution even when applications derive sequential `ObjectId`s or lexicographically clustered `topicName`s, preventing worst-case chunk-size skew or forced tree depth attacks.
* **When `order-keyed` mode is used:**
  Secondary **local** wallet/indexer views (e.g., `(principalId, resourceId, objectId)` for "list all objects owned by Alice", or `(settledHeight, intentId)` for range scans) MAY be materialized locally in `@chronolog/prolly` using `order-keyed` mode for deterministic range queries (`rangeProllyEntries`) and structural sync diffs (`diffProllyTreeHashes`). Secondary indexes are **not** included in `domainStateRoot(d)`, keeping consensus witnesses minimal and free of write amplification.

#### Chunker Configuration Profile

`@chronolog/prolly` parameterizes chunking via `ProllyChunkerConfig = { targetSize, minSize, maxSize }` (default `{ targetSize: 32, minSize: 4, maxSize: 256 }`). Because every `ProllyRootHeader` commits to its exact `chunker` tuple and `paramsRoot` pins it for the domain, two profiles are defined:

* **Standard Profile (`PROLLY_CHUNKER_STANDARD`):** `{ targetSize: 32, minSize: 4, maxSize: 256 }` — upstream default; optimal for storage density and read-only checkpoints (average branching factor $B \approx 35$).
* **Ledger Witness-Compact Profile (`PROLLY_CHUNKER_COMPACT`):** `{ targetSize: 16, minSize: 4, maxSize: 64 }` — **recommended default for ledger domains**; cuts mutation spine chunks in half ($B \approx 19$) and bounds worst-case chunk size to 64 entries (~6.7 KiB), slashing stateless `TransitionWitness` bytes by ~40–45% while adding only 1 tree level at $N = 10^6$.

---

## 3. Stateless Transition Witnesses & Selective-Disclosure Proofs

### 3.1 Two Composable Witness Layers

A careful analysis of `@chronolog/prolly`'s real node layout ([chunker.ts](file:///home/werg/chronolog/packages/prolly/src/chunker.ts#L511-L666)) reveals a critical distinction between **read-only verification** and **stateless state-root derivation**:

1. **Layer A — Blinded Selective-Disclosure Proofs (`ProllyProof`, `chronolog-prolly-proof/v1`):**
   * Used for read-only lookups (`readOnlyRefs`, unmodified `ResourceDef`s, unmodified `EscrowAllowance`s, `authorityRoot` key/role proofs, and light-client / `CertifiedExport` verification).
   * Consists strictly of `ProllyInclusionProof` or `ProllyAbsenceProof` verified by pure-JS `verifyProllyProof`.
   * Discloses **zero** sibling keys or hashes for inclusions, and at most two adjacent 32-byte key hashes + value hashes for absences.
2. **Layer B — Mutation Spine Witness (`ProllySpineWitness`):**
   * Used **only** for tables actually mutated by a transition (`objectsRoot`, `consumedRoot`, `headsRoot`, and—when minting/burning/allocating—`resourcesRoot` or `allowancesRoot`).
   * **Why blinded paths alone are insufficient for mutation:** In `@chronolog/prolly`, `ProllyRootHeader` commits to both `merkleRoot` and `nodeCasHash` (the CAS hash of the top-level chunk, whose CBOR encodes each child's `(maxKey, casHash, merkleHash, count)`). Moreover, inserting or deleting a `storageKey` in a content-defined Prolly tree can trigger a local chunk split or merge when `isProllyBoundary` triggers or chunk length crosses `minSize`/`maxSize`.
   * **What `ProllySpineWitness` contains:** Strictly the minimal set of pre-state CAS nodes (`ProllyRootNode`, `ProllyBranchNode`, `ProllyLeafNode`) visited by `mutateProllyTree`'s `OldLevelCursor` along the mutated keys' paths (plus the boundary-adjacent neighbor chunk only when a chunk split/merge propagates across a chunk edge), plus raw value bytes **only** for keys explicitly read by the transition.
   * **Privacy preserved:** For every untouched entry residing in a touched `hash-keyed` leaf chunk, the leaf node contains only `[32-byte keyHash, 32-byte valueCasHash]` (69 B) — **zero plaintext keys** and **zero value bytes** of unrelated state are ever disclosed.
   * **Zero-divergence guarantee:** Generating a `ProllySpineWitness` on a full replica is simply running `mutateProllyTree` through a recording `ProllyCasReader` wrapper that logs every `store.get(hash)` call. Verifying it on a stateless verifier hydrates those exact CAS nodes into an ephemeral `WitnessCasStore` and runs the **exact same** `mutateProllyTree` implementation.

### 3.2 Canonical `TransitionWitness` Bundle Schema

```text
TransitionWitness := {
  format: 'chronolog-ledger-witness/v1',
  prevDomainHeader: [
    domainId, objectsRoot, consumedRoot, resourcesRoot, allowancesRoot, headsRoot, paramsRoot
  ],
  paramsBytes: bstr,                          // Canonical CBOR of DomainParams; CAS hash == paramsRoot

  // Authority verification at params.authorityHeight (no full authority directory needed)
  authorityProofs: [
    { principalId: bstr(32), keyProof: ProllyInclusionProof, roleProof?: ProllyProof }
  ],

  // Layer A: Blinded read-only proofs (zero sibling disclosure)
  readOnlyObjectProofs: [ProllyInclusionProof],      // for intent.readOnlyRefs (against objectsRoot)
  readOnlyResourceProofs: [ProllyInclusionProof],    // for unmodified ResourceDefs (against resourcesRoot)
  readOnlyAllowanceProofs: [ProllyProof],            // for read-only allowance checks (against allowancesRoot)
  capabilityProofs: [ProllyInclusionProof],          // for Capability objects / authority grants

  // Layer B: Minimal CAS node spines for mutated tables only
  spines: {
    objects?:    ProllySpineWitness,                 // consumed objects + created objects
    consumed?:   ProllySpineWitness,                 // double-spend absence + new spent markers
    resources?:  ProllySpineWitness,                 // only when issuing/redeeming supply
    allowances?: ProllySpineWitness,                 // only when creating/spending/closing allowances
    heads?:      ProllySpineWitness                  // authorLastOps[principalId] + topicLastOps[topic]
  },

  // Optional sanity commitment checked after deterministic recomputation
  expectedNextDomainStateRoot?: bstr(32)
}

ProllySpineWitness := {
  prevRoot: bstr(32),
  casNodes: [[hash: bstr(32), bytes: bstr, links: [bstr(32)]], ...],  // sorted by hash; tree chunks + read values ONLY
  readKeys: [bstr, ...]                                               // unhashed keys whose values are required by CRL
}
```

> **Note on Double-Spend & Fresh-ID Proofs:** Because `objects` and `consumed` are mutated by every value-moving transition, their `ProllySpineWitness` already includes the exact leaf chunks covering every consumed `ObjectId`, every newly created `ObjectId`, and every `(objectId, version)` consumed marker. Thus the verifier proves **both** pre-state inclusion/absence AND post-state root update from the same spine—never duplicating proof bytes for the same key! For light clients that only want to verify a read-only fact without executing a transition, Layer A `ProllyProof`s stand completely alone.

### 3.3 Deterministic Stateless Verification & Root Recomputation Algorithm

Given `(prevDomainStateRoot, intent: TransitionIntent, witness: TransitionWitness)`:

```text
function verifyAndApplyWitness(prevDomainStateRoot, intent, witness):
  // 1. Bind witness header to trusted pre-state root
  assert hashDomain('domainState', cbor(witness.prevDomainHeader)) == prevDomainStateRoot
  [domainId, objR, consR, resR, allowR, headsR, paramsR] := witness.prevDomainHeader
  assert intent.domainId == domainId

  // 2. Verify pinned domain parameters & signer authority (no full authority state needed)
  assert computeCasHashPure(witness.paramsBytes, prollyValueLinks(witness.paramsBytes)) == paramsR
  params := decodeDomainParams(witness.paramsBytes)
  for each auth in witness.authorityProofs:
    assert verifyProllyProof(params.authorityRoot, auth.keyProof, {
      expectedKeyMode: 'hash-keyed', expectedDomain: 'authority/keys/v1', expectedKey: auth.principalId
    }).valid
    pubKey := auth.keyProof.value
    assert sha256("chronolog/principal/v1" || pubKey) == auth.principalId
  assert verifyIntentSignatures(intent, recoveredPubKeys)

  // 3. Verify all Layer A read-only selective-disclosure proofs
  for each p in witness.readOnlyObjectProofs:
    assert verifyProllyProof(objR, p, { expectedKeyMode: 'hash-keyed', expectedDomain: 'ledger/objects/v1' }).valid
  for each p in witness.readOnlyResourceProofs:
    assert verifyProllyProof(resR, p, { expectedKeyMode: 'hash-keyed', expectedDomain: 'ledger/resources/v1' }).valid
  for each p in witness.readOnlyAllowanceProofs:
    assert verifyProllyProof(allowR, p, { expectedKeyMode: 'hash-keyed', expectedDomain: 'ledger/allowances/v1' }).valid

  // 4. Hydrate ephemeral WitnessCasStore per mutated table (fail closed on hash mismatch)
  function hydrateTable(expectedRoot, spine):
    if spine is null: return (store: null, root: expectedRoot)
    assert spine.prevRoot == expectedRoot
    store := new EphemeralWitnessCasStore()
    for each (hash, bytes, links) in spine.casNodes:
      assert computeCasHashPure(bytes, links) == hash     // cryptographic integrity check
      store.insertVerified(hash, bytes, links)
    header := getProllyRootInfo(store, expectedRoot)       // throws WITNESS_INCOMPLETE if missing
    assert header.keyMode == 'hash-keyed' && header.chunker == params.prollyChunker
    return (store, expectedRoot)

  (objStore, _)   := hydrateTable(objR,   witness.spines.objects)
  (consStore, _)  := hydrateTable(consR,  witness.spines.consumed)
  (resStore, _)   := hydrateTable(resR,   witness.spines.resources)
  (allowStore, _) := hydrateTable(allowR, witness.spines.allowances)
  (headsStore, _) := hydrateTable(headsR, witness.spines.heads)

  // 5. Verify pre-transition resource & anti-replay invariants against hydrated spines
  for each inputRef in intent.consumedInputs:
    obj := getProllyEntry(objStore, objR, inputRef.objectId)        // WITNESS_INCOMPLETE if chunk missing
    assert obj != null && obj.version == inputRef.expectedVersion   // ERR_OBJECT_VERSION_MISMATCH
    assert !hasProllyEntry(consStore, consR, cbor([inputRef.objectId, inputRef.expectedVersion]))
                                                                    // ERR_DOUBLE_SPEND
  for each newObj in intent.proposedOutputs:
    assert !hasProllyEntry(objStore, objR, newObj.objectId)         // ERR_OBJECT_ID_COLLISION

  // 6. Execute deterministic CRL predicate & resource-conservation kernel (Specs 03 & 04)
  //    Reads strictly from verified Layer A proofs + hydrated spines; bounded by params.perStatementMaxFuel.
  delta := evaluateTransitionCRL(intent, verifiedInputs, readOnlyObjects, resourceDefs, allowances, params)
  //    If rejected deterministically by CRL/conservation: no state tables mutate except optional receipt/head rule.

  // 7. Apply mutations via upstream mutateProllyTree on each ephemeral WitnessCasStore
  //    Any missing chunk during boundary re-sync aborts with WITNESS_INCOMPLETE (never invents empty nodes).
  nextObjR   := delta.objects.empty    ? objR   : mutateProllyTree(objStore,   objR,   delta.objects)
  nextConsR  := delta.consumed.empty   ? consR  : mutateProllyTree(consStore,  consR,  delta.consumed)
  nextResR   := delta.resources.empty  ? resR   : mutateProllyTree(resStore,   resR,   delta.resources)
  nextAllowR := delta.allowances.empty ? allowR : mutateProllyTree(allowStore, allowR, delta.allowances)
  nextHeadsR := delta.heads.empty      ? headsR : mutateProllyTree(headsStore, headsR, delta.heads)

  // 8. Compute & assert canonical post-transition domainStateRoot
  nextHeader := [domainId, nextObjR, nextConsR, nextResR, nextAllowR, nextHeadsR, paramsR]
  nextDomainStateRoot := hashDomain('domainState', cbor(nextHeader))
  if witness.expectedNextDomainStateRoot != null:
    assert nextDomainStateRoot == witness.expectedNextDomainStateRoot
  return Ok(nextDomainStateRoot)
```

Because `EphemeralWitnessCasStore.get(hash)` **throws `WITNESS_INCOMPLETE`** whenever a requested hash is absent, a malicious prover can never omit a neighboring chunk to falsify a split/merge boundary or pretend a subtree is empty.

### 3.4 Quantitative Scaling Analysis

#### Mathematical Cost Model

Let $N$ be the number of entries in a `hash-keyed` `@chronolog/prolly` table with average branching factor $B \approx \text{minSize} + \text{targetSize} - 1$ ($B \approx 35$ for `STANDARD`, $B \approx 19$ for `COMPACT`), tree height $H = \lceil \log_B N \rceil$, and $k$ distinct mutated keys in a transition:

1. **Layer A — Single Read-Only `ProllyProof` (`proof.ts`):**
   * Each `ProllyMerkleStep` encodes `[side (1 B), count (1–4 B), hash (34 B)]` ≈ **39 B**.
   * Total binary Merkle steps across all levels is $S \approx \lceil \log_2 N \rceil + 1$ (independent of $B$!).
   * `ProllyRootHeader` ≈ 110 B; `storageKey` + `valueHash` ≈ 68 B.
   * **Inclusion proof size:** $\approx 180 + 39 \cdot \lceil \log_2 N \rceil + |V|$ bytes (for a ~200 B `VersionedObject`, **~0.65–1.18 KB** from $N = 100$ to $N = 10^6$).
   * **Absence proof size (`between`):** Two adjacent paths; raw $\approx 260 + 78 \cdot \lceil \log_2 N \rceil$ bytes (**~0.8–1.8 KB**); with path-prefix deduplication between adjacent neighbors (`index` and `index + 1`), **~0.5–1.05 KB**.
2. **Layer B — `ProllySpineWitness` per Mutated Table:**
   * Leaf chunk size: $B \times 69\text{ B}$ (**~2.4 KB** at $B=35$; **~1.3 KB** at $B=19$).
   * Branch chunk size: $B \times 104\text{ B}$ (**~3.6 KB** at $B=35$; **~2.0 KB** at $B=19$).
   * Upper levels (especially the root chunk and top branch) are **deduplicated** across all $k$ mutated keys in the same table.
   * Per-table spine bytes for $k$ mutated keys:
     $$\text{Bytes}(N, k, B) \approx \underbrace{110}_{\text{root hdr}} + \underbrace{k_{\text{eff}} \cdot (69 B)}_{\text{leaves}} + \sum_{\ell=1}^{H} \min(k_{\text{eff}}, N / B^{\ell+1}) \cdot (104 B)$$
     where $k_{\text{eff}} \approx 1.06\,k$ accounts for the $\sim 6\%$ probability of touching an adjacent chunk on a boundary split/merge.

#### Concrete Scaling Table ($N = 100$ to $1{,}000{,}000$ Objects, $10{,}000+$ Authors)

Scenario: **Standard 2-in / 2-out owned transfer** (`k = 4` mutations in `objectsRoot`, `k = 2` inserts in `consumedRoot`, `k = 1` update in `headsRoot` at 10,000 authors, `1` read-only `ResourceDef` proof, `1` `authorityRoot` key proof carrying the 1,952 B ML-DSA-65 pubkey, plus ~200 B per object value):

| Scale ($N$ Objects, $A$ Authors) | Tree Height $H$ (`STD` / `CMP`) | Single Read Inclusion Proof (`objectsRoot`) | Single Absence Proof (`consumedRoot`, raw) | Single Author Head Proof (`headsRoot`) | Full 2-in/2-out `TransitionWitness` (`STANDARD`, $B\approx35$) | Full 2-in/2-out `TransitionWitness` (`COMPACT`, $B\approx19$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **$N = 100$, $A = 100$** | 1 / 1 | 0.65 KB | 0.81 KB | 0.49 KB | **18.5 KB** | **12.2 KB** |
| **$N = 10{,}000$, $A = 10{,}000$** | 2 / 3 | 0.92 KB | 1.35 KB | 0.76 KB | **42.1 KB** | **25.8 KB** |
| **$N = 100{,}000$, $A = 10{,}000$** | 3 / 3 | 1.04 KB | 1.59 KB | 0.76 KB | **58.4 KB** | **31.6 KB** |
| **$N = 1{,}000{,}000$, $A = 100{,}000$** | 3–4 / 4 | 1.18 KB | 1.84 KB | 0.88 KB | **74.2 KB** | **42.9 KB** |

**Key Takeaways:**
* **Elimination of the 66-author cliff:** Scaling from 66 authors to **100,000 authors** increases an author-head proof from ~0.5 KB to **0.88 KB** (vs. **~195 MB** under the flat legacy descriptor—a **>200,000×** reduction!).
* **Strict $O(k \log N)$ witness growth:** Even at **1,000,000 active objects and 100,000 authors**, an entire self-contained stateless 2-in/2-out transition witness (including the 1,952-byte ML-DSA-65 authority proof!) fits in **~43 KB** under `PROLLY_CHUNKER_COMPACT` — less than one-third of a 128 KiB transport budget and verifiable in milliseconds in a browser tab or Cloudflare Worker (`workerd`).

---

## 4. Checkpoint Continuation (`chronolog-checkpoint/v3`) & Missing-Node Interruption

### 4.1 `chronolog-checkpoint/v3` Format & Cold-Boot Invariant

Chronolog's firm architectural invariant holds unchanged for ledger domains: **readers start from verified checkpoints and fold only the tail; replaying from genesis is opt-in (`checkpoints.trust = 'none'`).**

Today, [log-session-checkpoint-format.ts](file:///home/werg/chronolog/packages/peer-session/src/log-session-checkpoint-format.ts#L11-L26) encodes `DomainFoldState` (`topics`, `lastOps`, `authorLastOps`) directly inside the checkpoint header (`LOG_CHECKPOINT_FORMAT = 'chronolog-notary-checkpoint/v1'`). Under `CR-3`, Chronolog bumps the domain checkpoint format to **`chronolog-checkpoint/v3`**:

```text
LogCheckpointHeaderV3 := {
  format: 'chronolog-checkpoint/v3',
  logId: bstr(32),
  domain: tstr,
  orderingMode: 'authored-crdt' | 'settled-sequence' | 'causal-object',
  throughHeight: uint64,          // domain InputFrontier watermark (or throughMs for notary logs)
  authorityHeight: uint64,        // linked authority domain height
  authorityRoot: bstr(32),        // authority domain commitment at authorityHeight
  entryCount: uint64,
  withdrawn: uint64,
  lastAuthorKey?: { authorTime: uint64, factId: bstr(32) },

  // Compact O(1) authenticated roots (replaces inline flat arrays!)
  state: {
    domainStateRoot: bstr(32),    // for ledger domains: hashDomain('domainState', cbor(domainStateHeader))
    domainStateHeader?: [domainId, objectsRoot, consumedRoot, resourcesRoot, allowancesRoot, headsRoot, paramsRoot],
    topicsRoot?: bstr(32),        // for general Chronolog domains: @chronolog/prolly(topic -> [programHash, stateCasRef])
    prefixBindingsRoot?: bstr(32),
    headsRoot: bstr(32)           // @chronolog/prolly(tag 0: topicLastOps, tag 1: authorLastOps[principalId])
  },

  // Inline CAS node hashes bundled in this checkpoint (within MAX_PUBLIC_CHECKPOINT_INLINE_BYTES)
  nodes: [bstr(32), ...],
  // Large prolly subtrees or blobs left external for lazy on-demand fetch
  externalRoots: [bstr(32), ...]
}
```

#### Cold-Boot Verification & Installation (`installCheckpoints`)

When a cold device opens a log (`LogSession` / `LogApplicationSession`), `installCheckpoints` preserves every existing security check from [log-session-checkpoints.ts](file:///home/werg/chronolog/packages/peer-session/src/log-session-checkpoints.ts#L161-L218) while keeping header size **O(1) (~500 bytes)** regardless of author or object count:

1. Verify the checkpoint statement is anchored in the sequencer/committee chain (`CertifiedFrontier`) and `header.format === 'chronolog-checkpoint/v3'` matches `session.logId` and `domain`.
2. Verify the authority registers at `authorityHeight` hash to `authorityRoot`, and verify the claimer's ML-DSA-65 signature (`verifyNotaryCheckpoint` / `verifyCheckpointClaim`) belongs to an `owner` or `admin` in those registers.
3. Verify the log is not Paranoid (`approvalScope !== 'every'`), `header.withdrawn >= latest.withdrawn`, and the bundle header hashes to the claimed `stateRoot`.
4. Verify all bundled inline CAS nodes via `cas.putManyVerified()` (enforcing `computeCasHashPure(bytes, links) === hash` and partition scoping).
5. Install the compact `v3` base and fetch/fold **only** facts strictly after `throughHeight` (or `throughMs`).
6. **Cold-read cost:** $O(\text{tail facts})$ ML-DSA-65 verifications and `CRL`/reducer invocations — gated by `log-checkpoint.test.ts` signature/invocation counters.

#### Sparse Continuation (Bounded Inline Budgets)

A ledger domain with 100,000 objects holds ~15–25 MiB of prolly nodes and object blobs—exceeding `MAX_PUBLIC_CHECKPOINT_INLINE_BYTES` (4 MiB) and `PAYLOAD_BUDGET` (2 MiB). Under `chronolog-checkpoint/v3`, `contentClosure` places the compact `ProllyRootHeader`s, top branch levels, executable program dependencies (`crl-interpreter.wasm` config/ASTs), and `paramsRoot` inside `nodes`, while recording deeper prolly subtrees in `externalRoots`. A cold reader boots immediately from the verified root headers and fetches only the $O(\log N)$ prolly chunks touched by tail facts or user queries!

### 4.2 Missing-Node Interruption (`FoldInterruptedError`)

On a sparse checkpoint or during partial replication, a fold step may dereference a prolly chunk or value CAS hash that is not yet stored locally. Chronolog enforces a strict separation between **deterministic application rejections** and **device faults**:

```text
CAS lookup miss during DomainFoldEngine fold
   ├─ getProllyRootInfo / getProllyEntry / mutateProllyTree
   │    throws PROLLY_NODE_MISSING:<hash> or PROLLY_VALUE_MISSING:<hash>
   ▼
DomainFoldEngine interruption boundary (domain-fold.ts:320)
   ├─ Translates strictly into:
   │    FoldInterruptedError({ reason: 'missing-content', missing: [hash], atFactId, folded })
   ├─ Rolls back ALL uncommitted mutations for the interrupted fact (atomic per-fact rollback)
   ├─ NEVER records a `rejected` CommandOutcomeRecord
   └─ Records missing CAS hashes on the session's fetch queue
   ▼
Sync layer fetches missing CAS chunks (verified against exact CAS hashes)
   ▼
DomainFoldEngine resumes from pre-fact ExecutionFrontier
   └─ Deterministic convergence to bit-identical domainStateRoot(d) across all replicas
```

**Why this invariant is load-bearing for ledgers:** If a missing prolly chunk ever returned `null` ("key not found") or produced a deterministic rejection, a replica with a sparse cache could misclassify a spent object as unspent (false double-spend acceptance) or reject a valid payment that another replica accepted—permanently diverging `domainStateRoot(d)`. Raising `FoldInterruptedError` guarantees that **missing data pauses progress without ever forging or diverging state**.

### 4.3 Pre-Launch Clean Cutover (`tendriller` & `chronolog`)

1. **Zero-Migration Checkpoint Upgrade (`v2` → `v3`):**
   Consistent with `log-session-checkpoint-format.ts`'s existing unrecognized-format rule, any device holding a stored pre-`v3` checkpoint base automatically discards the cached base on reopen (all authenticated facts and CAS nodes remain intact), installs a fresh `chronolog-checkpoint/v3` checkpoint from the host/peers if available, or folds once from genesis. Owners/admins automatically publish `chronolog-checkpoint/v3` on the next settlement interval (`checkpoints.publishEvery`). Legacy `chronolog-checkpoint/v2` decoding is removed outright.
2. **Strict 32-Byte `principalId` Everywhere (Zero Dual-Length Shims):**
   Because our live audit of `/home/werg/tendriller` confirmed zero reducer or SQL calls to `ctx.authorLastOpId` or `chronolog_author_last_op`, `headsRoot` (`tag 1`), `ctx.authorLastOpId(principalId)`, and SQL `chronolog_author_last_op(principal_id)` accept **strictly** a 32-byte (64-hex) `principalId` (`INVALID_PRINCIPAL_ID` otherwise). Callers holding a raw 1,952-byte ML-DSA-65 public key convert explicitly via `principalIdOf(pubKey)` rather than carrying a length-sniffing compatibility shim inside the kernel.

---

## 5. Formal Properties & Acceptance Benchmarks

### 5.1 Formal Properties (Lean 4 & Property-Test Obligations)

Every implementation of the authenticated ledger state tree and witness verifier MUST satisfy six formal properties:

| # | Property | Formal Statement | Verification Mechanism |
| :--- | :--- | :--- | :--- |
| **P1** | **Prolly History Independence** | For any two finite mutation sequences $M_1, M_2$ yielding the same logical map $S$, $\text{buildRoot}(M_1) = \text{buildRoot}(M_2)$ bit-for-bit across all peers and runtimes. | Lean 4 theorem over `chunkItems` + `fast-check` random permutation suite. |
| **P2** | **Domain Commitment Isolation (`CR-2`)** | Applying any batch of facts targeting domain $A$ leaves `domainStateRoot(B)` bit-identical for every sibling domain $B \neq A$. | Kernel isolation property tests across multi-domain `LogSession`. |
| **P3** | **Selective-Disclosure Proof Soundness & Completeness** | (a) `verifyProllyProof(R, proveInclusion(S, k))` returns `{ valid: true }` iff $k \in S$; (b) `verifyProllyProof(R, proveAbsence(S, k))` returns `{ valid: true }` iff $k \notin S$; (c) Under SHA-256 collision resistance, no PPT adversary can produce valid proofs for both $k \in S$ and $k \notin S$ (or two distinct values for $k$) under the same root $R$. | Upstream `@chronolog/prolly` proof tests + adversarial mutation fuzzing (tampered counts, non-adjacent brackets, cross-domain replay). |
| **P4** | **Stateless-vs-Full Equivalence** | For every valid pre-state $S$ with root $R = \text{domainStateRoot}(S)$ and every `TransitionIntent` $T$: $\text{verifyAndApplyWitness}(R, T, \text{genWitness}(S, T)) = \text{Ok}(R') \iff \text{applyFull}(S, T) = \text{Ok}(S') \land \text{domainStateRoot}(S') = R'$. | `fast-check` differential suite (10,000+ randomized transitions including splits, merges, boundary deletions, and double-spend rejections). |
| **P5** | **Device-Fault Invariance** | Evicting any subset of CAS nodes from a replica's local store causes `DomainFoldEngine` to throw `FoldInterruptedError` with the exact missing hash(es) and leave state unchanged; restoring those nodes yields the bit-identical `domainStateRoot(d)`. | Fault-injection property test (`page-log-declared-content.property.test.ts` pattern). |
| **P6** | **Zero-Disclosure Confidentiality Bound** | In `hash-keyed` mode: (a) Layer A `ProllyProof` discloses zero plaintext sibling keys and zero sibling value bytes; (b) Layer B `ProllySpineWitness` discloses zero sibling value bytes and zero plaintext keys outside `readKeys ∪ mutatedKeys`. | Byte-level information-leakage audit test verifying canary plaintext keys/values never appear in serialized witnesses. |

### 5.2 Acceptance Benchmarks & Cross-Runtime Gates

Before Phase 1 is marked complete, the authenticated state and witness layer MUST pass the following automated gates across **Node.js**, **Chromium (browser)**, and **Cloudflare Workers (`workerd`)** with **bit-identical** roots and proof hashes:

| Gate | Workload / Dataset | Hard Acceptance Target |
| :--- | :--- | :--- |
| **G1 — 66-Author Cliff Elimination** | 10,000 distinct ML-DSA-65 authors in `headsRoot` (`chronolog-checkpoint/v3`) | Checkpoint header size **≤ 1.5 KiB** (down from ~19.9 MB); single `authorLastOps` proof **≤ 1.0 KiB**; verify **< 0.5 ms**. |
| **G2 — Large-State Read Proofs** | 100,000 active `VersionedObject`s + 100,000 `ConsumedMarker`s (`COMPACT` chunker) | Single inclusion proof **≤ 1.5 KiB**; single absence proof **≤ 2.5 KiB**; verify **< 1.0 ms** on Node, Chromium, and `workerd`. |
| **G3 — Stateless Transition Witness Budget** | 2-in / 2-out owned transfer at 100,000 active objects + 10,000 authors (`COMPACT` chunker) | Full `TransitionWitness` CBOR **≤ 48 KiB** (`≤ 96 KiB` under `STANDARD` chunker); stateless verify + `nextDomainStateRoot` recomputation **≤ 10 ms** on Node, Chromium, and `workerd` (5× headroom inside `workerd`'s 50 ms CPU ceiling). |
| **G4 — Cold-Boot Checkpoint Continuation** | 10,000 historical settled facts + 50 tail facts (`chronolog-checkpoint/v3`) | Exactly **50** tail ML-DSA-65 signature verifications and **50** tail fold invocations (`log-checkpoint.test.ts` counter gate); bit-identical `domainStateRoot` vs. `checkpoints.trust = 'none'` genesis replay. |
| **G5 — Differential Equivalence & Determinism** | `fast-check` 10,000 randomized transition sequences (including chunk splits/merges, empty→non-empty→empty, double-spends, and random CAS eviction) | **0** root divergences between full-state fold and stateless witness verification; **0** byte differences across Node, Chromium, and `workerd`. |
| **G6 — Witness-Completeness Fail-Closed** | Adversarial witness stripping (dropping any single CAS node, swapping a `valueHash`, omitting an adjacent merge chunk) | **100%** fail-closed rejection (`WITNESS_INCOMPLETE` or `CAS_HASH_MISMATCH`); zero false acceptances. |
