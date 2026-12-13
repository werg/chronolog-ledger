# 04 — Mesh Topology, Cross-Log Bridges, Data Availability & L2 Rollups

**Status:** Draft Specification v0.1 (Implementation-Ready)  
**Repository:** `chronolog-ledger` (downstream of [`chronolog`](file:///home/werg/chronolog/AGENTS.md))  
**Dependencies:** [00-ARCHITECTURE.md](00-ARCHITECTURE.md), Spec 02 (`chronolog-wasm/v2`, `$assets`, `$fees`), Spec 03 (`$staking`, `chronolog-pos-consensus/v1`, `chronolog-tsa-consensus/v1`), Spec 05 (`chronolog-stark-vk/v1`, `chronolog-stark-proof/v1`, `chronolog:zk`), Upstream Hook **`UP-2`** (`@chronolog/records`).  
**Scope:** Symmetric mesh light-client registry (`$peers`), canonical Merkle state inclusion & non-inclusion proofs (`chronolog-state-proof/v1`, `chronolog:merkle`), IBC-style cross-log messaging & linear-asset bridges (`chronolog-bridge-packet/v1`), L2 sublog registration & Data Availability (`$l2`, `chronolog-da-cert/v1`), forced-inclusion escape hatches, optimistic dispute settlement via `$builders` + `chronolog-drv/v2` (`chronolog-l2-anchor/v1`), zero-delay PQ STARK finality upgrade, and formal/DST verification obligations.

---

## 0. Architectural Invariants & Cross-Spec Alignment

Chronolog Ledger connects sovereign Chronolog logs into a **symmetric mesh** that naturally subsumes hierarchical L1↔L2 rollups without introducing a separate L2 chain protocol. Every log runs the same `TopicKernel`, produces the same partitioned Merkle roots (`chronolog/state/v4`, `chronolog-state/v2`, `chronolog-exec/v4`, `chronolog-cas-map/v1`), and exposes the same `$peers` and `$l2` control topics in its public `$*` partition (ensuring blind-host replayability on private logs).

### 0.1 Core Safety & Liveness Invariants

1. **I1 — Cross-Log Asset Conservation:** Across any set of logs connected by canonical bridge channels, for every native `AssetId` locked on its origin log, the sum of minted wrapped supply across all destination logs MUST NEVER exceed the net escrowed balance in origin bridge `Vault`s, even under Byzantine relayers, packet timeouts, or adversarial child forks.
2. **I2 — Exact Cryptographic Proof Soundness:** `verifyStateProof` over `chronolog-state-proof/v1` accepts an inclusion proof for `(partition, target, value)` if and only if that exact value is committed under the verified `stateRoot`, and accepts a non-inclusion proof if and only if no entry exists at that path/key under the verified `stateRoot` (assuming SHA-256 collision resistance).
3. **I3 — Fork Non-Spoofing:** Because Chronolog fork lineage commits `branchId = hashDomain('chronolog/fork/v1', canonicalCbor([parentId, originId]))`, a forked child log ALWAYS has `childLogId ≠ parentLogId` and can NEVER satisfy `$peers[parentLogId]` verification or unlock parent bridge vaults.
4. **I4 — Explicit Finality Propagation:** A cross-log state proof inherits the exact `FinalityTier` (`'tsa-soft'`, `'bft-prefix'`, `'hub-optimistic'`, or `'zk-final'`) of the `$peers` header it anchors to. Provisional (`'provisional'`) and unfinalized eventual (`'local-eventual'`) states are NEVER eligible for `$peers` registration or bridge settlement.
5. **I5 — Data Availability Before Optimistic Finality:** No `chronolog-l2-anchor/v1` may enter `PENDING_CHALLENGE` or transition to `'hub-optimistic'` without a verified `chronolog-da-cert/v1` proving that full replay inputs are available to watchers.
6. **I6 — Censorship Escape Liveness:** Any user whose L2 operation is censored by an L2 sequencer can force inclusion via the parent hub's `$l2` queue; failure to include within `maxForcedInclusionDelayHeights` deterministically rejects the anchor (`consensus:forced_inclusion_missed`), slashes the sequencer bond, and activates escape-hatch withdrawals.

---

## 1. Mesh-First Topology & Foreign Light-Client Registry (`$peers`)

### 1.1 Protocol Symmetry

There is no privileged "hub-only" wire protocol. Any Chronolog log `A` (Mainnet L1, another sovereign L1, an L2 sublog, an enterprise consortium log, or a personal side log) may register any other log `B` in `A`'s public `$peers` control topic.

* **Bi-directional L1 ↔ L1 Mesh:** Log `A` tracks `B` in `A.$peers` and `B` tracks `A` in `B.$peers`.
* **Parent Hub ↔ Child L2:** Hub `H` registers child L2 `L` in `H.$l2` (and automatically mirrors finalized L2 anchors into `H.$peers[L]`); child `L` registers hub `H` in `L.$peers[H]` to process L1 → L2 deposits and forced inclusions.
* **Transitive L2 ↔ L2 via Shared Hub:** L2 `L1` tracks hub `H` in `L1.$peers[H]` and registers sibling `L2` in `L1.$peers[L2]` with settlement mode `'hub-anchored'` (pointing to `H`). `L1` verifies `L2`'s `stateRoot` via a `chronolog-state-proof/v1` into `H.$l2` without running `L2`'s sequencer consensus directly.

Because `$peers` is a `$*` control topic, it lives strictly in the **`public` partition** (`partitionOfTopic` returns `'public'`), is mutated only by `visibility: 'public'` operations, and is identically derived by blind hosts (`blindHostMode: true`).

### 1.2 `$peers` On-Log State Schema

To keep JSON topic state compact while scaling to millions of tracked headers and channels, `$peers` stores bounded metadata in JSON and delegates unbounded tables to `chronolog-cas-map/v1` roots (all stored in public CAS):

```ts
export interface PeersTopicState {
  readonly version: 1
  /** Map from foreign logId (64-hex) to its light-client state descriptor. */
  readonly peers: Readonly<Record<string, PeerLightClientRecord>>
  /** `chronolog-cas-map/v1` (kind: 'peer-channel') keyed by channelId (32-byte digest). */
  readonly channelsRoot: string | null // "cas:sha256-<64-hex>" | null
}

export type PeerSettlementClass =
  | 'pos-bft'           // Raw ML-DSA-65 stake-weighted quorum cert (chronolog-pos-consensus/v1)
  | 'pos-stark'         // PQ STARK-aggregated BFT quorum cert (chronolog-stark-proof/v1)
  | 'tsa-soft'          // Trusted Time Authority / soft-sequencer cert (chronolog-tsa-consensus/v1)
  | 'hub-anchored'      // Finalized L2 anchor proved inside a tracked parent hub's $l2 topic

export interface PeerLightClientRecord {
  readonly logId: string                  // 64-hex foreign genesisLogId (immutable)
  readonly partition: Partition           // Foreign settled partition tracked ('public' | 'log' | {kind:'topics',...} | {kind:'group',...})
  readonly settlementClass: PeerSettlementClass
  /** Lowest FinalityTier this peer may certify: 'tsa-soft' | 'bft-prefix' | 'hub-optimistic' | 'zk-final'. */
  readonly maxFinalityTier: 'tsa-soft' | 'bft-prefix' | 'hub-optimistic' | 'zk-final'
  /** Current active ConsensusContract epoch on the foreign log. */
  readonly latestEpoch: number
  /** Latest verified foreign settled height. */
  readonly latestHeight: number
  /** Latest verified foreign SettlementStatement id (64-hex). */
  readonly latestStatementId: string
  /** Latest verified foreign stateRoot (64-hex, chronolog/state/v4). */
  readonly latestStateRoot: string
  /** Optional parent hub logId (required iff settlementClass === 'hub-anchored'). */
  readonly anchorHubLogId: string | null
  /** Optional pinned PQ STARK verifying key CAS ref (chronolog-stark-vk/v1) for 'pos-stark'. */
  readonly starkVkRef: string | null
  /** Number of recent verified heights retained in headersRoot before pruning (min 256, default 100_000). */
  readonly retentionHeights: number
  /** Frozen permanently on provable equivocation (consensus:tsa_equivocation or BFT double-sign). */
  readonly frozen: boolean
  readonly frozenReason: string | null
  readonly frozenEvidenceRef: string | null
  /** `chronolog-cas-map/v1` (kind: 'peer-epoch') keyed by sha256(uint64be(epoch)) -> ConsensusContract + contractId. */
  readonly epochsRoot: string             // "cas:sha256-<64-hex>"
  /** `chronolog-cas-map/v1` (kind: 'peer-header') keyed by sha256(uint64be(height)) -> VerifiedPeerHeader. */
  readonly headersRoot: string            // "cas:sha256-<64-hex>"
}

export interface VerifiedPeerHeader {
  readonly height: number
  readonly epoch: number
  readonly statementId: string            // 64-hex settlementStatementId(statement)
  readonly predecessor: string | null     // 64-hex previous statementId (or null for genesis/checkpoint)
  readonly throughMs: number              // Inclusive foreign authored time boundary
  readonly stateRoot: string              // 64-hex chronolog/state/v4 root
  readonly partitionRoots: Readonly<Record<string, string>> // partition -> 64-hex chronolog-state/v2 root
  readonly historyDigest: string          // 64-hex chronolog/history/v2 digest
  readonly finalityTier: 'tsa-soft' | 'bft-prefix' | 'hub-optimistic' | 'zk-final'
  readonly verifiedAtLocalHeight: number  // Local settled height when accepted into $peers
}
```

#### Key Derivation for `chronolog-cas-map/v1` Tables in `$peers`

Because `chronolog-cas-map/v1` requires 32-byte digest keys (`[0-9a-f]{64}`), integer indices map deterministically via:
* `epochKey(epoch: u64) = SHA-256(encodeCanonicalCbor(['peer-epoch', epoch]))`
* `heightKey(height: u64) = SHA-256(encodeCanonicalCbor(['peer-header', height]))`

Every header commitment binds `stateRoot` AND `partitionRoots` directly so light-client proofs targeting a specific partition `p` can start either from `stateRoot` (`chronolog/state/v4`) or directly from a verified `partitionRoots[p]` (`chronolog-state/v2`). When both are supplied, `$peers` enforces:
```text
combineStateRoots(partitionRoots) == stateRoot   (when full partition set is public)
```
For private foreign logs where the verifying log only tracks the foreign `public` partition, `partitionRoots` contains `{ public: <64-hex> }`, and `stateRoot` commits the full foreign state (or equals `combineStateRoots({ public })` on public-only logs).

### 1.3 Foreign `SettlementStatement` State-Commitment Binding

In upstream `@chronolog/authority`, a `SettlementStatement` (`chronolog-input-settlement/v1`) has fields:
`{ format, logId, contract, epoch, height, predecessor, throughMs, delta, next, context }`.

For ledger-enabled logs (Spec 03), every finalized `SettlementStatement.context` MUST carry the deterministic state commitment object for the state materialized immediately after applying `delta` at `height`:

```ts
export interface LedgerSettlementContext {
  readonly ledgerContextVersion: 1
  readonly stateRoot: string                              // 64-hex chronolog/state/v4
  readonly partitionRoots: Readonly<Record<string, string>> // At least the settled partition(s) + 'public'
  readonly historyDigest: string                          // 64-hex chronolog/history/v2
  readonly validatorSetHash?: string                      // 64-hex (for pos-bft / pos-stark epoch transitions)
  readonly atomicBundleRoot?: string | null               // Optional 64-hex root for shared-sequencer bundles (§3.5)
}
```

Because `settlementStatementId(statement)` hashes canonical JSON over all fields including `context`, every consensus quorum signature (`chronolog-ledger/pos-vote/v1`), TSA signature (`chronolog-ledger/tsa-batch/v1`), and PQ STARK aggregation proof (`chronolog-ledger/stark-pub/v1`) cryptographically binds `stateRoot`, `partitionRoots`, and `historyDigest` at `height`.

### 1.4 Verification Across All Four Settlement Classes

When `updatePeerHeader` is submitted to `$peers` for `peerLogId`:

1. **Pre-checks (all classes):**
   * Look up `peer = state.peers[peerLogId]`. If missing, reject with `mesh:unknown_peer_epoch`.
   * If `peer.frozen === true`, reject with `mesh:invalid_state_proof` (`detail: 'peer_frozen'`).
   * Verify `statement.logId === peer.logId` (exact 64-hex equality — enforces fork isolation).
   * Look up `contract = epochsMap[epochKey(statement.epoch)]`. If missing, reject with `mesh:unknown_peer_epoch`.
   * Verify `statement.contract === consensusContractId(contract)`.
   * Verify `statement.height > peer.latestHeight` (or, for backfilling within `retentionHeights`, verify predecessor hash chain against an already-verified header without overwriting existing heights).
   * If `statement.height === peer.latestHeight + 1`, require `statement.predecessor === peer.latestStatementId`.
   * Verify `statement.context` conforms to `LedgerSettlementContext` and all hashes are valid 64-hex digests.

2. **Class-Specific Verification:**

   * **Class A: `'pos-bft'` (Raw ML-DSA-65 Quorum Cert — `chronolog-pos-consensus/v1`)**
     * Loads the active epoch's validator list `{ pubKey, stakeWeight }[]` and `totalStake` from `contract.config` (`chronolog-pos-consensus/v1`).
     * Computes `voteDigest = hashDomain('chronolog-ledger/pos-vote/v1', encodeCanonicalCbor([statement.logId, statement.epoch, statement.height, settlementStatementId(statement)]))`.
     * Verifies each ML-DSA-65 signature in `proof.commit.signatures` via `chronolog:crypto` (`verifyMLDSA65Sync`, FIPS 204 context `chronolog/ML-DSA-65/v1`), ensuring strictly ascending distinct signer indices and zero duplicate validators.
     * Sums verified `stakeWeight` using exact checked integer arithmetic; requires `signedStake * 3 > totalStake * 2` (strict `> 2/3` supermajority).
     * **Epoch Transition:** If `statement.next !== null`, validates `statement.next.epoch === statement.epoch + 1`, `statement.next.partition` matches `peer.partition`, and inserts `statement.next` into `epochsRoot` at `epochKey(statement.epoch + 1)`.
     * **Skipping intermediate heights within an epoch:** Permitted as long as `statement.epoch === peer.latestEpoch` (same validator set signs the newer height directly, achieving `O(1)` light-client sync within an epoch; skipping across an epoch boundary MUST present the epoch-transition statement where `statement.next !== null` for each crossed epoch).
     * Assigns `finalityTier = 'bft-prefix'`.

   * **Class B: `'pos-stark'` (PQ STARK-Aggregated Quorum Cert — Spec 05)**
     * Eliminates `O(V × 3,309 B)` raw ML-DSA-65 signature payloads on-log for large validator sets.
     * Reads `starkProof` (`chronolog-stark-proof/v1`) and verifies against `peer.starkVkRef` (`chronolog-stark-vk/v1`) via the `chronolog:zk` host intrinsic.
     * Constructs canonical public inputs transcript:
       `pubDigest = hashDomain('chronolog-ledger/stark-pub/v1', encodeCanonicalCbor(['pos-quorum', peer.logId, fromEpoch, toEpoch, contractId(fromEpoch), contractId(toEpoch), statement.height, settlementStatementId(statement), statement.context.stateRoot, statement.context.historyDigest]))`.
     * Rejects with `zk:invalid_proof`, `zk:unsupported_vk`, or `zk:public_input_mismatch` on failure.
     * Supports multi-epoch STARK recursion (proving a chain of `statement.next` transitions from `fromEpoch` to `toEpoch` in one constant-size proof) and records the verified `toEpoch` `ConsensusContract` in `epochsRoot`.
     * Assigns `finalityTier = 'zk-final'` (or `'bft-prefix'` if `peer.maxFinalityTier === 'bft-prefix'`).

   * **Class C: `'tsa-soft'` (Trusted Time Authority / Soft-Sequencer — `chronolog-tsa-consensus/v1`)**
     * Loads authorized TSA sequencer ML-DSA-65 key(s) and threshold `t` from `contract.config` (`chronolog-tsa-consensus/v1`).
     * Computes `batchDigest = hashDomain('chronolog-ledger/tsa-batch/v1', encodeCanonicalCbor([statement.logId, statement.epoch, statement.height, statement.predecessor, statement.throughMs, statement.delta, settlementStatementId(statement)]))`.
     * Verifies `>= t` distinct ML-DSA-65 signatures.
     * Assigns `finalityTier = 'tsa-soft'`.
     * **Equivocation Freezing (`freezeOnEquivocation`):** Anyone may submit two distinct validly-signed `SettlementStatement`s `(S1, S2)` for the same `(peer.logId, epoch, height)` with `settlementStatementId(S1) !== settlementStatementId(S2)` (or two statements where `S2.height > S1.height` and `S2.throughMs < S1.throughMs`). Verification sets `peer.frozen = true`, `peer.frozenReason = 'consensus:tsa_equivocation'`, and pins the equivocation evidence CAS ref (`hashDomain('chronolog-ledger/slashing/v1', ...)`). All bridge channels over a frozen peer immediately reject inbound mints/unlocks.

   * **Class D: `'hub-anchored'` (Parent-Hub Finalized L2 Header)**
     * Looks up `hub = state.peers[peer.anchorHubLogId]`; requires `hub !== undefined && !hub.frozen`.
     * Verifies a `chronolog-state-proof/v1` (§2) anchored to a verified header in `hub.headersRoot` (whose `finalityTier` MUST be `'bft-prefix'` or `'zk-final'`), proving that `hub.$l2.sublogs[peer.logId].anchors[anchorIndex]` exists with status `FINALIZED_OPTIMISTIC` or `FINALIZED_ZK` and commits `(nextStateRoot, nextPartitionRoots, nextHistoryDigest, l2Height)`.
     * Assigns `finalityTier = 'hub-optimistic'` (if `FINALIZED_OPTIMISTIC`) or `'zk-final'` (if `FINALIZED_ZK`).

### 1.5 `$peers` Command & Query Surface

| Action / Query | Authorization | Semantics & Error Codes |
| :--- | :--- | :--- |
| `{ action: 'registerPeer', logId, partition, settlementClass, initialContract, initialStatement, initialProof, anchorHubLogId?, starkVkRef?, retentionHeights? }` | `$gov` / `administrator` (on permissioned logs) or constitutional `$gov` proposal (on Mainnet) | Registers new peer light client; verifies initial anchor proof; fails with `mesh:invalid_state_proof` or `ledger:capability_denied`. |
| `{ action: 'updatePeerHeader', logId, statement, proof }` | Permissionless (any writer paying `$fees` gas) | Advances light client; fails with `mesh:unknown_peer_epoch`, `mesh:invalid_state_proof`, `zk:invalid_proof`. |
| `{ action: 'freezeOnEquivocation', logId, evidence }` | Permissionless (gas refunded + optional bounty) | Permanently freezes peer on valid double-sign/time-regression proof; fails with `consensus:slash_evidence_invalid`. |
| `{ action: 'openChannel' \| 'tryChannel' \| 'ackChannel' \| 'confirmChannel', ... }` | Bridge contract / authorized creator | Executes 4-step IBC channel handshake (§3.2). |
| Query `{ kind: 'getPeer', logId }` | Public read | Returns `PeerLightClientRecord`. |
| Query `{ kind: 'getHeader', logId, height }` | Public read | Returns `VerifiedPeerHeader \| null` from `headersRoot`. |
| Query `{ kind: 'getChannel', channelId }` | Public read | Returns `BridgeChannelRecord \| null` from `channelsRoot`. |

---

## 2. Canonical Merkle State-Inclusion & Non-Inclusion Proofs (`chronolog-state-proof/v1`, Upstream Hook `UP-2`)

Upstream Hook **`UP-2`** adds a canonical, zero-native-dependency Merkle proof generator and verifier to `@chronolog/records` (and exports it into `chronolog-wasm/v2` via the deterministic `chronolog:merkle` host intrinsic).

### 2.1 Exact Upstream Chronolog Commitment Chain

Every proof verifies a contiguous cryptographic hash chain matching Chronolog's exact production hash functions in `@chronolog/canonical`, `@chronolog/records`, and `@chronolog/materializer`:

```text
Domain Hash (Upstream @chronolog/canonical):
  hashDomain(domain, payload) = SHA-256( uint32be(len(utf8(domain))) || utf8(domain) || 0x00 || payload )

Layer 1 — Combined State Root (chronolog/state/v4):
  stateRoot = hashDomain(
    'chronolog/state/v4',
    encodeCanonicalCbor( Map<partitionName: tstr, partitionRootHex: tstr(64)> )
  )

Layer 2 — Partition State Root (chronolog/partition-state/v1 + chronolog-state/v2):
  partitionRoot(p) = hashDomain(
    'chronolog/partition-state/v1',
    encodeCanonicalCbor([
      'chronolog-state/v2',
      p,                                          // partition id string ('public', 'default', or 64-hex group)
      Map<topicName: tstr, topicHashHex: tstr(64)>,
      executionRootRef | null                     // "cas:sha256-<64-hex>" or null
    ])
  )

Layer 3A — Merkle JSON-Tree Topic State (chronolog/topic/v2):
  For primitive v (null | bool | tstr | safe-int | { "$f": decimalText }):
    H(v) = hashDomain('chronolog/topic/v2', encodeCanonicalCbor(primitiveCbor(v)))
  For container c (array or object):
    H(c) = hashDomain('chronolog/topic/v2', encodeCanonicalCbor(shallow(c)))
    where shallow(c) keeps primitive children inline and replaces every child container
    with the 32-byte CBOR byte string bstr(32) of its H(child).
    (Injective because JSON values never contain CBOR byte strings.)

Layer 3B — Explicit Execution Partition Descriptor (chronolog-exec/v4 CAS node):
  casHash(bytes, links) = hashDomain(
    'chronolog/cas/v1',
    encodeCanonicalCbor([ bytes, sortedUniqueLinksAsBstr32 ])
  )
  execBytes = encodeCanonicalCbor([
    'chronolog-exec/v4',
    opsRootBstr32 | null,
    handlesRootBstr32 | null,
    [ [topicName: tstr, headBstr32], ... ],       // strictly ascending topicName
    [ [authorPubKeyBstr1952, [generation: uint, opIdBstr32, authorTimestampMs: uint]], ... ],
    [ [epochKey: tstr, count: uint], ... ]
  ])
  execLinks = sortedUnique([opsRoot, handlesRoot].filter(nonNull))

Layer 3C — Persistent 16-Way HAMT (chronolog-cas-map/v1):
  CAS_MAP_LEAF_MAX = 32, FANOUT = 16, maxDepth = 63 (branches forbidden at depth 63).
  position(key32) = SHA-256( utf8("chronolog-cas-map/v1 position") || key32 )   // raw concat, 61 bytes total
  Leaf node (type = 0):
    bytes = encodeCanonicalCbor(['chronolog-cas-map/v1', kind, 0, [ [keyBstr32, valCbor], ... ]])
    links = sortedUnique( flatMap(entries, e => codec.links(e.val)) )
    Invariants: 1 <= len <= 32; keys strictly ascending; every key's position shares path prefix[0..depth-1].
  Branch node (type = 1):
    bytes = encodeCanonicalCbor(['chronolog-cas-map/v1', kind, 1, [ [nibble: 0..15, childHashBstr32, count: uint], ... ]])
    links = sortedUnique( children.map(c => c.childHash) )
    Invariants: 1 <= len <= 16; nibbles strictly ascending; count >= 1; sum(count) > 32; depth < 63.
```

> **Critical Detail on `position(key32)`:** Upstream `cas-map.ts` computes `SHA-256(utf8("chronolog-cas-map/v1 position") || key32)` using direct byte concatenation (29 ASCII bytes + 32 raw key bytes = 61 bytes), *without* the `uint32be || domain || 0x00` framing of `hashDomain`. Proof generators and verifiers MUST match this byte-for-byte.

### 2.2 Canonical CBOR Schema: `chronolog-state-proof/v1`

A `chronolog-state-proof/v1` record is encoded in **canonical CBOR** (`@chronolog/canonical`) as a top-level CBOR array so every field order is fixed and compact:

```cddl
state-proof-v1 = [
  format:         "chronolog-state-proof/v1",
  anchor-mode:    0 / 1,                        ; 0 = anchored to stateRoot; 1 = anchored directly to partitionRoot
  partition:      tstr,                         ; e.g. "public", "default", or 64-hex group id
  state-step:     state-step-witness / null,    ; REQUIRED iff anchor-mode == 0; null iff anchor-mode == 1
  partition-step: partition-step-witness,       ; Proves topicHash(t) or executionRoot inside partitionRoot(p)
  target-kind:    0 / 1 / 2,                    ; 0 = topic JSON path only
                                                ; 1 = topic JSON path -> CAS ref -> chronolog-cas-map/v1
                                                ; 2 = executionRoot (chronolog-exec/v4) -> ops/handles cas-map or register
  existence:      0 / 1,                        ; 0 = non-inclusion proof; 1 = inclusion proof
  json-proof:     json-path-proof / null,       ; Present iff target-kind == 0 or 1
  exec-proof:     exec-proof-witness / null,    ; Present iff target-kind == 2
  cas-map-proof:  cas-map-proof-witness / null  ; Present iff target-kind == 1, or target-kind == 2 (ops/handles map)
]

; Layer 1: proves partitionRoot(partition) inside stateRoot (chronolog/state/v4)
state-step-witness = [
  ; Exact sorted map entries of all partitions committed in stateRoot:
  entries: [ + [ partition-id: tstr, partition-root-hex: tstr ] ]
]

; Layer 2: proves topicHash(topic) or executionRoot inside partitionRoot(partition) (chronolog-state/v2)
partition-step-witness = [
  ; Exact topic hash map entries committed in chronolog-state/v2:
  topic-entries:  [ * [ topic-name: tstr, topic-hash-hex: tstr ] ],
  execution-root: tstr / null                   ; "cas:sha256-<64-hex>" or null
]

; Layer 3A: Merkle JSON-tree path inside chronolog/topic/v2
json-path-proof = [
  topic:          tstr,                         ; Target topic name in partition-step-witness
  path:           [ * (tstr / uint) ],          ; JSON path segments (object key or array index), len <= 32
  ; Shallow canonical CBOR frames along path[0..m-1], starting from topic root container:
  ; For inclusion: m == len(path) (if target is primitive or container) or m == len(path)+1 (if container value opened)
  ; For non-inclusion: 1 <= m <= len(path), ending at the shallow frame proving absence
  frames:         [ * bstr ],                   ; Each bstr is raw canonical CBOR of shallow(container)
  ; For inclusion of a container whose full value is asserted (optional; if null, proof returns container hash bstr(32)):
  terminal-leaf:  bstr / null                   ; Canonical CBOR of primitive/shallow container if path == []
]

; Layer 3B: Explicit execution-state witness (chronolog-exec/v4)
exec-proof-witness = [
  ; Raw canonical CBOR bytes of chronolog-exec/v4 descriptor:
  descriptor-bytes: bstr,
  ; Target inside chronolog-exec/v4:
  ;   0 = opsRoot (kind 'exec-op')
  ;   1 = handlesRoot (kind 'exec-handle')
  ;   2 = topicHeads[topicName]
  ;   3 = authorHeads[authorPubKey]
  ;   4 = epochCounts[epochKey]
  exec-target:    0 / 1 / 2 / 3 / 4,
  register-key:   tstr / bstr / null            ; Present for exec-target 2, 3, or 4; null for 0 or 1
]

; Layer 3C: chronolog-cas-map/v1 inclusion or non-inclusion path
cas-map-proof-witness = [
  kind:           tstr,                         ; Exact CasMapCodec.kind (e.g. 'exec-op', 'bridge-outbox', 'vault-map')
  key:            bstr .size 32,                ; 32-byte lookup key
  ; Nodes from depth 0 downward along position(key):
  ;   Empty map (non-inclusion Case A): nodes == [] and expectedMapRoot == null
  ;   Empty nibble slot (non-inclusion Case B): nodes ends at branch node missing nibble position(key)[d]
  ;   Leaf (inclusion or non-inclusion Case C): nodes ends at leaf node at depth d
  nodes:          [ * [ node-bytes: bstr, node-links: [ * (bstr .size 32) ] ] ]
]
```

### 2.3 Hard Verification Limits (Anti-DoS)

Every verifier (`@chronolog/records` and `chronolog:merkle`) MUST enforce these static decode and execution ceilings before hashing:

| Parameter | Limit | Rejection Error |
| :--- | :---: | :--- |
| Max serialized `chronolog-state-proof/v1` size | `131,072` bytes (128 KiB) | `mesh:invalid_state_proof` |
| Max CBOR nesting depth | `32` | `mesh:invalid_state_proof` |
| Max `state-step.entries` count | `1,024` | `mesh:invalid_state_proof` |
| Max `partition-step.topic-entries` count | `4,096` | `mesh:invalid_state_proof` |
| Max `json-proof.path` length & `frames` count | `32` (`JSON_MAX_DEPTH`) | `mesh:invalid_state_proof` |
| Max `cas-map-proof.nodes` length | `64` (depths `0..63`) | `mesh:invalid_state_proof` |
| Max individual CAS node `node-bytes` | `65,536` bytes (64 KiB) | `mesh:invalid_state_proof` |

### 2.4 Exact Deterministic Verification Algorithm

`verifyStateProof(trustedRootHex, proofBytes, expectedQuery)` executes the following pure, deterministic algorithm with zero I/O, zero clocks, and zero floating-point operations:

```text
Algorithm VerifyStateProof(trustedRootHex, proofBytes, expectedQuery):
  1. Decode proofBytes using assertCanonicalCbor(proofBytes, PROOF_LIMITS).
     Validate exact 10-element array structure and format == "chronolog-state-proof/v1".
     If malformed -> return Err("mesh:invalid_state_proof", "cbor_schema").

  2. LAYER 1 (State Root -> Partition Root):
     If anchorMode == 0:
       Require stateStep != null.
       Verify stateStep.entries has strictly ascending unique partition names and valid 64-hex hashes.
       Recompute computedStateRoot = hex(hashDomain("chronolog/state/v4",
           encodeCanonicalCbor(Map(stateStep.entries)))).
       Require computedStateRoot == trustedRootHex.
       Look up partitionRootHex = stateStep.entries[partition].
       If absent ->
         If existence == 0 and expectedQuery targets a missing partition -> return Ok(Excluded).
         Else -> return Err("mesh:invalid_state_proof", "partition_missing").
     Else (anchorMode == 1):
       Require stateStep == null.
       partitionRootHex = trustedRootHex.

  3. LAYER 2 (Partition Root -> Topic Hash / Execution Root):
     Verify partitionStep.topicEntries has strictly ascending unique topic names and 64-hex hashes.
     If partitionStep.executionRoot != null, verify matches /^cas:sha256-[0-9a-f]{64}$/.
     Recompute computedPartitionRoot = hex(hashDomain("chronolog/partition-state/v1",
         encodeCanonicalCbor([
           "chronolog-state/v2",
           partition,
           Map(partitionStep.topicEntries),
           partitionStep.executionRoot
         ]))).
     Require computedPartitionRoot == partitionRootHex.

  4. LAYER 3A (JSON-Tree Proof, when targetKind in {0, 1}):
     Require jsonProof != null and execProof == null.
     Look up topicHashHex = partitionStep.topicEntries[jsonProof.topic].
     If topicHashHex == undefined:
       If existence == 0 and targetKind == 0 -> return Ok(Excluded).
       Else -> return Err("mesh:invalid_state_proof", "topic_missing").
     Run VerifyJsonTreePath(topicHashHex, jsonProof, existence):
       - Start expectedHash = hexToBytes(topicHashHex).
       - If path == []:
           Require frames == [] and terminalLeaf != null.
           Verify hashDomain("chronolog/topic/v2", terminalLeaf) == expectedHash.
           Validate terminalLeaf is canonical CBOR matching json-tree rules.
           resolvedValue = decode(terminalLeaf).
       - Else walk i = 0 .. len(frames) - 1:
           frameBytes = frames[i].
           Verify assertCanonicalCbor(frameBytes) and hashDomain("chronolog/topic/v2", frameBytes) == expectedHash.
           container = decode(frameBytes).
           Require container is CBOR Map (if path[i] is tstr) or CBOR Array (if path[i] is uint);
           if container is a primitive or wrong container kind:
             If existence == 0 and i == len(frames) - 1 -> return Ok(Excluded).
             Else -> return Err("mesh:invalid_state_proof", "json_type_mismatch").
           Check lookup of segment = path[i] in container:
             If segment missing (absent key or index >= array.length):
               If existence == 0 and i == len(frames) - 1 -> return Ok(Excluded).
               Else -> return Err("mesh:invalid_state_proof", "json_key_missing").
             child = container[segment].
             If i < len(path) - 1:
               // Must descend into child container, which MUST be a 32-byte digest bstr(32)
               If child is NOT bstr(32):
                 If existence == 0 and i == len(frames) - 1 -> return Ok(Excluded).
                 Else -> return Err("mesh:invalid_state_proof", "json_non_container_intermediate").
               expectedHash = child.
             Else (i == len(path) - 1):
               // Terminal segment reached!
               If existence == 0 and targetKind == 0:
                 return Err("mesh:invalid_state_proof", "target_exists_on_non_inclusion").
               If child is bstr(32) and frames.length == path.length + 1:
                 // Next frame opens the terminal container itself
                 expectedHash = child; continue.
               resolvedValue = child.
     If targetKind == 0:
       Return Ok(Included(resolvedValue)).
     If targetKind == 1:
       // resolvedValue MUST be either null (empty cas-map) or "cas:sha256-<64-hex>"
       If resolvedValue === null: mapRootHex = null.
       Else if resolvedValue matches /^cas:sha256-([0-9a-f]{64})$/: mapRootHex = $1.
       Else -> return Err("mesh:invalid_state_proof", "invalid_cas_map_ref").
       Proceed to Step 6 with (mapRootHex, casMapProof, existence).

  5. LAYER 3B (Execution-State Proof, when targetKind == 2):
     Require execProof != null and jsonProof == null.
     If partitionStep.executionRoot == null:
       If existence == 0 -> return Ok(Excluded).
       Else -> return Err("mesh:invalid_state_proof", "execution_root_null").
     Decode desc = decodeDescriptor(execProof.descriptorBytes):
       - Must be canonical CBOR 6-element array starting with "chronolog-exec/v4".
       - Recompute expectedLinks = sortedUnique([opsHash, handlesHash].filter(nonNull)).
       - Recompute execCasHash = computeCasHash(execProof.descriptorBytes, expectedLinks).
       - Require "cas:sha256-" + execCasHash == partitionStep.executionRoot.
     Switch execProof.execTarget:
       - Case 0 (opsRoot):     Require casMapProof.kind == "exec-op";     go to Step 6 with opsHash.
       - Case 1 (handlesRoot): Require casMapProof.kind == "exec-handle"; go to Step 6 with handlesHash.
       - Case 2 (topicHeads):  Binary search desc.topicHeads for registerKey -> Included(head) or Excluded.
       - Case 3 (authorHeads): Binary search desc.authorHeads for registerKey -> Included(stamp) or Excluded.
       - Case 4 (epochCounts): Binary search desc.epochCounts for registerKey -> Included(count) or Excluded.

  6. LAYER 3C (chronolog-cas-map/v1 Proof Verification):
     Require casMapProof != null.
     Compute posBytes = SHA-256( utf8("chronolog-cas-map/v1 position") || casMapProof.key ).
     posHex = bytesToHex(posBytes) (64 lowercase hex nibbles).

     // Non-inclusion Case A: empty map
     If mapRootHex == null:
       Require casMapProof.nodes.length == 0.
       If existence == 0 -> return Ok(Excluded).
       Else -> return Err("mesh:invalid_state_proof", "empty_map_on_inclusion").

     // Non-empty map: walk from depth = 0 downward
     Require 1 <= casMapProof.nodes.length <= 64.
     expectedHash = mapRootHex.
     claimedCount = undefined. // Root has no parent claim

     For depth = 0 to casMapProof.nodes.length - 1:
       (nodeBytes, nodeLinks) = casMapProof.nodes[depth].
       1. Verify nodeLinks are strictly ascending 32-byte hashes.
       2. Verify computeCasHash(nodeBytes, nodeLinks) == expectedHash.
       3. Decode raw = assertCanonicalCbor(nodeBytes).
       4. Require raw is 4-element array:
            raw[0] == "chronolog-cas-map/v1",
            raw[1] == casMapProof.kind,
            raw[2] in {0n, 1n},
            raw[3] is Array.
       5. If raw[2] == 0n (LEAF NODE):
            Require depth == casMapProof.nodes.length - 1 (leaf MUST be terminal).
            entries = raw[3].
            Require 1 <= entries.length <= 32 (CAS_MAP_LEAF_MAX).
            If claimedCount != undefined: Require entries.length == claimedCount.
            prevKey = null; foundValue = undefined.
            For each [kBytes, valCbor] in entries:
              Require kBytes is bstr(32).
              If prevKey != null: Require kBytes > prevKey (strict unsigned byte ascending).
              prevKey = kBytes.
              // CRITICAL SOUNDNESS CHECK: verify EVERY entry's position prefix matches depth!
              If depth > 0:
                entryPosHex = bytesToHex(SHA-256(utf8("chronolog-cas-map/v1 position") || kBytes)).
                Require entryPosHex[0..depth-1] == posHex[0..depth-1].
              If kBytes == casMapProof.key:
                foundValue = valCbor.
            If existence == 1:
              If foundValue == undefined -> return Err("mesh:invalid_state_proof", "key_absent_in_leaf").
              Return Ok(Included(foundValue)).
            Else (existence == 0 — Non-inclusion Case C):
              If foundValue != undefined -> return Err("mesh:invalid_state_proof", "key_present_on_non_inclusion").
              Return Ok(Excluded).

       6. Else (raw[2] == 1n, BRANCH NODE):
            Require depth < 63 (branches forbidden at depth 63).
            children = raw[3].
            Require 1 <= children.length <= 16.
            prevNibble = -1; sumCount = 0; childLinks = []; matchedChild = null.
            targetNibble = hexNibble(posHex[depth]).
            For each [nibble, childHashBstr32, childCount] in children:
              Require nibble is int in 0..15 and nibble > prevNibble.
              Require childHashBstr32 is bstr(32).
              Require childCount is int >= 1 and childCount <= MAX_SAFE_INTEGER.
              prevNibble = nibble.
              sumCount += childCount.
              childLinks.push(hex(childHashBstr32)).
              If nibble == targetNibble:
                matchedChild = { hash: hex(childHashBstr32), count: childCount }.
            Require sumCount > 32 (CAS_MAP_LEAF_MAX) and isSafeInteger(sumCount).
            If claimedCount != undefined: Require sumCount == claimedCount.
            Require sortedUnique(childLinks) == nodeLinks (exact link binding).

            If matchedChild == null:
              // Non-inclusion Case B: empty nibble slot at this branch!
              Require depth == casMapProof.nodes.length - 1.
              If existence == 0 -> return Ok(Excluded).
              Else -> return Err("mesh:invalid_state_proof", "missing_nibble_on_inclusion").
            Else:
              Require depth < casMapProof.nodes.length - 1 (must continue to matched child).
              expectedHash = matchedChild.hash.
              claimedCount = matchedChild.count.
```

> **Why Leaf Link Validation for Generic `CasMap` Kinds:** Because a generic verifier does not need every application's `CasMapCodec.links` extractor to verify membership, `computeCasHash(nodeBytes, nodeLinks) == expectedHash` ALREADY binds `nodeLinks` into the parent-committed hash. Every branch node's `nodeLinks` IS verified directly against `sortedUnique(childLinks)`. For leaf nodes, `nodeLinks` is authenticated by the CAS hash itself; when a caller supplies a known `CasMapCodec`, the optional `verifyLinks` check additionally asserts `sameLinks(nodeLinks, codec.links(values))`.

### 2.5 `chronolog:merkle` Host Intrinsic (`UP-1` + `UP-2`)

In `chronolog-wasm/v2` (Spec 02), contracts invoke state proof verification via the pure deterministic host intrinsic module `chronolog:merkle`:

```wat
;; Verify a chronolog-state-proof/v1 against a 32-byte trusted root (stateRoot or partitionRoot).
;; Writes canonical CBOR result payload (for inclusion) into out_ptr (up to out_cap).
;; Returns:
;;   >= 0 : verified inclusion (byte length written to out_ptr)
;;    -1  : verified non-inclusion (out_len = 0)
;;    -2  : mesh:invalid_state_proof
;;    -3  : output buffer too small (caller retries with larger buffer)
;; Traps with ledger:gas_limit_exceeded if remaining fuel < deterministic cost.
(import "chronolog:merkle" "verify_state_proof"
  (func $verify_state_proof
    (param $root_ptr i32)        ;; 32 bytes raw root hash
    (param $proof_ptr i32)       ;; chronolog-state-proof/v1 canonical CBOR bytes
    (param $proof_len i32)
    (param $query_ptr i32)       ;; canonical CBOR expected target descriptor
    (param $query_len i32)
    (param $out_ptr i32)
    (param $out_cap i32)
    (result i32)))
```

**Deterministic Fuel Schedule (`chronolog:merkle`):**
Fuel is charged identically on Node, browsers, `workerd`, and the Spec 05 zkVM:
* Base invocation: `2,000` fuel
* CBOR decode & canonical check: `4` fuel per byte of `proofBytes`
* SHA-256 compression: `60` fuel per 64-byte SHA-256 block hashed (state root, partition root, JSON frames, CAS node hashes, and HAMT `positionOf` hashes)
* Per HAMT leaf entry checked: `150` fuel (covers key ordering + prefix check)
* Per JSON frame / HAMT branch hop: `250` fuel

Total worst-case fuel for a depth-8 `chronolog-cas-map/v1` proof over a 10M-entry map (~12 KiB proof) is ~`85,000` fuel—well under a single transaction's budget.

---

## 3. IBC-Style Cross-Log Messaging & Asset Bridges (`chronolog-bridge-packet/v1`)

### 3.1 Canonical Packet Schema (`chronolog-bridge-packet/v1`)

Every cross-log message—asset lock/mint, burn/unlock, escrow settlement, or arbitrary application payload—is committed as a canonical CBOR `chronolog-bridge-packet/v1` object:

```cddl
bridge-packet-v1 = [
  format:          "chronolog-bridge-packet/v1",
  version:         1,
  channel-id:      bstr .size 32,          ; Canonical channel identifier (§3.2)
  sequence:        uint,                   ; Strictly monotonic >= 1 per (channel-id, source-log-id)
  source-log-id:   bstr .size 32,          ; Origin log genesisLogId
  source-partition: tstr,                  ; Origin partition ('public' | 'default' | 64-hex group)
  dest-log-id:     bstr .size 32,          ; Destination log genesisLogId
  dest-partition:  tstr,                   ; Destination partition
  sender:          bstr,                   ; ML-DSA-65 pubkey or contract principal on source log
  receiver:        bstr,                   ; ML-DSA-65 pubkey or contract principal on dest log
  timeout-height:  uint / null,            ; Dest settled height after which packet expires (at least one of height/ms required)
  timeout-ms:      uint / null,            ; Dest throughMs after which packet expires
  kind:            0 / 1 / 2 / 3,          ; 0 = generic-app, 1 = asset-transfer, 2 = asset-burn-unlock, 3 = escrow-claim
  payload:         bstr                    ; Canonical CBOR kind-specific body (max 32,768 bytes)
]
```

**Deterministic Packet Identity:**
```text
packetId = hashDomain(
  'chronolog-ledger/bridge-pkt/v1',
  encodeCanonicalCbor(['packet', packetBytes])
)
```
where `packetBytes` is the exact canonical CBOR encoding of `bridge-packet-v1`. Because `channelId`, `sequence`, `sourceLogId`, `destLogId`, `timeoutHeight`, `timeoutMs`, and `payload` are all committed in `packetId`, no relayer can tamper with routing, recipient, timeout, or amount.

### 3.2 Bidirectional Channels & 4-Step Handshake

Channels connect a specific `(logA, partitionA)` to `(logB, partitionB)` and live in `$peers.channelsRoot` (`chronolog-cas-map/v1`, `kind: 'peer-channel'`).

```ts
export interface BridgeChannelRecord {
  readonly channelId: string               // 64-hex hashDomain('chronolog-ledger/bridge-pkt/v1', cbor(['channel', logA, partA, logB, partB, salt]))
  readonly state: 'INIT' | 'TRYOPEN' | 'OPEN' | 'CLOSED'
  readonly ordering: 'ordered' | 'unordered'
  readonly localPartition: string
  readonly counterpartyLogId: string       // Must exist in $peers
  readonly counterpartyPartition: string
  readonly counterpartyChannelId: string
  /** Minimum FinalityTier required on counterparty's $peers header to accept packets. */
  readonly minFinalityTier: 'tsa-soft' | 'bft-prefix' | 'hub-optimistic' | 'zk-final'
  /** Optional max value per epoch (U256 decimal) when minFinalityTier === 'tsa-soft'. */
  readonly tsaEpochValueCap: string | null
  readonly nextSendSequence: number        // Starts at 1
  readonly nextRecvSequence: number        // Used when ordering === 'ordered'
  /** `chronolog-cas-map/v1` (kind: 'bridge-outbox') keyed by packetId -> packetBytes + status ('SENT'|'ACKED'|'TIMED_OUT'). */
  readonly outboxRoot: string | null
  /** `chronolog-cas-map/v1` (kind: 'bridge-receipt') keyed by packetId -> ackPayloadBytes. */
  readonly receiptsRoot: string | null
}
```

**4-Step Handshake (Permissionless Proof Relay):**
1. **`INIT` (on Log A):** Creator calls `$peers.openChannel`, creating `channelA` with `state = 'INIT'` and deterministic `channelId`.
2. **`TRY` (on Log B):** Relayer submits `chronolog-state-proof/v1` proving `channelA.state == 'INIT'` under a verified header in `B.$peers[A]`. Log B creates `channelB` with `state = 'TRYOPEN'`.
3. **`ACK` (on Log A):** Relayer submits `chronolog-state-proof/v1` proving `channelB.state == 'TRYOPEN'` under a verified header in `A.$peers[B]`. Log A transitions `channelA.state = 'OPEN'`.
4. **`CONFIRM` (on Log B):** Relayer submits `chronolog-state-proof/v1` proving `channelA.state == 'OPEN'` under a verified header in `B.$peers[A]`. Log B transitions `channelB.state = 'OPEN'`.

Once both sides are `OPEN`, packet delivery is 100% permissionless—any relayer (or the user's own browser/device) can fetch a `chronolog-state-proof/v1` and submit it.

### 3.3 Packet Delivery, Anti-Replay & Timeout Proofs

When a relayer submits `recvPacket(packetBytes, inclusionProof, sourceHeaderHeight)` on Destination Log `B`:

1. Verify `channel = B.$peers.channels[packet.channelId]` exists with `state == 'OPEN'`, `destLogId == ctx.logId`, and `destPartition == channel.localPartition`.
2. Load `peer = B.$peers.peers[packet.sourceLogId]`; reject with `mesh:invalid_state_proof` if `peer.frozen`.
3. Load `header = peer.headers[sourceHeaderHeight]`; reject with `mesh:unknown_peer_epoch` if missing, or `mesh:invalid_state_proof` if `finalityRank(header.finalityTier) < finalityRank(channel.minFinalityTier)`.
4. **Timeout Check (Destination Authority):**
   * If `packet.timeoutHeight !== null && currentLocalHeight > packet.timeoutHeight` → reject with **`mesh:packet_expired`**.
   * If `packet.timeoutMs !== null && currentLocalThroughMs > packet.timeoutMs` → reject with **`mesh:packet_expired`**.
5. **Anti-Replay Check:**
   * Look up `packetId` in `channel.receiptsRoot` (`chronolog-cas-map/v1`, `kind: 'bridge-receipt'`). If already present → reject with **`mesh:packet_replayed`**.
   * If `channel.ordering === 'ordered'`, require `packet.sequence === channel.nextRecvSequence` (otherwise reject with `mesh:invalid_state_proof`) and increment `nextRecvSequence`.
   * Record `packetId` in `channel.receiptsRoot` AND emit a logical effect id `ctx.effectId('bridge-recv', packetId)` bound into `chronolog-exec/v4` (`exec-handle`), guaranteeing duplicate-delivery prevention even across selective forks.
6. **Inclusion Verification:** Call `chronolog:merkle.verify_state_proof` anchored at `header.stateRoot` (or `header.partitionRoots['public']`) proving `packetId -> { status: 'SENT', packetBytes }` exists in `source.$peers.channels[channelId].outboxRoot`.
7. Execute the packet's kind-specific handler (e.g., mint wrapped asset) atomically; write acknowledgment bytes into `channel.receiptsRoot[packetId]`.

**Trustless Timeout Refund (via Non-Inclusion Proof):**
If a packet is never delivered before its timeout expires on Destination `B`, the original sender submits `timeoutPacket(packetId, nonInclusionProof, destHeaderHeight)` back to Origin `A`:
1. Verify `outbox[packetId].status === 'SENT'` on `A`.
2. Load finalized `destHeader = A.$peers[B].headers[destHeaderHeight]` (satisfying `channel.minFinalityTier` and `!peer.frozen`).
3. Verify timeout has genuinely elapsed on `B`:
   `(packet.timeoutHeight !== null && destHeader.height > packet.timeoutHeight) || (packet.timeoutMs !== null && destHeader.throughMs > packet.timeoutMs)`.
4. Call `chronolog:merkle.verify_state_proof` with `existence = 0` (**non-inclusion**) anchored at `destHeader.stateRoot`, proving that `packetId` is **ABSENT** from `B.$peers.channels[channelId].receiptsRoot` at `destHeader.height`.
5. Because `B` deterministically rejects `recvPacket` for any height `> timeoutHeight` (or `throughMs > timeoutMs`) with `mesh:packet_expired`, absence at `destHeader.height > timeoutHeight` proves mathematically that `packetId` **can never be executed on `B`**.
6. Origin `A` atomically marks `outbox[packetId].status = 'TIMED_OUT'` and releases the escrowed `Vault` funds back to `packet.sender`.

### 3.4 Canonical Asset Lock / Mint / Burn / Unlock Protocol

The canonical bridge integrates directly with **Spec 02's Linear Asset Kernel** (`$assets`, `Vault`, `Bucket`, `Cap`) so bridged supply obeys compile-time and runtime linear conservation (`ledger:unconsumed_bucket`, `ledger:supply_overflow`, `ledger:insufficient_balance`).

#### 3.4.1 Canonical Wrapped `AssetId` Derivation & Provenance Path

Every asset transferred across a bridge carries an explicit provenance trace:
```ts
export interface AssetTransferPayload {
  /** Ordered hops from native origin: [{ logId, channelId }, ...] */
  readonly trace: readonly { readonly logId: string; readonly channelId: string }[]
  readonly baseAssetId: string       // 64-hex native AssetId on trace[0].logId
  readonly amount: string            // Checked U256 decimal string (> 0)
  readonly decimals: number          // Mirrored from origin chronolog-asset-def/v1
  readonly symbol: string
}
```
* **Forward Hop (Lock on Origin → Mint on Destination):**
  When transferring from `A` to `B` over `channelId`:
  * If the asset is native on `A` (or minted on `A` from a third log `C ≠ B`), the bridge appends `{ logId: A, channelId }` to `trace`.
  * On Destination `B`, the wrapped `AssetId` is deterministically derived using the frozen domain prefixes:
    ```text
    wrappedSalt    = hashDomain('chronolog-ledger/bridge-pkt/v1', encodeCanonicalCbor(['wrapped-asset', trace, baseAssetId]))
    wrappedAssetId = hashDomain('chronolog-ledger/asset/v1', encodeCanonicalCbor([destLogId, BRIDGE_MODULE_PRINCIPAL, wrappedSalt]))
    ```
  * On first arrival, `B`'s bridge contract registers `wrappedAssetId` in `B.$assets` (`chronolog-asset-def/v1`) with `mintAuthority = BRIDGE_MODULE_PRINCIPAL` and `burnAuthority = BRIDGE_MODULE_PRINCIPAL` (linear `Cap` held exclusively by the sealed bridge contract).
* **Reverse Hop (Burn on Destination → Unlock on Origin):**
  When the last hop of `asset.trace` equals `{ logId: destLogId, channelId }`, the transfer is an **unwrap** (`kind = 2: asset-burn-unlock`):
  * Destination `B` atomically **burns** the linear `Bucket` of `wrappedAssetId` via the Asset Kernel (`Cap`), reducing `B.$assets` supply by `amount`, and writes the burn packet into `B`'s `outboxRoot`.
  * Origin `A` verifies the `chronolog-state-proof/v1` of the burn packet, withdraws `amount` from its per-`(channelId, assetId)` escrow `Vault` into a linear `Bucket`, and deposits it directly into `packet.receiver`'s `Vault`.
  * **No Double-Wrapping:** Sending `A → B → A` always returns the exact native `AssetId` on `A`.

#### 3.4.2 Linear Execution Flow (Asset Kernel Integration)

```mermaid
sequenceDiagram
    participant User as User Vault (Log A)
    participant BridgeA as Bridge Contract & Escrow Vault (Log A)
    participant Relayer as Permissionless Relayer
    participant PeersB as $peers Light Client (Log B)
    participant BridgeB as Bridge Contract & Asset Kernel (Log B)
    participant Recip as Recipient Vault (Log B)

    User->>BridgeA: sendAsset(Bucket(assetX, amt), channelId, destReceiver, timeout)
    Note over BridgeA: Deposit Bucket into EscrowVault[channelId][assetX]<br/>Write chronolog-bridge-packet/v1 into outboxRoot
    Relayer->>PeersB: updatePeerHeader(Log A SettlementStatement + Quorum/STARK Cert)
    Relayer->>BridgeB: recvPacket(packet, chronolog-state-proof/v1 against PeersB header)
    BridgeB->>PeersB: Check header finality >= channel.minFinalityTier & !frozen
    BridgeB->>BridgeB: chronolog:merkle.verify_state_proof(stateRoot, outboxProof)
    Note over BridgeB: Mark receiptsRoot[packetId]<br/>Mint Bucket(wrappedX, amt) via Asset Kernel Cap
    BridgeB->>Recip: Deposit Bucket(wrappedX, amt) (zero unconsumed buckets!)
```

#### 3.4.3 Private Partition ↔ Public Partition Bridging

Because Chronolog enforces strict two-way partition isolation (`privateLog: true` encrypted topics are invisible to blind hosts and never enter `partitionRoots['public']`):
* **Public ↔ Public** bridges prove directly against `header.partitionRoots['public']`.
* **Shared-Group Encrypted ↔ Encrypted** bridges (between two logs sharing an authorized key group) prove against `header.partitionRoots[groupId]` for replicas holding that group key.
* **Private Side-Log / Encrypted Group ↔ Public Mainnet** bridges MUST NEVER leak plaintext private state onto public logs; instead they use **Spec 05 `chronolog-shielded-note/v1` + PQ STARK conservation proofs** (`chronolog:zk`, `chronolog-ledger/nullifier/v1`) proving that an encrypted burn occurred under a committed private `partitionRoot` without revealing amounts or counterparties.

### 3.5 Cross-Log Atomic Escrows, Intent Settlement & Shared-Sequencer Bundles

To support cross-log swaps and DeFi settlement without centralized bridge custodians:

1. **State-Locked Atomic Escrows (Pure PQ, Zero Elliptic Curves):**
   * Maker locks `Bucket(assetA, amtA)` on Log `A` in an escrow keyed by `escrowId = hashDomain('chronolog-ledger/bridge-pkt/v1', encodeCanonicalCbor(['escrow', ...]))` with a declarative **claim predicate**:
     `{ counterpartyLogId, targetPartition, topic, jsonPathOrCasMapKey, expectedValueHash, expiryHeightOnCounterparty }`.
   * Taker (or any solver) fulfills the exact expected output on Log `B` (e.g., deposits `amtB` to Maker's vault and records a canonical fill receipt at `expectedKey` in `B`'s bridge escrow map).
   * Taker presents a `chronolog-state-proof/v1` **inclusion proof** of the fill receipt under `A.$peers[B]` to claim `Bucket(assetA, amtA)` on Log `A`.
   * If unfilled past `expiryHeightOnCounterparty`, Maker submits a `chronolog-state-proof/v1` **non-inclusion proof** at `destHeader.height > expiryHeightOnCounterparty` (where Log `B`'s fill contract refuses late fills with `mesh:packet_expired`) to reclaim `Bucket(assetA, amtA)`.
2. **Intent-Based Instant Solver Settlement:**
   * A user signs a cross-log swap intent escrowing input assets + solver tip on Origin `A`.
   * Competitive solvers monitor `A`, front liquidity immediately on Destination `B` (even before `A`'s `'hub-optimistic'` window closes, pricing the risk themselves), and reclaim Origin escrow in batch using `chronolog-state-proof/v1` inclusion proofs of their `B` fills once finalized.
3. **Shared-Sequencer Atomic Bundles (Co-Sequenced L2s):**
   * Two or more L2 sublogs sharing a single `ConsensusContract` sequencer set can execute synchronous atomic bundles within one batch height `h`.
   * Each log commits the same `atomicBundleRoot` inside its `SettlementStatement.context` (`LedgerSettlementContext.atomicBundleRoot`).
   * An op tagged with `bundleId` executes conditionally on a deterministic bundle-readiness certificate signed by the shared sequencer over both logs' pre-validated dry-run outcomes; if either log rejects its leg, the sequencer MUST omit both legs from `delta` (provable equivocation under `consensus:tsa_equivocation` / `chronolog-ledger/slashing/v1` if only one leg is committed).

### 3.6 Fork Safety Across Bridges

Chronolog's Merkle fork identity ([FORKS.md](file:///home/werg/chronolog/docs/FORKS.md)) provides unconditional cryptographic isolation against fork-based bridge exploits:

```text
originId = hashDomain('chronolog/fork-origin/v1', encodeSignedForkOrigin(origin))
branchId = hashDomain('chronolog/fork/v1', canonicalCbor([parentId, originId]))
```

1. **Parent Vault Immunity:** Suppose Log `P` locks `1,000,000` units of native `AssetX` bridged to Destination `D`. An attacker forks `P` into child `F` (rewriting `$admission`, `$staking`, or `$assets` freely on `F`), mints arbitrary `AssetX` on `F`, and attempts to submit `F`'s `SettlementStatement` to `D.$peers[P]`.
   * **Why it fails:** Every `SettlementStatement` commits `logId`. `F`'s `logId` is `branchId ≠ parentId`. `D.$peers[P]` rejects any statement with `statement.logId !== P` (`mesh:invalid_state_proof`). Conversely, if `F` tries to sign a statement claiming `logId = P`, `F` lacks `P`'s `> 2/3` BFT validator keys (and any validator signing conflicting headers for `P` is slashed on `P`).
2. **Child Replay Immunity:** Because `bridge-packet-v1` commits `source-log-id` and `dest-log-id` into `packetId`, a packet signed/emitted on `P` cannot be replayed onto `F` (nor vice versa) unless `F` explicitly registers a new channel targeting its own `branchId`.
3. **State Projection on Fork:** When a log legitimately forks with `execution: 'project'`, Chronolog preserves `exec-handle` effect coverage for copied topics, preventing already-delivered bridge packets from being re-executed on the child. If a community intentionally migrates a canonical bridge from `P` to `F`, `$gov` on `D` must explicitly execute a timelocked governance migration closing channel `P ↔ D` and opening `F ↔ D` with a deterministic supply cap equal to the reconciled snapshot supply.

---

## 4. L2 Sublogs, Data Availability (`chronolog-da-cert/v1`), Forced Inclusion & Optimistic Dispute Game (`$l2`, `chronolog-l2-anchor/v1`)

Any BFT-finalized Chronolog log (such as Chronolog Mainnet) can act as a settlement and dispute hub for child L2 sublogs via its public **`$l2`** control topic.

### 4.1 L2 Sublog Registration (`$l2` State Schema)

```ts
export interface L2TopicState {
  readonly version: 1
  /** Registered child L2 sublogs keyed by child genesisLogId (64-hex). */
  readonly sublogs: Readonly<Record<string, L2SublogConfig>>
}

export type L2DaMode = 'rollup-inline' | 'validium-committee'

export interface L2SublogConfig {
  readonly l2LogId: string                     // 64-hex child genesisLogId
  readonly genesisRef: string                  // "cas:sha256-<64-hex>" canonical child genesis bytes
  readonly interpreterMode: 'append-only' | 'order-key'
  readonly consensusContract: ConsensusContract // Pinned child L2 ConsensusContract
  readonly sequencerPubKey: string             // ML-DSA-65 pubkey hex (or rotating committee root)
  readonly bondAssetId: string                 // 64-hex AssetId escrowed in $assets
  readonly sequencerBondAmount: string         // U256 decimal; must be >= minSequencerBond
  readonly minChallengerBond: string           // U256 decimal required to open a dispute
  readonly challengeWindowHeights: number      // Δ in parent hub settled heights (e.g., 50,400 ≈ 7 days at 12s; NEVER wall-clock!)
  readonly bisectionTurnTimeoutHeights: number // Chess-clock per turn if bisection fallback is invoked
  readonly stepChunkSize: number               // `every` ops per chronolog-replay-step/v1 leaf (1..4096)
  readonly daMode: L2DaMode
  readonly daCommittee: DaCommitteeConfig | null // Required iff daMode === 'validium-committee'
  readonly maxForcedInclusionDelayHeights: number // Max hub heights a forced op may wait unincluded
  readonly starkVkRef: string | null           // Optional Spec 05 chronolog-stark-vk/v1 for instant 'zk-final' upgrade
  readonly status: 'ACTIVE' | 'ESCAPE_HATCH' | 'FROZEN'
  readonly latestFinalizedAnchorIndex: number  // Starts at 0 (genesis anchor)
  readonly latestPendingAnchorIndex: number
  readonly forcedQueueNextSeq: number          // Next forcedSeq to assign (starts at 1)
  readonly forcedInclusionWatermark: number    // Highest forcedSeq confirmed in latest finalized anchor
  /** `chronolog-cas-map/v1` (kind: 'l2-anchor') keyed by sha256(cbor(['l2-anchor', index])) -> L2AnchorRecord. */
  readonly anchorsRoot: string
  /** `chronolog-cas-map/v1` (kind: 'l2-forced') keyed by sha256(cbor(['l2-forced', forcedSeq])) -> ForcedOpEntry. */
  readonly forcedQueueRoot: string | null
  /** `chronolog-cas-map/v1` (kind: 'l2-dispute') keyed by disputeId -> L2DisputeRecord. */
  readonly disputesRoot: string | null
}
```

### 4.2 Data Availability Layer (`chronolog-da-cert/v1`)

Every `chronolog-l2-anchor/v1` MUST reference a verified `chronolog-da-cert/v1` CAS object proving that the complete input delta (`chronolog-settlement-delta/v1` + signed operation bytes / encrypted envelopes + any newly referenced public CAS blobs) for the anchored transition is available.

#### Canonical CBOR Schema: `chronolog-da-cert/v1`

```cddl
da-cert-v1 = [
  format:       "chronolog-da-cert/v1",
  mode:         0 / 1,                         ; 0 = rollup-inline, 1 = validium-committee
  l2-log-id:    bstr .size 32,
  batch-index:  uint,                          ; Matches anchor-index
  blob-root:    bstr .size 32,                 ; For mode 0: CAS hash of public batch bundle node
                                               ; For mode 1: Merkle root over n erasure-coded shards
  blob-bytes:   uint,                          ; Exact uncompressed canonical byte length (bounded by hub max)
  ; Mode-specific witness:
  inline-ref:   tstr / null,                   ; mode 0: "cas:sha256-<64-hex>" (MUST be linked in hub op CAS closure!)
  committee:    da-committee-cert / null       ; mode 1: erasure coding params + >=2/3 ML-DSA-65 attestations
]

da-committee-cert = [
  epoch:        uint,
  k-data-shards: uint,                         ; Number of systematic data shards (k >= 1)
  n-total-shards: uint,                        ; Total Reed-Solomon shards (n >= 3 * k, over GF(2^16))
  shard-bytes:  uint,                          ; Fixed byte length per shard
  expiry-height: uint,                         ; Hub height through which DA committee guarantees retention (>= finalizesAtHubHeight)
  ; Either raw ML-DSA-65 attestations OR Spec 05 PQ STARK aggregation proof:
  auth-kind:    0 / 1,                         ; 0 = raw ML-DSA-65 signatures, 1 = chronolog-stark-proof/v1 ref
  signatures:   [ * [ member-idx: uint, sig: bstr .size 3309 ] ],
  stark-proof:  tstr / null                    ; "cas:sha256-<64-hex>" when auth-kind == 1
]
```

#### Mode 0: Rollup (`'rollup-inline'`)
* The sequencer publishes the compressed L2 batch blob (`chronolog-history/v4` delta + signed operation bodies, or encrypted envelopes for private L2 partitions) directly into the parent hub's **public CAS** and links `inline-ref` in the anchor submission operation.
* Because the parent hub's consensus and CAS closure sync require full availability of all linked public CAS nodes before folding the anchor op (`MissingDependencyError` suspension if absent), **data availability is unconditionally guaranteed by the parent hub's own BFT consensus**.
* Hub gas (`$fees`) charges per byte of `blob-bytes` (aligned with Spec 02 blob/data pricing).

#### Mode 1: Validium / DA-Committee (`'validium-committee'`)
* Designed for high-throughput L2s that keep raw batch data off the parent hub while preserving strong economic DA guarantees:
  1. **Systematic Reed-Solomon Erasure Coding:** The batch blob is split into `k` data shards and extended to `n >= 3k` total shards over `GF(2^16)`. Every shard `j in [0..n-1]` is hashed `H_j = SHA-256(uint32be(j) || shardBytes)` into a binary Merkle tree with root `blob-root`. Any `k` of `n` shards reconstruct the full batch.
  2. **Quorum Attestation (`chronolog-ledger/da-att/v1`):** Each DA committee member (bonded in `$staking` with stake weight `w_i`) downloads its assigned shards, verifies Merkle openings against `blob-root`, and signs:
     ```text
     daAttDigest = hashDomain(
       'chronolog-ledger/da-att/v1',
       encodeCanonicalCbor([l2LogId, batchIndex, blobRoot, kDataShards, nTotalShards, shardBytes, expiryHeight])
     )
     ```
  3. **On-Hub Verification:** `$l2` verifies `auth-kind == 0` (distinct ascending DA member ML-DSA-65 signatures with `signedStake * 3 > totalDaStake * 2`) OR `auth-kind == 1` (Spec 05 PQ STARK proof aggregating the ≥2/3 ML-DSA-65 DA quorum via `chronolog:zk`). Also requires `expiryHeight >= submittedHubHeight + challengeWindowHeights`.
  4. **Data Availability Sampling (DAS) & Withholding Slashing:**
     * Watchers perform random shard sampling (`s` shards; with `n >= 3k`, `s = 30` random samples detect >1/3 unavailable shards with error `< (2/3)^30 < 5.3e-6`).
     * If any watcher observes unavailable shards before `finalizesAtHubHeight`, it posts a bonded **DA Withholding Challenge** on `$l2` specifying up to `16` challenged shard indices `[j_1, ..., j_m]`.
     * The DA committee (or sequencer) has `daChallengeResponseHeights` parent hub heights to post the raw shard bytes + Merkle inclusion paths to `blob-root` directly into public CAS on the parent hub.
     * If any challenged shard is not revealed in time, the anchor is **REVERTED**, every DA committee member who signed `daAttDigest` is slashed in `$staking` using evidence digest `hashDomain('chronolog-ledger/slashing/v1', encodeCanonicalCbor(['da-withholding', l2LogId, batchIndex, blobRoot, unrevealedIndices]))`, and the challenger receives a slash bounty.

### 4.3 Forced-Inclusion Escape Hatch (Anti-Censorship)

To guarantee that an L2 sequencer can NEVER censor withdrawals or freeze user funds:

1. **Submission (`enqueueForcedOp`):**
   * Any user submits `{ action: 'enqueueForcedOp', l2LogId, signedL2OpBytes }` directly to the parent hub's `$l2` topic, paying parent hub gas (`$fees`) plus an L2 execution fee deposit.
   * `$l2` deterministically validates:
     * `signedL2OpBytes` is a canonical Chronolog v2 operation (`@chronolog/protocol`) with a valid ML-DSA-65 signature (or valid encrypted envelope for private L2 groups).
     * `op.logId === l2LogId` (prevents cross-log op spoofing).
     * Size `<= MAX_FORCED_OP_BYTES` (`65,536` bytes).
   * `$l2` assigns `forcedSeq = sublog.forcedQueueNextSeq++`, computes `opHash`, and inserts `{ forcedSeq, opHash, signedL2OpBytesRef, enqueuedHubHeight: currentHubHeight, submitter }` into `sublog.forcedQueueRoot`.

2. **Mandatory Inclusion in L2 Anchors:**
   * Every `chronolog-l2-anchor/v1` submitted at `currentHubHeight` carries `forcedInclusionWatermark` (non-decreasing `>= prevAnchor.forcedInclusionWatermark`).
   * `$l2` inspects the oldest unincluded forced op `oldestSeq = forcedInclusionWatermark + 1` in `forcedQueueRoot`:
     * If `oldestSeq` exists AND `currentHubHeight - forcedQueue[oldestSeq].enqueuedHubHeight > sublog.maxForcedInclusionDelayHeights`:
       **Deterministically reject the anchor with `consensus:forced_inclusion_missed`!**
   * Furthermore, for every `seq` in `(prevAnchor.forcedInclusionWatermark, anchor.forcedInclusionWatermark]`, the anchor's `chronolog-drv/v2` batch input (`history` / `operations`) MUST include `forcedQueue[seq].opHash` (checked directly by watchers via `chronolog-da-cert/v1`, or by one-step `omitted` proof in `ReplayStepProof`, or inside the Spec 05 STARK circuit!).

3. **Sequencer Slashing & Escape-Hatch Activation (`triggerEscapeHatch`):**
   * If `currentHubHeight - forcedQueue[oldestUnincludedSeq].enqueuedHubHeight > sublog.maxForcedInclusionDelayHeights` and no valid anchor covering `oldestUnincludedSeq` has been accepted:
     * Anyone calls `{ action: 'triggerEscapeHatch', l2LogId, overdueSeq }`.
     * `$l2` verifies `overdueSeq > latestPendingWatermark` and age exceeds `maxForcedInclusionDelayHeights`.
     * `$l2` slashes the sequencer's bond (`chronolog-ledger/slashing/v1`), sets `sublog.status = 'ESCAPE_HATCH'`, and freezes new sequencer anchors.
   * **In `'ESCAPE_HATCH'` mode:**
     * Users can prove their exact L2 asset vault balances at `latestFinalizedAnchor.nextStateRoot` using `chronolog-state-proof/v1` directly against the parent hub's bridge escrow `Vault`s and withdraw 1-to-1 on the hub (anti-replay tracked in an escape-withdrawal `chronolog-cas-map/v1` keyed by `(l2LogId, userPubKey, assetId)`), OR governance/a newly bonded permissionless sequencer can take over and resume L2 settlement by including the entire overdue forced queue.

### 4.4 L2 Anchor Record (`chronolog-l2-anchor/v1`) & Optimistic Dispute Game via `$builders`

#### Canonical CBOR Schema: `chronolog-l2-anchor/v1`

```cddl
l2-anchor-v1 = [
  format:                     "chronolog-l2-anchor/v1",
  l2-log-id:                  bstr .size 32,
  anchor-index:               uint,                  ; Strictly prev + 1 (genesis = 0)
  prev-anchor-hash:           bstr .size 32,         ; CAS hash of anchor-index - 1
  prev-state-root:            bstr .size 32,         ; Must equal prevAnchor.nextStateRoot
  next-state-root:            bstr .size 32,         ; Claimed post-batch chronolog/state/v4 root
  next-partition-roots:       [ + [ tstr, bstr .size 32 ] ], ; Sorted (partition -> chronolog-state/v2 root)
  next-history-digest:        bstr .size 32,         ; Claimed post-batch chronolog/history/v2 digest
  l2-height:                  uint,                  ; Child L2 settled height covered
  l2-through-ms:              uint,                  ; Child L2 inclusive authored time boundary
  da-cert-ref:                tstr,                  ; "cas:sha256-<64-hex>" (chronolog-da-cert/v1)
  forced-inclusion-watermark: uint,                  ; Highest forcedSeq included in this batch
  ; Replay derivation & step commitment (aligns 100% with Chronolog DERIVATIONS.md):
  drv-ref:                    tstr,                  ; "cas:sha256-<64-hex>" (chronolog-drv/v2, profile 'chronolog-replay-v1')
  output-ref:                 tstr,                  ; "cas:sha256-<64-hex>" (chronolog-replay-output/v3)
  steps-ref:                  tstr / null,           ; "cas:sha256-<64-hex>" (chronolog-replay-steps/v1); REQUIRED if stark-proof-ref == null
  proposer-claim:             bstr,                  ; Canonical CBOR chronolog-attestation/v1 (kind: 'checkpoint') signed by sequencer
  ; Optional Spec 05 PQ STARK validity proof for zero-delay 'zk-final' finality:
  stark-proof-ref:            tstr / null            ; "cas:sha256-<64-hex>" (chronolog-stark-proof/v1)
]
```

#### Anchor State Machine

```mermaid
stateDiagram-v2
    [*] --> PENDING_CHALLENGE: submitAnchor (optimistic, valid DA + watermark)
    [*] --> FINALIZED_ZK: submitAnchor (with valid Spec 05 STARK proof)
    PENDING_CHALLENGE --> CHALLENGED: openChallenge (bonded watcher + ReplayStepProof or Bisection)
    PENDING_CHALLENGE --> FINALIZED_ZK: upgradeAnchorWithZkProof (valid Spec 05 STARK proof, Δ = 0)
    PENDING_CHALLENGE --> FINALIZED_OPTIMISTIC: finalizeAnchor (hubHeight >= finalizesAtHubHeight & prev finalized)
    CHALLENGED --> REVERTED: step-invalid / DA withheld / bisection proposer timeout (SLASH sequencer)
    CHALLENGED --> PENDING_CHALLENGE: step-valid / bisection challenger timeout (SLASH challenger)
    CHALLENGED --> FINALIZED_ZK: valid Spec 05 STARK proof submitted (SLASH false challenger)
    REVERTED --> [*]
    FINALIZED_OPTIMISTIC --> FINALIZED_ZK: optional retrospective ZK upgrade
```

#### Non-Interactive One-Step Fraud Proof via Existing `$builders` + `TopicKernel`

Chronolog Ledger reuses Chronolog's built-in `chronolog-drv/v2` (`chronolog-replay-v1`), `chronolog-replay-step/v1`, `chronolog-replay-steps/v1`, and `$builders` verifier binding (`DERIVATIONS.md` §"Step commitments and one-step proofs") directly:

1. **Proposer Commitment:** When submitting an optimistic `chronolog-l2-anchor/v1` (where `stark-proof-ref == null`), the sequencer MUST:
   * Compile the incremental `chronolog-drv/v2` (`profile: 'chronolog-replay-v1'`) from `base = prevAnchor.outputRef` plus the batch `operations` (committed in `da-cert-ref`).
   * Generate `chronolog-replay-steps/v1` via `createReplaySteps({ cas, derivation, every: sublog.stepChunkSize })` (`every <= 4096`), committing `chronolog-replay-step/v1` leaves (Leaf `0` = `prevAnchor`'s `chronolog-replay-state/v2` cut; Leaf `n-1` = `nextStateRoot` & `outputRef`) and binary Merkle root `root`.
   * Sign the `chronolog-attestation/v1` claim (`payload.steps = stepsRef`) and post the anchor to `$l2`.
   * `$l2` sets `submittedHubHeight = currentHubHeight` and `finalizesAtHubHeight = currentHubHeight + sublog.challengeWindowHeights`.

2. **Watcher Independent Replay & First-Divergence Proof:**
   * Any bonded watcher downloads the batch via `da-cert-ref`, independently runs `evaluateDerivation` / `createReplaySteps` locally, and compares leaf roots against `steps.leaves`.
   * If `nextStateRoot` is dishonest—or if the sequencer **omitted** a forced-inclusion op from `(prevWatermark, forcedInclusionWatermark]`—there is guaranteed to exist a first index `i in [1..n-1]` where Leaf `i` does not follow from Leaf `i-1` (or an `omitted` op ID lies in Leaf `i`'s canonical range, or Leaf `0` mismatches `prevAnchor.nextStateRoot`, or Leaf `n-1` mismatches `anchor.nextStateRoot`).
   * The watcher calls `replayStepProof(cas, steps, i)` and submits a single non-interactive challenge op to `$l2` (which coordinates with `$builders` `{ action: 'prove', claim, verify: { kind: 'replay-step', proof, derivation } }`), locking `minChallengerBond`.

3. **In-Kernel Deterministic Verification (`verifyReplayStep`):**
   * Before the reducer runs, the parent hub's kernel verifier binding executes `verifyReplayStep({ cas, derivation, proof })` under `$reducers.verifierFuel` (bounded by `MAX_STEP_OPS * maxFuel`, where `MAX_STEP_OPS = 4096`):
     * Verifies both `prev` (index `i-1`) and `cur` (index `i`) Merkle paths against `steps.root` (`verifyStepsMerklePath`).
     * Verifies boundary consistency (Leaf `0` matches `prevAnchor.nextStateRoot` and `prevAnchor.outputRef`; Leaf `n-1` matches `anchor.nextStateRoot` and total op count).
     * If `proof.omitted` is supplied: verifies that `omitted` is in the derivation's batch history (or forced-inclusion queue `<= forcedInclusionWatermark`), falls strictly between Leaf `i-1`'s `last` order key and Leaf `i`'s `last` order key, and is absent from Leaf `i`'s `chunk` → immediately returns `step-invalid`.
     * Otherwise re-executes the single chunk (`<= every` ops) on `TopicKernel` starting from Leaf `i-1`'s `chronolog-replay-state/v2` cut and compares the resulting `stateRoot` with Leaf `i.stateRoot`.
   * **Ledger L2 Policy-Witness Extension to `verifyReplayStep`:** Upstream `DERIVATIONS.md` notes that bounded step proofs currently require an open admission context without `$admission`/`$reducers` mutations. For ledger L2 sublogs, `chronolog-replay-step/v1` leaves run over L2's `append-only` settlement batches where the explicit `chronolog-replay-state/v2` cut carries the complete pre-state of `$admission`, `$reducers`, `$seals`, and `$assets`; the L2 verifier profile binds the exact `chronolog-da-cert/v1` batch delta as the fixed input cut (no open history-admission ambiguity), making single-step re-execution 100% self-contained even across `$admission` or contract upgrades.

4. **Interactive `O(log N)` Bisection Fallback (Fuel-Bounded Safety Valve):**
   * If a challenged step exceeds the parent hub's single-op `$reducers.verifierFuel` ceiling (`verifier_fuel_exceeded`), OR if an L2 commits a compact `chronolog-replay-steps/v1` Merkle root without publishing all intermediate leaves up front:
     * `$l2` opens an `L2DisputeRecord` in `disputesRoot` spanning `[left = 0, right = n - 1]`, with alternating turn chess clocks (`bisectionTurnTimeoutHeights` parent hub heights per party).
     * Each round bisects `mid = floor((left + right) / 2)`: proposer posts the `chronolog-replay-step/v1` state root at `mid`; challenger chooses `[left, mid]` or `[mid, right]`.
     * In at most `⌈log2(N)⌉` rounds, the dispute narrows to a single `stepChunkSize = 1` op (or a single WASM instruction segment verified via a single-step Spec 05 STARK proof), which is settled deterministically on-hub.
     * Any party whose chess clock expires automatically forfeits the dispute and is slashed.

5. **Verdicts, Cascading Rollback & Sanctions:**
   * **`step-invalid` (Fraud Proven):**
     * Anchor `anchorIndex` AND all descendant pending anchors `> anchorIndex` are atomically marked `REVERTED`.
     * Sequencer's `sequencerBondAmount` is slashed via `$assets`: `50%` paid to the winning challenger, `50%` burned via `$fees`.
     * Sequencer's ML-DSA-65 key is recorded in `$builders.distrusted` (sanctioned across the hub).
     * `sublog.latestPendingAnchorIndex` resets to `anchorIndex - 1`.
   * **`step-valid` (False Challenge):**
     * Challenger's `minChallengerBond` is slashed (`50%` to proposer, `50%` burned via `$fees`); challenger is sanctioned in `$builders.distrusted`.
     * Anchor resumes its `PENDING_CHALLENGE` countdown.
   * **`proof-invalid`:**
     * Op rejected with `proof_invalid` (no bond confiscated; caller pays `$fees` gas).

6. **Finalization (`'hub-optimistic'`):**
   * Once `currentHubHeight >= anchor.finalizesAtHubHeight`, `anchor.status == 'PENDING_CHALLENGE'`, zero open disputes exist on `anchorIndex`, and `anchorIndex - 1` is already finalized:
     * Anyone calls `finalizeAnchor(l2LogId, anchorIndex)`.
     * Anchor transitions to `FINALIZED_OPTIMISTIC` (`FinalityTier = 'hub-optimistic'`).
     * `$l2` atomically updates `sublog.latestFinalizedAnchorIndex = anchorIndex`, `sublog.forcedInclusionWatermark = anchor.forcedInclusionWatermark`, and mirrors the verified header into `$peers[l2LogId]` with `finalityTier: 'hub-optimistic'`, immediately unlocking L2 → Hub bridge withdrawals!

### 4.5 Zero-Delay PQ STARK Finality Upgrade Path (Spec 05 Integration)

Optimistic L2s upgrade seamlessly to ZK-Rollups (or Hybrid Optimistic/ZK Rollups) without migrating state or changing `l2LogId`:

1. Register a pinned `starkVkRef` (`chronolog-stark-vk/v1`) on the L2's `$l2` record (at registration or via `$gov`).
2. Either **inline at anchor submission** (`submitAnchor` with non-null `stark-proof-ref`) OR **at any point during `PENDING_CHALLENGE` / `CHALLENGED`** (`upgradeAnchorWithZkProof(l2LogId, anchorIndex, starkProofRef)`):
   * `$l2` computes the canonical public-input transcript:
     ```text
     pubInputDigest = hashDomain(
       'chronolog-ledger/stark-pub/v1',
       encodeCanonicalCbor([
         'l2-transition',
         l2LogId,
         anchorIndex,
         prevStateRoot,
         nextStateRoot,
         nextHistoryDigest,
         daCertHash,
         forcedInclusionWatermark,
         consensusContractId(sublog.consensusContract)
       ])
     )
     ```
   * Invokes `chronolog:zk.verify_stark(starkVkRef, starkProofRef, pubInputDigest)` (Spec 05).
   * On failure: rejects with `zk:invalid_proof`, `zk:unsupported_vk`, or `zk:public_input_mismatch`.
   * On success (requiring `anchorIndex - 1` to be finalized):
     * Immediately transitions the anchor to **`FINALIZED_ZK`** (`FinalityTier = 'zk-final'`) with **`Δ = 0` challenge delay**!
     * Updates `$peers[l2LogId]` with `finalityTier: 'zk-final'`.
     * Automatically resolves any pending optimistic challenge on `anchorIndex` as false (refunding or slashing according to whether the proof matched the claimed root).

This supports three production L2 profiles on the exact same codebase:
* **Pure Optimistic Rollup:** `starkVkRef = null`, `daMode = 'rollup-inline'`, `Δ = 7 days` (`'hub-optimistic'`).
* **Hybrid On-Demand ZK Rollup:** Normal batches post optimistically (zero proving cost); if challenged, OR if a user/solver pays for instant withdrawal, the prover submits a Spec 05 STARK proof to finalize immediately (`'zk-final'`).
* **Pure PQ ZK-Rollup / Validium:** Every anchor includes `stark-proof-ref` inline for sub-minute `'zk-final'` settlement with zero challenge window.

---

## 5. Threat Model, Formal Verification Obligations & Acceptance Tests

### 5.1 Adversarial Threat Matrix

| Threat / Attack Vector | Protocol Defense | Deterministic Error / Enforcement |
| :--- | :--- | :--- |
| **Forged non-inclusion proof** (prover submits leaf omitting target key by placing it under wrong nibble or lying about subtree `count`) | `VerifyStateProof` re-hashes `position(k)` for *every* key in the terminal leaf and checks `position[0..depth-1]` + strictly ascending order + `claimedCount` + `sum(count) > 32` at every branch. | `mesh:invalid_state_proof` |
| **Fork vault-draining attack** (attacker forks origin log, rewrites state to mint tokens, submits fork headers to destination `$peers`) | Fork lineage changes `logId` (`branchId ≠ parentId`); `SettlementStatement.logId` and `bridge-packet-v1.source-log-id` MUST equal exact registered `peer.logId`. | `mesh:invalid_state_proof` |
| **Double-delivery / replay of bridge packet** (relayer resubmits valid inclusion proof twice, or replays across selective fork) | `channel.receiptsRoot[packetId]` + `chronolog-exec/v4` `exec-handle` effect coverage deduplicate atomically. | `mesh:packet_replayed` |
| **Timeout-refund race** (user claims timeout refund on Origin while relayer delivers packet on Destination) | Origin requires a **non-inclusion proof** on Destination at `destHeader.height > timeoutHeight`; Destination deterministically rejects any `recvPacket` with `height > timeoutHeight`. Mutually exclusive sets. | `mesh:packet_expired` |
| **TSA / soft-sequencer equivocation** (sequencer signs conflicting state roots to double-spend bridge) | Any peer submits conflicting signed statements to `freezeOnEquivocation`; `$peers` permanently freezes peer (`consensus:tsa_equivocation`) and halts inbound bridge mints; channels using `'tsa-soft'` enforce `tsaEpochValueCap`. | `consensus:tsa_equivocation` |
| **Validium DA withholding** (>1/3 DA committee signs `chronolog-ledger/da-att/v1` but refuses to serve shards so watchers cannot check fraud) | Watchers detect via DAS and open bonded DA Withholding Challenge on `$l2`; failure to reveal challenged shards on-hub reverts anchor and slashes signing DA stake in `$staking`. | `chronolog-ledger/slashing/v1` + anchor `REVERTED` |
| **L2 sequencer censorship** (sequencer ignores user's withdrawal or exit operation) | User submits op directly to hub `$l2.enqueueForcedOp`; anchor omitting overdue `forcedSeq` is rejected (`consensus:forced_inclusion_missed`), sequencer is slashed, and `'ESCAPE_HATCH'` allows direct hub vault exit via `chronolog-state-proof/v1`. | `consensus:forced_inclusion_missed` |
| **Fraud-proof fuel exhaustion DoS** (malicious sequencer constructs a 4,096-op step exceeding hub `$reducers.verifierFuel`) | `verifyReplayStep` returns `proof-invalid` / `verifier_fuel_exceeded`, which triggers `$l2` `O(log N)` bisection fallback narrowing to a 1-op step (or Spec 05 STARK proof) without falsely upholding the malicious anchor. | Bisection fallback + sequencer slash |
| **JSON-tree container/primitive confusion** (prover substitutes raw 32-byte string for container hash in `chronolog/topic/v2`) | JSON never encodes CBOR byte strings (`bstr`); `json-tree.ts` uses `bstr(32)` exclusively for child container digests and `tstr` for JSON strings, making the encoding strictly injective. | `mesh:invalid_state_proof` |
| **Long-range stale peer epoch spoofing** (compromised old validators sign a fake header for an ancient epoch) | `$peers` enforces monotonic `epoch` progression via `statement.next`, rejects headers for unbonded/pruned epochs outside `retentionHeights`, and binds `contractId` per epoch. | `mesh:unknown_peer_epoch` |

### 5.2 Formal Verification Obligations

Before Mainnet freeze, the following machine-checked proofs and model-checking artifacts MUST pass in CI:

#### 1. Lean 4 Theorems (Checked by `nanoda-lean4.wasm` & `lake build`)
* **`cas_map_proof_soundness`:** Formalizes `chronolog-cas-map/v1` canonical trees and `VerifyStateProof` Step 6. Proves under an idealized collision-resistant hash oracle `H`:
  * `verifyInclusion root k v proof = true -> lookup (decodeTree root) k = some v`
  * `verifyExclusion root k proof = true -> lookup (decodeTree root) k = none`
* **`bridge_global_conservation`:** Models two logs `A` and `B` with Asset Kernel `Vault`s, `outboxRoot`, `receiptsRoot`, `sendAsset`, `recvPacket`, `burnAndUnlock`, and `timeoutPacket`. Proves the inductive invariant:
  $$\text{escrowVault}_A(c, x) = \text{wrappedSupply}_B(c, x) + \sum_{p \in \text{inFlightSend}(A \to B)} p.\text{amount} + \sum_{q \in \text{inFlightBurn}(B \to A)} q.\text{amount}$$
  holds across every reachable state transition (including interleaved timeouts, out-of-order delivery, and retries).
* **`fork_bridge_isolation`:** Proves that for any valid Chronolog fork lineage with `depth >= 1`, `genesisLogId(child) ≠ genesisLogId(parent)` (under collision-resistant `hashDomain`), and therefore `$peers[parent].updatePeerHeader` rejects all statements authored for `child`.
* **`forced_inclusion_liveness`:** Proves that for any valid `ForcedOpEntry` enqueued at hub height `h0`, by hub height `h0 + maxForcedInclusionDelayHeights + 1` either `forcedInclusionWatermark >= entry.forcedSeq` in an accepted anchor, OR `triggerEscapeHatch` is enabled and transitions `sublog.status` to `'ESCAPE_HATCH'`.

#### 2. TLA+ Safety & Liveness Specifications
* **`MeshBridgeSafety.tla`:** Multi-log state machine with asynchronous adversarial relayers (drop, duplicate, reorder), timeout boundaries, TSA equivocation injection, and forks. Checks invariants `NoDoubleMint`, `NoDoubleRefund`, `ConservationOfValue`, and `ForkIsolation`.
* **`L2OptimisticDispute.tla`:** Models parent hub height progression, anchor pipelining (pending child anchors building on pending parents), challenge window `Δ`, cascading `REVERTED` rollbacks, bisection chess clocks, DA withholding challenges, and Spec 05 ZK instant-finality interrupts. Checks `NoInvalidAnchorFinalized`, `HonestWatcherAlwaysWins`, and `ZkUpgradeMonotonicity`.

### 5.3 Implementation & Acceptance Test Matrix

All tests MUST run deterministically under `pnpm test:fast` (Tier-1 pure JS/WASM, zero host-native code) and pass identical test vectors across Node, browser, and Cloudflare Workers (`workerd`):

| Test Suite | Target Package | Mandatory Acceptance Criteria |
| :--- | :--- | :--- |
| **UP-2 State Proof Unit & Property Tests** | `@chronolog/records` | 1. Generate & verify `chronolog-state-proof/v1` across `stateRoot` → `partitionRoot` → `topicHash` (JSON nested objects/arrays/primitives) AND `executionRoot` (`chronolog-exec/v4` `opsRoot`/`handlesRoot`/`topicHeads`/`authorHeads`/`epochCounts`).<br>2. Property-test `chronolog-cas-map/v1` inclusion & all 3 non-inclusion cases (empty map `null`, missing branch nibble, absent in 1..32-entry leaf) over 10,000 randomized maps.<br>3. Adversarial mutation fuzzing: flip any byte, swap sibling nibbles, forge `count`, misplace a leaf entry's position prefix, substitute `tstr` for `bstr(32)` — 100% MUST fail with `mesh:invalid_state_proof`. |
| **`chronolog:merkle` WASM Conformance** | `@chronolog/materializer` / `chronolog-ledger-vm` | Exact byte-for-byte parity and identical fuel consumption between TypeScript `verifyStateProof` and `chronolog-wasm/v2` `chronolog:merkle.verify_state_proof` across Node, browser, and `workerd`. Exhausting fuel traps cleanly with `ledger:gas_limit_exceeded`. |
| **`$peers` Multi-Class Light Client Tests** | `chronolog-ledger-mesh` | 1. Register & sync `'pos-bft'` peer across 3 epoch transitions (`statement.next`), rejecting `< 2/3` stake and unknown epochs (`mesh:unknown_peer_epoch`).<br>2. Sync `'pos-stark'` peer with Spec 05 PQ STARK quorum proof.<br>3. Sync `'tsa-soft'` peer and verify `freezeOnEquivocation` permanently freezes peer on double-sign (`consensus:tsa_equivocation`).<br>4. Verify `'hub-anchored'` transitive L2 header proof via parent hub's `$l2`. |
| **IBC Asset Bridge & Timeout Tests** | `chronolog-ledger-mesh` | 1. Full 4-step channel handshake (`INIT`→`TRY`→`ACK`→`CONFIRM`).<br>2. Lock native asset on `A` → mint wrapped asset on `B` → burn on `B` → unlock exact native asset on `A`; verify `A.$assets` + `B.$assets` supply conservation.<br>3. Replay same packet → `mesh:packet_replayed`.<br>4. Deliver expired packet → `mesh:packet_expired`; submit **non-inclusion proof** on `A` → full escrow refund.<br>5. Attempt to use non-inclusion proof *before* timeout height → rejected (`mesh:invalid_state_proof`). |
| **Fork Bridge Isolation Tests** | `chronolog-ledger-mesh` | Fork origin log `A` into child `A'`, mint counterfeit assets on `A'`, attempt to submit `A'` headers to `B.$peers[A]` and forge unlock packets to `A` — 100% rejected; zero vault drain. |
| **L2 DA Rollup & Validium Slashing Tests** | `chronolog-ledger-l2` | 1. Rollup mode (`'rollup-inline'`): verify anchor suspends on missing public CAS blob and succeeds once closure is present.<br>2. Validium mode (`'validium-committee'`): encode `(k=8, n=24)` Reed-Solomon shards, verify ≥2/3 ML-DSA-65 `chronolog-ledger/da-att/v1` cert, reconstruct from any 8 shards.<br>3. Simulate DA withholding: watcher challenges shard `j`; timeout reverts anchor and slashes signing DA validators in `$staking`. |
| **Forced Inclusion & Escape Hatch Tests** | `chronolog-ledger-l2` | 1. User enqueues forced op on hub `$l2`; honest sequencer includes it and advances `forcedInclusionWatermark` → accepted.<br>2. Censoring sequencer omits forced op past `maxForcedInclusionDelayHeights` → anchor rejected with `consensus:forced_inclusion_missed`.<br>3. `triggerEscapeHatch` slashes sequencer, activates `'ESCAPE_HATCH'`, and user exits full balance on hub using `chronolog-state-proof/v1` (second exit attempt rejected as replayed). |
| **Optimistic Dispute & ZK Upgrade Tests** | `chronolog-ledger-l2` | 1. Dishonest sequencer posts false `nextStateRoot` with `chronolog-replay-steps/v1`; watcher computes `findFirstDivergence` + `replayStepProof` and challenges via `$builders` → `step-invalid`, anchor + pending descendants `REVERTED`, sequencer slashed + distrusted.<br>2. Sequencer omits a forced op inside a step → `omitted` proof refutes anchor (`step-invalid`).<br>3. False watcher challenge against honest anchor → `step-valid`, challenger slashed.<br>4. Honest unchallenged anchor after `Δ` hub heights → `FINALIZED_OPTIMISTIC` (`'hub-optimistic'`), mirrored to `$peers`.<br>5. Submit Spec 05 `chronolog-stark-proof/v1` inline or mid-challenge → instant `FINALIZED_ZK` (`'zk-final'`, `Δ = 0`). |
| **Multi-Log Mesh Chaos DST** | `chronolog-ledger-verify` | Seeded deterministic simulation running 4 logs (1 Mainnet PoS hub + 2 L2 sublogs + 1 sovereign peer L1) over 2,000 simulated rounds with Byzantine relayers, packet drops, sequencer censorship, 1 dishonest L2 anchor, 1 TSA equivocation, and 1 adversarial fork. Asserts global asset conservation invariant (`I1`), zero invalid anchor finalizations, and 100% escape-hatch liveness on every seed. |
