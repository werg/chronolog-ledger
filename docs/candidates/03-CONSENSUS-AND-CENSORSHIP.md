# 03 — Consensus Spectrum, Proof-of-Stake BFT, Censorship Resistance & PQ Light Clients

**Status:** Draft Specification v0.1 (Implementation-Ready)  
**Repository:** `chronolog-ledger` (downstream of [`chronolog`](file:///home/werg/chronolog/AGENTS.md))  
**Depends On:** [00-ARCHITECTURE.md](00-ARCHITECTURE.md), [`FINALITY_DESIGN.md`](file:///home/werg/chronolog/docs/FINALITY_DESIGN.md), [`CONSENSUS_ENGINES.md`](file:///home/werg/chronolog/docs/CONSENSUS_ENGINES.md), [`PARTITION_CONSENSUS.md`](file:///home/werg/chronolog/docs/PARTITION_CONSENSUS.md), [`settlement.ts`](file:///home/werg/chronolog/packages/authority/src/settlement.ts)  
**Upstream Hooks:** `UP-3` (`@chronolog/authority` + `@chronolog/materializer` + `protocols/src/bft.rs`), `UP-4` (`@chronolog/peer-session`)  
**Frozen Identifiers Owned:**
- CAS Format Tags: `chronolog-tsa-consensus/v1`, `chronolog-pos-consensus/v1`, `chronolog-encrypted-tx/v1`
- Domain Separation Prefixes: `chronolog-ledger/tsa-batch/v1`, `chronolog-ledger/pos-vote/v1`, `chronolog-ledger/slashing/v1`
- Control Topic: `$staking`
- Error Codes: `consensus:tsa_equivocation`, `consensus:slash_evidence_invalid`, `consensus:forced_inclusion_missed`

---

## 1. Architectural Invariants & Boundary with Chronolog

Chronolog strictly separates **input settlement** (deciding which authenticated original operations or opaque encrypted-envelope digests belong to height $h$) from **deterministic application execution** (`TopicKernel` executing the admitted cut). This specification preserves that invariant across the entire consensus spectrum:

1. **One Executor, Pluggable Settlement Providers:** Neither the TSA sequencer, nor `raft-rs`, nor stake-weighted Malachite BFT executes a second copy of application logic or replaces original author signatures. Every provider produces canonical `SettlementStatement` (`chronolog-input-settlement/v1`) and `SettlementDelta` (`chronolog-settlement-delta/v1`) records verified by the partition's pinned `ConsensusContract` (`chronolog-consensus-contract/v1`) inside `SettlementAdmission`.
2. **Partition-Scoped Coexistence:** A single Chronolog log may simultaneously host unsettled eventually consistent topics (`notes`, `chat`) alongside one or more disjoint settled partitions (`'public'`, `'log'`, `{ kind: 'group', group }`, or `{ kind: 'topics', topics }`). Overlapping partitions reject deterministically with `consensus_partition_overlap`, duplicate activations with `consensus_already_active`, and cross-partition writes with `settlement:cross_partition_write`.
3. **100% Pure Post-Quantum Cryptography:** All consensus signatures use **ML-DSA-65** (FIPS 204, 1,952 B pubkey, 3,309 B sig, context `chronolog/ML-DSA-65/v1`) via `verifyMLDSA65Sync`. All encrypted-mempool wrapping uses **ML-KEM-768** (FIPS 203, 1,184 B pubkey, 1,088 B ciphertext) + `hkdf-aes-256-gcm` + SHA-256. Compact quorum-certificate aggregation uses transparent hash-based PQ STARKs (`chronolog-stark-proof/v1`, Spec 05). Zero elliptic curves exist anywhere on the consensus, mempool, or light-client path.
4. **Canonical Safe-Integer Bounds:** Because consensus verifiers run identically across Rust (`protocols/src/bft.rs`), QuickJS-NG, and deterministic WASM (`chronolog-wasm/v2`), all voting powers, heights, epochs, and timestamps are exact unsigned integers bounded by `MAX_SAFE_INTEGER = 9_007_199_254_740_991` ($2^{53} - 1$), with intermediate quorum multiplications performed in exact `u128` / `BigInt` arithmetic and zero floating-point operations.

---

## 2. Sliding Temporal & Consensus Spectrum

### 2.1 Profile Mapping & Unified `FinalityTier` Ladder (`UP-4`)

Every read surface (`session.readView()`, `session.settledReadView()`, reactive `createLiveView` bindings, and cross-log state proofs) exposes an explicit, monotonically ordered `FinalityTier` via Upstream Hook **`UP-4`**.

| Tier | `FinalityTier` | Consensus Profile / Mode | Fault Model | Interpreter Mode(s) | Stability Claim | Reversible? |
| :---: | :--- | :--- | :--- | :--- | :--- | :--- |
| `0` | `'provisional'` | Unreplayed snapshot overlay (`basis.state = 'provisional'`) | None (unverified cache) | Any | None | Yes (invalidated on replay mismatch) |
| `1` | `'local-eventual'` | No `ConsensusContract` (ordinary CRDT log) | Local replay only | `chronological`, `order-key`, `derive` | Local cut only | Yes (late earlier op rewinds suffix) |
| `2` | `'tsa-soft'` | `chronolog-tsa-consensus/v1` (single or $t$-of-$n$ TSA sequencer) | Trusted / bonded sequencer; equivocation-accountable | `append-only` (`settlementOrder`) or `chronological` (`on-log`) | `'prefix'` (under non-equivocating TSA) | Only via provable equivocation (`consensus:tsa_equivocation`) or parent-hub dispute |
| `3` | `'bft-prefix'` | `raft-rs` (org CFT) **or** `chronolog-pos-consensus/v1` (Malachite stake-weighted BFT) | Explicit `faultModel: 'cft'` ($< N/2$ crash) vs `'bft'` ($< 1/3$ Byzantine stake) | `append-only` (`settlementOrder`) or `chronological` (`on-log`) | `'prefix'` (requires complete local inputs + `executionEnvironment: 'on-log'`) | No under fault threshold (BFT equivocation triggers automatic on-log slashing) |
| `4` | `'hub-optimistic'` | L2 `chronolog-l2-anchor/v1` on a `'bft-prefix'` hub, challenge window $\Delta$ elapsed with 0 upheld `$builders` fraud proofs | 1-of-$N$ honest challenger + hub BFT | Hub-anchored L2 deterministic replay | `'prefix'` (cross-log) | No once $\Delta$ closes on a `'bft-prefix'` hub |
| `5` | `'zk-final'` | Valid `chronolog-stark-proof/v1` verified by `chronolog:zk` on a `'bft-prefix'` hub | Hash-based PQ soundness ($\ge 128$-bit) + hub BFT | ZK-proven transition / shielded invariant | `'prefix'` (cryptographic) | No |

> **Important Distinction (`cft` vs `bft` at Tier 3):** Both `raft-rs` and Malachite PoS BFT achieve prefix-stable replicated settlement on a single log, so both map to Tier 3 (`'bft-prefix'` in the frozen 6-level `FinalityTier` enum of `00-ARCHITECTURE.md` §3). However, `UP-4` MUST always surface `faultModel: 'cft' | 'bft'` alongside `finalityTier` so downstream bridges (`$peers` in Spec 04) and constitutional Mainnet policies can require `finalityTier >= 'bft-prefix' && faultModel === 'bft'` and never confuse a crash-fault Raft cluster with a Byzantine-fault-tolerant PoS validator set.

#### Exact `UP-4` TypeScript Interface (`@chronolog/peer-session`)

```ts
export type FinalityTier =
  | 'provisional'
  | 'local-eventual'
  | 'tsa-soft'
  | 'bft-prefix'
  | 'hub-optimistic'
  | 'zk-final'

export const FINALITY_TIER_RANK: Readonly<Record<FinalityTier, 0 | 1 | 2 | 3 | 4 | 5>> = Object.freeze({
  'provisional': 0,
  'local-eventual': 1,
  'tsa-soft': 2,
  'bft-prefix': 3,
  'hub-optimistic': 4,
  'zk-final': 5,
})

export interface FinalityMetadata {
  readonly tier: FinalityTier
  readonly rank: 0 | 1 | 2 | 3 | 4 | 5
  readonly stability: 'none' | 'membership' | 'prefix'
  readonly faultModel: 'none' | 'tsa' | 'cft' | 'bft' | 'optimistic-hub' | 'zk-stark'
  readonly partition: Partition | null
  readonly epoch: number | null
  readonly settledHeight: number | null
  readonly frontierId: string | null
  readonly hubAnchorRef: string | null      // cas:sha256-... of chronolog-l2-anchor/v1 when tier >= 4
  readonly starkProofRef: string | null     // cas:sha256-... of chronolog-stark-proof/v1 when tier === 5
}
```

Computation rule in `session.readView()` / `session.settledReadView({ partition })`:
- If `basis.state === 'provisional'` $\Rightarrow$ `tier = 'provisional'`, `stability = 'none'`.
- Else if partition has no active `ConsensusContract` $\Rightarrow$ `tier = 'local-eventual'`, `stability = 'none'`.
- Else if active contract is present, inputs are complete, `executionEnvironment === 'on-log'`, and interpreter is prefix-stable (`chronological`, `order-key` with `primary: 'authorTimestampMs'`, or `append-only`):
  - If `chronolog-stark-proof/v1` verified on `'bft-prefix'` hub covers `(partitionRoot, settledHeight)` $\Rightarrow$ `'zk-final'`.
  - Else if `chronolog-l2-anchor/v1` challenge window $\Delta$ closed on `'bft-prefix'` hub $\Rightarrow$ `'hub-optimistic'`.
  - Else if active contract profile is `chronolog-pos-consensus/v1` (or standard Malachite BFT quorum) $\Rightarrow$ `'bft-prefix'` (`faultModel: 'bft'`).
  - Else if active contract profile is Raft CFT $\Rightarrow$ `'bft-prefix'` (`faultModel: 'cft'`).
  - Else if active contract profile is `chronolog-tsa-consensus/v1` $\Rightarrow$ `'tsa-soft'` (`faultModel: 'tsa'`).
- If inputs are incomplete or `executionEnvironment !== 'on-log'` or interpreter is `derive`, `stability` degrades to `'membership'` and `tier` caps at `'local-eventual'` for application state claims (while still exposing `frontierId` for membership).

### 2.2 Post-Genesis Monotonic Upgrading

Logs can start lightweight (personal/eventual CRDT or low-latency TSA) and tighten consensus over time without migrating `logId` or rewriting history. Every profile has a monotonic **Consensus Rigor Rank**:

$$\text{rank}(\text{eventual}) = 0 < \text{rank}(\text{tsa}) = 1 < \text{rank}(\text{raft}) = 2 < \text{rank}(\text{pos-bft}) = 3$$

#### Stage A: Eventual ($0$) $\longrightarrow$ Any Initial Consensus Contract ($1, 2, 3$)
1. An authorized administrator (or `$gov` constitutional proposal) executes `$admission.activateConsensus(contract0)` targeting a partition `S` that currently has no active consensus contract.
2. Constraints enforced deterministically by `$admission`:
   - `contract0.format === 'chronolog-consensus-contract/v1'`, `contract0.epoch === 0`.
   - `S` does not overlap any existing active consensus partition (`consensus_partition_overlap`) and is not already active (`consensus_already_active`).
   - If `S` is a `{ kind: 'topics', topics }` partition on a ledger log using `$staking` or `$fees`, `S.topics` MUST include the relevant ledger control topics or rely on the public `$*` partition invariant (recall `$*` ops are automatically included in every partition by `operationInPartition` in `settlement.ts:84-91`).
   - Activation is **irreversible**: `$admission` provides no `deactivateConsensus` command.
3. All operations authored before the activation barrier remain governed by the pre-activation cut; height `1` of `epoch: 0` closes the initial `throughMs` boundary and establishes `predecessor: null`.

#### Stage B: Certified Epoch Handover (TSA $\to$ Raft $\to$ PoS BFT, or PoS BFT $E \to E+1$)
Once epoch `0` is active, **editing `$admission` directly can NEVER swap the active verifier or committee** (`FINALITY_DESIGN.md`). Every consensus upgrade executes exclusively through Chronolog's dual-proof epoch transition in `SettlementStatement.next`:

```
Epoch E (old contract C_E)                    Epoch E+1 (new contract C_{E+1})
┌─────────────────────────────┐               ┌──────────────────────────────┐
│ SettlementStatement(h_end): │               │                              │
│   epoch: E                  │               │  next = C_{E+1}              │
│   contract: id(C_E)         │               │    epoch: E + 1              │
│   next: C_{E+1}             │               │    partition: C_E.partition  │
│                             │               │    verifier: new CAS module  │
│ proof.commit ───────────────┼── verified ──▶│    config: new profile/set   │
│   (signed by C_E authority) │   by C_E      │                              │
│                             │               │                              │
│ proof.readiness ────────────┼───────────────┼── verified by C_{E+1} ──────▶│
│   (signed by C_{E+1} set)   │               │   (proves new engine/keys    │
└─────────────────────────────┘               │    are live & ready)         │
                                              └──────────────────────────────┘
```

**Monotonicity Enforcement:**
- Both `chronolog-tsa-consensus/v1` and `chronolog-pos-consensus/v1` verifiers inspect `statement.next` whenever `statement.next !== null`:
  1. `statement.next.epoch === contract.epoch + 1` and `partitionsEqual(statement.next.partition, contract.partition)` (also checked by `SettlementAdmission`).
  2. `profileRank(statement.next) >= profileRank(contract)`:
     - A `chronolog-tsa-consensus/v1` contract may hand over to another TSA contract (key rotation), a Raft contract, or a `chronolog-pos-consensus/v1` contract.
     - A `chronolog-pos-consensus/v1` contract may ONLY hand over to another `chronolog-pos-consensus/v1` contract whose `verifier.module` is either identical or explicitly authorized by a sealed `$gov` upgrade (Spec 06), and whose validator set matches `$staking.epochSnapshots[E+1]` (`UP-3`). Downgrading PoS BFT back to TSA or Raft is strictly rejected by the verifier.
  3. On transitioning to `mode: 'append-only'` (`settlementOrder`) with `executionEnvironment: 'on-log'`, the genesis (or sealed reducer upgrade before activation) MUST already lock `executionEnvironment: 'on-log'` for `'prefix'` stability to hold.

---

## 3. Trusted Time Authority (TSA) / Soft-Sequencer Verifier (`chronolog-tsa-consensus/v1`)

The TSA profile enables sub-second soft confirmations for application logs and L2 rollups with minimal operational complexity (1 sequencer or a small $t$-of-$n$ multisig sequencer committee), while providing cryptographic equivocation accountability and optional parent-hub forced-inclusion enforcement.

### 3.1 `ConsensusContract` Configuration Schema

Stored in `ConsensusContract.config` (normalized via canonical JSON/CBOR with `SETTLEMENT_CANONICAL_LIMITS`):

```ts
export interface TsaConsensusConfig {
  readonly format: 'chronolog-tsa-consensus/v1'
  readonly kind: 'config'
  readonly mode: 'single' | 'threshold'
  /** Sorted ascending by `id`. Length 1 for 'single'; 1..64 for 'threshold'. */
  readonly sequencers: readonly {
    readonly id: string               // lowercase hex, 64 chars (SHA-256 of mlDsa65PubKey)
    readonly mlDsa65PubKey: string    // lowercase hex, 3,904 chars (1,952 B FIPS 204 pubkey)
  }[]
  /** Required distinct sequencer signatures. Must be 1 for 'single'; 1 <= t <= n for 'threshold'.
   *  For provable signer overlap on equivocation, threshold mode MUST set 2 * threshold > sequencers.length. */
  readonly threshold: number
  readonly interpretationMode: 'append-only' | 'chronological'
  /** Maximum allowed gap between consecutive throughMs timestamps (ms); 0 disables bound. */
  readonly maxBatchIntervalMs: number
  /** Maximum allowed inputs per SettlementDelta (must be <= 65_536). */
  readonly maxInputsPerBatch: number
  /** Optional parent-hub anchoring for L2 forced-inclusion enforcement (Spec 04). */
  readonly parentHubAnchor: {
    readonly hubLogId: string                 // 64-hex parent hub logId
    readonly l2Id: string                     // 64-hex child L2 identifier in hub's $l2
    readonly forcedInclusionWindowBlocks: number // > 0 hub heights before omission is slashable
    readonly bondEscrowTopic: '$l2' | '$staking'
  } | null
  /** Allowed successor verifier CAS hashes for monotonic epoch upgrades (empty = self-only + registered PoS/Raft). */
  readonly allowedUpgradeVerifiers: readonly string[]
}
```

### 3.2 Batch Commitment, Ordering & Signing Rules (`chronolog-ledger/tsa-batch/v1`)

#### Resolving Intra-Batch Ordering Against `normalizeSettlementDelta`
In upstream Chronolog ([`settlement.ts`](file:///home/werg/chronolog/packages/authority/src/settlement.ts#L127-L140)), `normalizeSettlementDelta` requires `delta.inputs` to be **strictly sorted ascending by `kind + ':' + id`** (deduplicated set commitment). Therefore, `SettlementDelta` commits *membership* for height $h$, while execution ordering under `mode: 'append-only'` uses either:
1. Built-in `settlementOrder` (canonical sort order within height $h$), OR
2. Sequencer-specified intra-batch order via `TsaBatchContext.batchOrder`: an exact permutation of indices `[0 .. delta.inputs.length - 1]` (or omitted when `settlementOrder` canonical order is used), committed by `txOrderCommitment = SHA-256(canonicalCbor(orderedInputKeys))`. The partition's `orderBatch(facts, ctx)` interpreter reads `batchOrder` deterministically from the settled batch metadata.

#### `SettlementStatement.context` Schema for TSA Batches

```ts
export interface TsaBatchContext {
  readonly format: 'chronolog-tsa-consensus/v1'
  readonly kind: 'batch-context'
  /** Optional permutation over delta.inputs[0..k-1]; null means canonical settlementOrder. */
  readonly batchOrder: readonly number[] | null
  /** SHA-256 hex digest of canonical ordered input keys for height h. */
  readonly txOrderCommitment: string
  /** Optional parent-hub forced-inclusion watermark (required when parentHubAnchor !== null). */
  readonly forcedInclusionWatermark: {
    readonly hubHeight: number
    readonly hubStateRoot: string             // 64-hex hub stateRoot at hubHeight
    readonly lastIncludedInboxSeq: number     // monotonically non-decreasing uint53
    readonly hubStateProofRef: string         // cas:sha256-... of chronolog-state-proof/v1 (Spec 04)
  } | null
  /** Optional verifier-checked read-barrier challenge nonce. */
  readonly readChallenge: string | null
}
```

#### `SettlementProof.commit` & `SettlementProof.readiness` Schema

```ts
export interface TsaSignatureProof {
  readonly format: 'chronolog-tsa-consensus/v1'
  readonly kind: 'signature-proof'
  /** Sorted strictly ascending by `signer` (sequencer id). */
  readonly signatures: readonly {
    readonly signer: string                   // 64-hex sequencer id
    readonly signature: string                // lowercase hex, 6,618 chars (3,309 B ML-DSA-65 sig)
  }[]
}
```

**Canonical Signing Digest (`chronolog-ledger/tsa-batch/v1`):**
Every TSA signature signs the exact domain-separated digest:
```text
tsaSigningBytes(phase, statement) =
  hashDomain("chronolog-ledger/tsa-batch/v1", canonicalCbor([
    phase,                                    // "commit" | "readiness"
    normalizeSettlementStatement(statement)
  ]))
```
Verification uses `verifyMLDSA65Sync(pubkey, tsaSigningBytes(phase, statement), sig)` with FIPS 204 context `chronolog/ML-DSA-65/v1`.

#### Deterministic Verifier Rules (`TsaVerifier.query`)
Given `(config, { statement, proof, phase, previous, delta })`:
1. Validate `config` well-formedness: `format === 'chronolog-tsa-consensus/v1'`, `kind === 'config'`, sorted unique `sequencers`, `1 <= threshold <= sequencers.length <= 64`, `mode === 'single' => sequencers.length === 1 && threshold === 1`, `maxInputsPerBatch <= 65_536`.
2. Validate `statement.context` matches `TsaBatchContext`:
   - `delta.length <= config.maxInputsPerBatch`.
   - If `batchOrder !== null`: verify `batchOrder.length === delta.length` and `batchOrder` is a bijection on `0 .. delta.length - 1`.
   - Recompute `txOrderCommitment` over `delta` (permuted by `batchOrder` if non-null) and require exact equality.
   - If `previous !== null && config.maxBatchIntervalMs > 0`: require `statement.throughMs - previous.statement.throughMs <= config.maxBatchIntervalMs`.
3. Validate `proof` matches `TsaSignatureProof`:
   - `signatures.length >= config.threshold` and `signatures.length <= config.sequencers.length`.
   - Strictly ascending unique `signer` IDs; every `signer` MUST exist in `config.sequencers`.
   - Every ML-DSA-65 signature verifies over `tsaSigningBytes(phase, statement)`.
4. If `config.parentHubAnchor !== null`, validate forced-inclusion watermark monotonicity (§3.4).
5. If `statement.next !== null`: validate `profileRank(statement.next) >= 1` and `statement.next.verifier.module` is allowed by `config.allowedUpgradeVerifiers` (or matches `contract.verifier.module`).

### 3.3 Equivocation Detection & Accountability (`consensus:tsa_equivocation`)

Because a single TSA (or colluding threshold TSA) can attempt to show disconnected clients two divergent histories, Chronolog's `SettlementAdmission` (`settlement-admission.ts:169-205`) detects conflicting verified statements and **halts advancement without rewinding a durably pinned frontier**.

#### Compact `TsaEquivocationProof` CAS Record

```ts
export interface TsaEquivocationProof {
  readonly format: 'chronolog-tsa-consensus/v1'
  readonly kind: 'equivocation-proof'
  readonly logId: string
  readonly contractId: string
  readonly epoch: number
  readonly height: number
  readonly statementA: SettlementStatement
  readonly proofA: TsaSignatureProof
  readonly statementB: SettlementStatement
  readonly proofB: TsaSignatureProof
}
```

**Deterministic Verification Predicate `verifyTsaEquivocation(config, contractId, ev)`:**
Returns `{ valid: true, offendingSigners }` iff ALL hold:
1. `ev.statementA.logId === ev.statementB.logId === ev.logId`.
2. `ev.statementA.contract === ev.statementB.contract === contractId`.
3. `ev.statementA.epoch === ev.statementB.epoch === ev.epoch`.
4. `ev.statementA.height === ev.statementB.height === ev.height` **OR** (`ev.statementA.predecessor === ev.statementB.predecessor` and `ev.statementA.epoch === ev.statementB.epoch`).
5. Canonical ordering tie-breaker: `settlementStatementId(ev.statementA) < settlementStatementId(ev.statementB)` (ensures unique canonical proof digest).
6. Both `ev.proofA` and `ev.proofB` pass `TsaVerifier` signature verification for `phase: 'commit'` against `config`.
7. `offendingSigners = signers(proofA) ∩ signers(proofB)` is **non-empty** (guaranteed whenever $2 \cdot \text{threshold} > n$, including single-sequencer $t = n = 1$).

**Size & Impact:**
- For single TSA ($t=1$), `TsaEquivocationProof` is ~8–10 KB (two statements + two 3,309 B ML-DSA-65 signatures).
- **Local Client Action:** `SettlementAdmission` records `consensus:tsa_equivocation`, freezes the local settled frontier at `height - 1`, switches reactive UI views to an explicit equivocation-halted warning state, and gossips the `TsaEquivocationProof` CAS node to all connected peers.
- **Parent-Hub Slashing & Escape Hatch:** Any client or watchtower submits `TsaEquivocationProof` to the parent hub's `$l2` (Spec 04) or `$staking` slashing endpoint. Upon verification:
  1. The parent hub slashes 100% of the offending sequencer(s)' posted bond (awarding a configurable whistleblower bounty to the submitter and burning the remainder).
  2. The hub immediately marks the child L2's sequencer frozen and unlocks the **L2 forced-inclusion / permissionless escape hatch** (Spec 04) so users can withdraw assets directly against the last finalized hub anchor without sequencer cooperation.

### 3.4 Optional Parent-Hub Forced-Inclusion Enforcement

When `config.parentHubAnchor !== null`, the TSA sequencer is cryptographically bound to include user operations deposited into the parent hub's `$l2` forced-inclusion inbox (Spec 04):

1. Every TSA batch statement's `context.forcedInclusionWatermark` MUST advance `hubHeight` and `lastIncludedInboxSeq` monotonically:
   - `curr.hubHeight >= prev.hubHeight`
   - `curr.lastIncludedInboxSeq >= prev.lastIncludedInboxSeq`
2. Every forced-inclusion operation `op_seq` with `prev.lastIncludedInboxSeq < seq <= curr.lastIncludedInboxSeq` MUST appear in `delta.inputs` (as `kind: 'operation'` or `kind: 'envelope'`) and MUST be deterministically executed by the child log's `TopicKernel`.
3. **Omission Fault (`consensus:forced_inclusion_missed`):**
   - When the sequencer posts a `chronolog-l2-anchor/v1` (Spec 04) to the parent hub referencing child height $h$, the hub's `$l2` reducer checks `inbox.oldestPendingSeq`:
     - If `currentHubHeight - inbox[oldestPendingSeq].enqueuedAtHubHeight > config.parentHubAnchor.forcedInclusionWindowBlocks` AND `anchor.forcedInclusionWatermark.lastIncludedInboxSeq < oldestPendingSeq`, the anchor is rejected with `consensus:forced_inclusion_missed`.
   - Furthermore, local child replicas tracking the parent hub's `$peers` light client (`hubStateRoot` + `chronolog-state-proof/v1`) detect the missed deadline locally, reject non-compliant TSA batches with `consensus:forced_inclusion_missed`, and alert users to trigger hub-side forced settlement / exit.

---

## 4. Economic Proof-of-Stake BFT (`$staking`, `chronolog-pos-consensus/v1`)

For zero-trust Mainnet and sovereign PoS hubs, Chronolog's pinned Malachite BFT WASI reactor (`@chronolog/consensus-engines`) is upgraded from equal-weight committees to **stake-weighted Proof-of-Stake BFT** governed by the `$staking` public control topic.

### 4.1 Stake-Weighted Malachite Core Extension (`UP-3`)

In upstream Chronolog ([`protocols/src/bft.rs`](file:///home/werg/chronolog/protocols/src/bft.rs#L19-L21), [`bft.rs#L162`](file:///home/werg/chronolog/protocols/src/bft.rs#L162-L166), [`bft.rs#L255`](file:///home/werg/chronolog/protocols/src/bft.rs#L255-L259)), `BftHost` currently enforces unit voting power (`validator.voting_power() != 1`) and counts signatures via `decision_quorum(members.count())`. Upstream Hook **`UP-3`** extends `protocols/src/bft.rs`, `protocols/src/bft_wire.rs`, and `protocols/src/step/bft.rs` cleanly without altering Malachite's upstream Tendermint safety machine (`malachite-driver 0.5.0`, which natively supports arbitrary `u64` `VotingPower`!):

#### Exact Integer Quorum Arithmetic (Zero Floats, Overflow-Free)

Let the active epoch validator set be $V_E = \{(a_1, w_1), \dots, (a_n, w_n)\}$ where:
- $1 \le n \le 256$ (`MAX_MEMBERS = 256`, matching `bft_wire.rs:22` and `settlement-program.ts:8`).
- Each active validator has integer voting power $w_i \in [1, \text{MAX\_SAFE\_INTEGER}]$.
- Total voting power $W = \sum_{i=1}^{n} w_i \le \text{MAX\_SAFE\_INTEGER} = 2^{53} - 1$.

For any subset of distinct valid voters $S \subseteq V_E$ with summed voting power $P(S) = \sum_{v \in S} w_v$:
- **Quorum / Supermajority ($> 2/3$, `2f+1` equivalent):**
  $$P(S) \cdot 3 > W \cdot 2 \quad \Longleftrightarrow \quad P(S) \ge \left\lfloor \frac{2W}{3} \right\rfloor + 1$$
- **Polka / Skip-Round / Fault Threshold ($> 1/3$, `f+1` equivalent):**
  $$P(S) \cdot 3 > W \quad \Longleftrightarrow \quad P(S) \ge \left\lfloor \frac{W}{3} \right\rfloor + 1$$

All multiplications use `u128` in Rust and `BigInt` in TypeScript/QuickJS so `W * 3` never overflows.

#### Exact Upstream Code Deltas in `protocols/src/`
1. **`bft_wire.rs`:** Extend `Recover.members` to accept weighted entries:
   ```rust
   pub struct WeightedPeer {
       pub address: Peer,         // 1..MAX_SAFE_INTEGER or canonical validator index
       pub voting_power: u64,     // >= 1, sum <= MAX_SAFE_INTEGER
   }
   ```
   Backward compatibility: if an equal-weight `ConsensusContract` supplies plain `Peer` entries, `voting_power` defaults to `1`.
2. **`bft.rs` (`BftHost::recover`):** Replace the unit-power check at line 162 with:
   - Require `validator.voting_power() >= 1`, unique addresses, and checked sum `total_voting_power <= MAX_SAFE_INTEGER`.
3. **`bft.rs` (`verify_anchor`):** Replace `anchor.precommits.len() != decision_quorum(members.count())` at line 255 with:
   - Accumulate `signed_power: u128` across strictly ascending unique precommit signers and require `signed_power * 3 > (total_power as u128) * 2`.
4. **Stateless Deterministic Stake-Weighted Proposer Selection (`Context::select_proposer`):**
   - Rather than maintaining mutable CometBFT priority accumulators across heights (which complicates light-client verification and recovery), proposer selection for `(epoch, height, round)` is a pure, stateless weighted draw seeded by the immutable `epochSeed` committed in `EpochValidatorSnapshot`:
     ```text
     seed_bytes = hashDomain("chronolog-ledger/pos-vote/v1", canonicalCbor([
       "proposer", logId, epoch, epochSeed, height, round
     ]))
     // Unbiased reduction: interpret first 16 bytes as big-endian u128, mod totalVotingPower
     // (Bias <= 2^53 / 2^128 < 2^-75, cryptographically negligible)
     slot = u128_be(seed_bytes[0..16]) % (totalVotingPower as u128)
     proposer = first validator i (in canonical sorted order) with cumulativePower[i] > slot
     ```
   - Properties: O($\log n$) binary search, identical across Rust/WASM/QuickJS, zero mutable state in `BftHost` or light clients, and probability of selection is exact $w_i / W$.
5. **Fast Pre-Execution Mempool Gate (`UP-3` `precheckOp`):**
   - Added to `@chronolog/materializer` / `session.admission` and invoked by the `validate` effect before gossiping, building Inclusion Lists, or proposing a `SettlementDelta`:
     ```ts
     export interface PrecheckResult {
       readonly ok: boolean
       readonly errorCode?:
         | 'ledger:insufficient_fee'
         | 'ledger:invalid_nonce'
         | 'ledger:gas_limit_exceeded'
         | 'ledger:capability_denied'
         | 'settlement:cross_partition_write'
       readonly estimatedGas?: number
       readonly maxFeeAmount?: bigint
     }
     export type PrecheckOpFn = (input: {
       readonly op: SettlementOperation | EncryptedMempoolEnvelope
       readonly settledStateView: ReadOnlyStateView   // $fees, $assets, $admission, account nonces
       readonly partition: Partition
     }) => PrecheckResult
     ```
   - Pure read-only check: verifies ML-DSA-65 outer signature, partition membership, sender `nonce === expectedNonce` (or next sequential mempool nonce), `maxFeePerGas >= $fees.currentBaseFee`, `gasLimit <= $fees.maxBlockGas`, sender liquid balance $\ge \text{gasLimit} \times \text{maxFeePerGas}$, and declared access-list syntax. Mutates zero state.

### 4.2 `chronolog-pos-consensus/v1` Contract Config & Proof Schemas

#### `ConsensusContract.config` (`EpochValidatorSnapshot`)

```ts
export interface ActiveValidatorEntry {
  readonly validatorId: string          // 64-hex canonical validator identifier
  readonly peerId: number               // unique positive uint53 for Malachite Wire Peer
  readonly mlDsa65PubKey: string        // 3,904-hex (1,952 B FIPS 204 consensus signing key)
  readonly mlKem768PubKey: string       // 2,368-hex (1,184 B FIPS 203 mempool wrap key)
  readonly votingPower: number          // integer >= 1
}

export interface PosConsensusConfig {
  readonly format: 'chronolog-pos-consensus/v1'
  readonly kind: 'epoch-config'
  readonly epoch: number
  readonly startHeight: number          // first settled height of this epoch
  readonly endHeight: number            // planned handover height (inclusive); 0 = emergency-only
  readonly epochSeed: string            // 64-hex SHA-256 derived at snapshotHeight
  readonly totalVotingPower: number     // exact sum of validators[*].votingPower <= 2^53 - 1
  /** Sorted strictly ascending by validatorId. 1..256 entries. */
  readonly validators: readonly ActiveValidatorEntry[]
  readonly engineManifestHash: string   // pinned Malachite WASI reactor manifest SHA-256
  readonly focil: {
    readonly enabled: boolean
    readonly committeeSizeK: number     // default 16 (clamped to validators.length)
    readonly maxIlBytes: number         // default 65_536
    readonly maxIlItems: number         // default 128
  }
  readonly encryptedMempool: {
    readonly enabled: boolean
    readonly committeeSizeM: number     // default 10 (clamped to validators.length)
    readonly thresholdT: number         // must satisfy floor(2*M/3)+1 <= T <= M (or > M/2)
  }
  /** Optional Spec 05 PQ STARK verifying key CAS ref for aggregated quorum certs. */
  readonly starkQuorumVkRef: string | null
  /** Expected CAS hash of next epoch's verifier module (self unless $gov upgrade active). */
  readonly allowedVerifierModules: readonly string[]
}
```

#### `SettlementStatement.context` (`PosBlockContext`)

```ts
export interface PosBlockContext {
  readonly format: 'chronolog-pos-consensus/v1'
  readonly kind: 'block-context'
  readonly round: number                // Malachite decided round (0..1_000_000)
  readonly proposerId: string           // must equal selectProposer(config, height, round)
  /** AppHash commitment: partition stateRoot after deterministically executing height - 1.
   *  Null at height 1. Enables light-client state proofs (Spec 04) without changing SettlementStatement. */
  readonly prevStateRoot: string | null
  readonly prevPartitionRoot: string | null
  /** Deterministic SHA-256 root of ordered delta execution order (same rule as TSA). */
  readonly batchOrder: readonly number[] | null
  readonly txOrderCommitment: string
  /** FOCIL inclusion-list summary for height h (§5.1). */
  readonly focilRoot: string | null
  readonly focilCommitteeBitset: string | null  // hex bitset of IL committee members whose ILs were satisfied
  /** Decryption share bundles for encrypted envelopes settled at height h - 1 (§5.2). */
  readonly prevHeightDecryptRef: string | null  // cas:sha256-... of DecryptionShareBatch
  /** Optional read-barrier challenge nonce. */
  readonly readChallenge: string | null
  /** Optional emergency handover trigger digest (e.g., >10% stake tombstoned mid-epoch). */
  readonly emergencyHandoverDigest: string | null
}
```

#### `SettlementProof` (`PosQuorumCert` — Raw ML-DSA-65 or PQ STARK Aggregated)

```ts
export type PosQuorumCert =
  | {
      readonly format: 'chronolog-pos-consensus/v1'
      readonly kind: 'quorum-cert-raw'
      readonly round: number
      /** Sorted strictly ascending by signer (validatorId). */
      readonly signatures: readonly {
        readonly signer: string
        readonly signature: string      // 3,309 B ML-DSA-65 sig
      }[]
    }
  | {
      readonly format: 'chronolog-pos-consensus/v1'
      readonly kind: 'quorum-cert-stark'
      readonly round: number
      readonly signerBitset: string     // hex bitset over config.validators
      readonly signedVotingPower: number
      readonly starkVkRef: string       // must equal config.starkQuorumVkRef
      readonly starkProofRef: string    // cas:sha256-... of chronolog-stark-proof/v1 (Spec 05)
    }
```

**Canonical PoS Vote Signing Digest (`chronolog-ledger/pos-vote/v1`):**
```text
posVoteSigningBytes(phase, round, statement) =
  hashDomain("chronolog-ledger/pos-vote/v1", canonicalCbor([
    "settlement-vote",
    phase,                              // "commit" | "readiness"
    round,                              // uint32 decided round
    normalizeSettlementStatement(statement)
  ]))
```
For intermediate Malachite prevotes/precommits (prior to assembling the settlement certificate) and proposals:
```text
malachiteWireSigningBytes(voteKind, logId, contractId, epoch, height, round, valueId) =
  hashDomain("chronolog-ledger/pos-vote/v1", canonicalCbor([
    voteKind,                           // "proposal" | "prevote" | "precommit"
    logId, contractId, epoch, height, round, valueId // valueId is null for Nil vote
  ]))
```

### 4.3 `$staking` Control Topic Schema & State Machine

`$staking` resides in the public `$*` control plane and is mutated exclusively by public operations admitted into the consensus partition. All bonded funds are held inside `$staking`-owned linear `Vault` handles in `$assets` (Spec 02) so stake conservation is mechanically guaranteed by the Chronolog Asset Kernel.

#### Persistent State Layout (Backed by `chronolog-cas-map/v1`)

```ts
export interface StakingParams {
  readonly stakingAssetId: string             // 64-hex AssetId from $assets
  readonly stakeUnit: string                  // U256 decimal string: 1 votingPower = stakeUnit base atoms
  readonly minSelfBond: string                // U256 decimal string
  readonly maxActiveValidators: number        // 1..256 (default 128)
  readonly epochLengthBlocks: number          // e.g. 7_200 blocks
  readonly epochLookahead: number             // >= 1 (default 1 full epoch; snapshot frozen at end of E-1 for E+1)
  readonly unbondingEpochs: number            // >= 3 (e.g. 21 epochs; defines weak subjectivity bound)
  readonly slashBpsEquivocation: number       // base single-node slash in bps (e.g. 500 = 5%)
  readonly slashBpsDowntime: number           // downtime slash in bps (e.g. 100 = 1%)
  readonly slashWhistleblowerBps: number      // fraction of slashed amount awarded to reporter (e.g. 500 = 5%)
  readonly downtimeWindowBlocks: number       // e.g. 10_000 blocks
  readonly minSignedPerWindowBps: number      // e.g. 5000 = 50% required signed blocks in window
  readonly jailDurationEpochs: number         // minimum epochs before unjail() allowed
  readonly emergencyHandoverTombstoneBps: number // e.g. 1000 = 10% tombstoned stake triggers early epoch end
  readonly commissionMaxBps: number           // e.g. 5000 = 50%
  readonly commissionMaxChangePerEpochBps: number // e.g. 100 = 1%
  readonly epochEmissionAtoms: string         // U256 fixed/scheduled per-epoch reward emission
}

export interface ValidatorRecord {
  readonly validatorId: string                // 64-hex SHA-256(operatorAddress || creationOpId)
  readonly operatorAddress: string            // 64-hex ML-DSA-65 pubkey hash of operator
  readonly consensusPubKey: string            // 3,904-hex ML-DSA-65 pubkey (unique across all validators)
  readonly mempoolPubKey: string              // 2,368-hex ML-KEM-768 pubkey
  readonly status: 'active' | 'inactive' | 'jailed' | 'tombstoned'
  readonly selfBond: string                   // U256
  readonly totalBonded: string                // U256 (selfBond + delegated)
  readonly totalShares: string                // U256 (1e18 fixed-point share pool)
  readonly commissionBps: number              // 0..commissionMaxBps
  readonly commissionLastUpdatedEpoch: number
  readonly jailedUntilEpoch: number | null
  readonly tombstonedAtEpoch: number | null
  readonly rewardPerShareAccum: string        // U256 scaled by 10^18
  readonly operatorCommissionPending: string  // U256
  readonly signingWindowBitset: string        // hex ring-buffer of length downtimeWindowBlocks
  readonly signingWindowMissed: number
  readonly missedRevealCount: number          // encrypted-mempool share withholdings in current epoch
}

export interface DelegationRecord {
  readonly delegator: string
  readonly validatorId: string
  readonly shares: string                     // U256
  readonly rewardDebt: string                 // U256
}

export interface UnbondingEntry {
  readonly entryId: string                    // deterministic SHA-256(opId || index)
  readonly delegator: string
  readonly validatorId: string
  readonly initialAmount: string              // U256
  readonly remainingAmount: string            // U256 (reducible by slashing until completionEpoch!)
  readonly creationEpoch: number
  readonly completionEpoch: number            // creationEpoch + unbondingEpochs
}

export interface StakingState {
  readonly params: StakingParams
  readonly currentEpoch: number
  readonly currentHeight: number
  readonly bondedVaultId: string              // $assets Vault holding all active + unbonding stake
  readonly rewardVaultId: string              // $assets Vault holding undistributed rewards
  readonly validators: CasMapRoot<string, ValidatorRecord>
  readonly consensusKeyIndex: CasMapRoot<string, string> // pubkeyHash -> validatorId (enforces uniqueness)
  readonly delegations: CasMapRoot<string, DelegationRecord>
  readonly unbondingQueue: CasMapRoot<string, UnbondingEntry> // key: `${padEpoch(completionEpoch)}:${entryId}`
  readonly epochSnapshots: CasMapRoot<number, PosConsensusConfig>
  readonly slashingLedger: CasMapRoot<string, SlashingRecord> // keyed by evidenceDigest
  readonly correlatedFaultWindow: CasMapRoot<number, readonly { validatorId: string; votingPower: number }[]>
}
```

#### `$staking` State Transitions

| Command | Authorization | Exact Deterministic Behavior |
| :--- | :--- | :--- |
| `registerValidator(consensusPubKey, mempoolPubKey, commissionBps, selfBondBucket)` | Any signed account | Checks `consensusPubKey` unused, valid 1,952 B ML-DSA-65 and 1,184 B ML-KEM-768 lengths, `commissionBps <= commissionMaxBps`, `selfBondBucket.amount >= minSelfBond` (`ledger:insufficient_balance`). Deposits bucket into `bondedVaultId`, mints initial shares `1:1`, inserts `'inactive'` validator (eligible at next snapshot boundary). |
| `updateValidatorKeys(validatorId, newConsensusPubKey, newMempoolPubKey, proofOfPossession)` | `operatorAddress` (`ledger:capability_denied`) | Verifies ML-DSA-65 proof-of-possession under `newConsensusPubKey`; schedules key rotation to take effect at `currentEpoch + epochLookahead + 1` (never mutates active epoch keys mid-epoch). |
| `delegate(validatorId, bondBucket)` | Any signed account | Rejects if validator is `'tombstoned'`. Settles pending delegator rewards first. Mints `shares = floor(amount * totalShares / totalBonded)`. Deposits into `bondedVaultId`. |
| `undelegate(validatorId, sharesToBurn)` | Delegator | Settles pending rewards. Computes `amount = floor(sharesToBurn * totalBonded / totalShares)`. If `delegator === operatorAddress` and remaining `selfBond < minSelfBond`, marks validator `'inactive'` for next snapshot. Enqueues `UnbondingEntry` with `completionEpoch = currentEpoch + unbondingEpochs` (remains slashable until `completionEpoch`). |
| `redelegate(srcValidatorId, dstValidatorId, sharesToMove)` | Delegator | Rejects if `dst` is `'tombstoned'` or `src` has an active uncompleted redelegation into `src` (prevents transitive slash evasion). Records a slash-link valid for `unbondingEpochs` so a fault by `src` during the window still slashes the redelegated stake on `dst`. |
| `claimRewards(validatorId)` | Delegator / Operator | Withdraws `floor(shares * rewardPerShareAccum / 1e18) - rewardDebt` (+ `operatorCommissionPending` for operator) from `rewardVaultId` into a linear `Bucket` returned to caller. |
| `unjail(validatorId)` | `operatorAddress` | Allowed only when `status === 'jailed'`, `currentEpoch >= jailedUntilEpoch`, and `selfBond >= minSelfBond`. Transitions status to `'inactive'` and resets `signingWindowMissed = 0`. Never allowed for `'tombstoned'`. |
| `submitSlashEvidence(evidence)` | Permissionless (anyone) | Verifies `PosEquivocationEvidence` (§4.4), executes correlated slashing, pays whistleblower bounty, tombstones validator, and schedules emergency handover if threshold breached. |
| `endBlockTick(commitSigners, missedRevealers, feeRewardBucket)` | Kernel-internal per settled height (`UP-3`) | 1. Credits `feeRewardBucket` (+ per-block share of `epochEmissionAtoms`) proportionally to active validators who signed `commitSigners` (minus `commissionBps`, updating `rewardPerShareAccum` in O($|V_E|$)). 2. Updates `signingWindowBitset` and executes downtime slashing (§4.4.2). 3. At `height === epochSnapshotHeight(E + epochLookahead)`: freezes `epochSnapshots[E + epochLookahead]` by selecting top `maxActiveValidators` non-jailed/non-tombstoned validators with `floor(totalBonded / stakeUnit) >= 1` (tie-break: ascending `validatorId`), computing `epochSeed = SHA-256(prevStateRoot || currentHeight || nextEpoch)`. 4. At epoch boundary: matures `unbondingQueue` entries with `completionEpoch <= newEpoch` into withdrawable claims. |

### 4.4 Automatic On-Log Slashing (`chronolog-ledger/slashing/v1`)

#### 4.4.1 Equivocation Slashing (Double-Signing & Conflicting Settlements)

```ts
export type PosEquivocationEvidence =
  | {
      readonly format: 'chronolog-pos-consensus/v1'
      readonly kind: 'vote-equivocation'
      readonly logId: string
      readonly contractId: string
      readonly epoch: number
      readonly height: number
      readonly round: number
      readonly voteKind: 'proposal' | 'prevote' | 'precommit'
      readonly validatorId: string
      readonly valueIdA: string | null    // canonical hex or null (Nil)
      readonly signatureA: string         // 3,309 B ML-DSA-65 sig
      readonly valueIdB: string | null
      readonly signatureB: string         // 3,309 B ML-DSA-65 sig
    }
  | {
      readonly format: 'chronolog-pos-consensus/v1'
      readonly kind: 'settlement-equivocation'
      readonly logId: string
      readonly contractId: string
      readonly epoch: number
      readonly height: number
      readonly validatorId: string
      readonly roundA: number
      readonly statementA: SettlementStatement
      readonly signatureA: string
      readonly roundB: number
      readonly statementB: SettlementStatement
      readonly signatureB: string
    }
```

**Deterministic Verification in `$staking.submitSlashEvidence`:**
1. Check `evidence.logId === ctx.logId` and `evidence.epoch <= currentEpoch` and `currentEpoch - evidence.epoch <= params.unbondingEpochs` (if expired, reject with `consensus:slash_evidence_invalid`).
2. Look up `snapshot = epochSnapshots[evidence.epoch]` and find `validatorEntry` by `validatorId`. Verify `evidence.contractId === consensusContractId(snapshot)`. If missing, reject with `consensus:slash_evidence_invalid`.
3. Compute canonical fault identity:
   ```text
   evidenceDigest = hashDomain("chronolog-ledger/slashing/v1", canonicalCbor([
     evidence.logId, evidence.kind, evidence.epoch, evidence.height,
     evidence.kind === "vote-equivocation" ? evidence.round : 0,
     evidence.kind === "vote-equivocation" ? evidence.voteKind : "settlement",
     evidence.validatorId
   ]))
   ```
   If `slashingLedger.has(evidenceDigest)`, reject with `consensus:slash_evidence_invalid` (prevents double-slashing the exact same equivocation).
4. Verify strict conflict:
   - For `'vote-equivocation'`: `valueIdA !== valueIdB` and canonical tie-break `String(valueIdA) < String(valueIdB)`. Verify both ML-DSA-65 signatures against `validatorEntry.mlDsa65PubKey` over `malachiteWireSigningBytes(...)`.
   - For `'settlement-equivocation'`: `statementA.height === statementB.height === evidence.height`, `statementA.epoch === statementB.epoch === evidence.epoch`, `settlementStatementId(statementA) < settlementStatementId(statementB)`. Verify both ML-DSA-65 signatures over `posVoteSigningBytes('commit', roundX, statementX)`.
   - Any verification failure rejects with `consensus:slash_evidence_invalid`.

**Correlated Slashing Calculation (Anti-Cartel Deterrence):**
To ensure an isolated operator crash-recovery mistake is penalized moderately while a coordinated $\ge 1/3$ BFT attack loses **100%** of its stake:
1. Record `(validatorId, validatorEntry.votingPower)` in `correlatedFaultWindow[evidence.epoch]` (deduplicated per validator within the window).
2. Compute `correlatedPower` = sum of `votingPower` of all distinct validators who equivocated in epochs `[evidence.epoch - 1, evidence.epoch + 1]`.
3. Compute exact integer slash basis points:
   $$\text{slashBps} = \min\!\left(10000,\; \text{params.slashBpsEquivocation} + \left\lfloor \frac{3 \cdot \text{correlatedPower} \cdot 10000}{\text{snapshot.totalVotingPower}} \right\rfloor\right)$$
   - Notice: if $\text{correlatedPower} \cdot 3 \ge \text{snapshot.totalVotingPower}$ (i.e., $\ge 1/3$ Byzantine stake), the correlated term alone reaches $10000$ bps (**100% slash**).
   - If subsequent co-conspirators are reported later within the same $\pm 1$ epoch window, previously slashed validators in that window receive an **incremental catch-up slash** up to the new `slashBps` over their remaining bonded + unbonding stake!
4. **Proportional Execution:**
   - Slash `slashBps / 10000` from the validator's `totalBonded` (`selfBond` and all delegators proportionally via invariant `totalShares`), every active `UnbondingEntry` for `validatorId` with `creationEpoch <= evidence.epoch` and `completionEpoch > currentEpoch`, and any active transitive redelegations from `validatorId`.
   - Route `floor(slashedTotal * slashWhistleblowerBps / 10000)` to the reporter's account; burn the remainder via `$assets` burn primitive.
   - Set `validator.status = 'tombstoned'` and `validator.tombstonedAtEpoch = currentEpoch`.

**Chain Continuation & Emergency Epoch Handover (No Permanent Bricking):**
- **Case 1 ($< 1/3$ Byzantine stake equivocates):** Malachite BFT safety guarantees at most ONE valid $> 2/3$ `SettlementStatement` is decided at `(epoch, height)`. Conflicting single-validator votes are packaged into `submitSlashEvidence` and settled in subsequent blocks without stalling consensus.
  - If cumulative tombstoned voting power in `currentEpoch` exceeds `params.emergencyHandoverTombstoneBps` (default 10% of `totalVotingPower`), `$staking` deterministically emits an `emergencyHandoverDigest` and sets `effectiveEndHeight = currentHeight + 2`, forcing an accelerated dual-certificate epoch handover that immediately ejects all tombstoned validators and restores full $f < 1/3$ safety margin.
- **Case 2 ($\ge 1/3$ Byzantine stake equivocates and certifies two conflicting `SettlementStatement`s):** `SettlementAdmission` detects the same-epoch conflict, halts advancement without rewinding, and exposes the complete `settlement-equivocation` evidence for all overlapping signers ($\ge 1/3$ stake), enabling 100% stake burn in constitutional social recovery.

#### 4.4.2 Liveness / Downtime Slashing
Tracked deterministically in `endBlockTick` for every active validator in `epochSnapshots[currentEpoch]`:
1. Extract `signedSet` from the settled height's `PosQuorumCert`:
   - In `'quorum-cert-raw'`: exact set of `signatures[*].signer`.
   - In `'quorum-cert-stark'`: exact set of `1`-bits in `signerBitset` (proven valid inside the STARK circuit, Spec 05).
2. Advance each active validator's `signingWindowBitset` ring buffer (length `downtimeWindowBlocks`):
   - Set bit `height % downtimeWindowBlocks` to `1` if in `signedSet`, `0` otherwise, updating `signingWindowMissed` in O(1).
   - Also increment `missedRevealCount` if the validator was in the previous height's encrypted-mempool decryption committee and failed to contribute a valid share within the reveal window.
3. **Trigger:** If `height - epochStartHeight >= downtimeWindowBlocks` (or validator has been active for $\ge \text{downtimeWindowBlocks}$) AND `(downtimeWindowBlocks - signingWindowMissed) * 10000 < downtimeWindowBlocks * minSignedPerWindowBps` (OR `missedRevealCount > maxMissedRevealsPerEpoch`):
   - Deterministically slash `params.slashBpsDowntime` (e.g. 1%) from `totalBonded` + active `unbondingQueue` (burned via `$assets`).
   - Transition `validator.status = 'jailed'`, `jailedUntilEpoch = currentEpoch + params.jailDurationEpochs`, reset `signingWindowMissed = 0`.
   - Exclude validator from all future `epochSnapshots` until `unjail()` succeeds.

### 4.5 Weak Subjectivity & Dual-Certificate Epoch Handover

1. **Dual-Certificate Activation (`SettlementAdmission` Invariant):**
   - At `height === config.endHeight` (or `effectiveEndHeight` on emergency handover), the proposer MUST populate `statement.next = normalizeConsensusContract(nextContract)` where `nextContract.config === $staking.epochSnapshots[epoch + 1]`.
   - `UP-3` binds the PoS verifier (`PosVerifier.query`) to verify that `statement.next` matches the exact `$staking.epochSnapshots[epoch + 1]` committed by the deterministic kernel state at `prevStateRoot` (verified at `height === endHeight` when `epochLookahead >= 1`, because `epochSnapshots[epoch + 1]` was already frozen at least one full epoch earlier!).
   - Both proofs are mandatory:
     - `proof.commit`: $> 2/3$ of Epoch $E$ voting power signs `posVoteSigningBytes('commit', round, statement)`.
     - `proof.readiness`: $> 2/3$ of Epoch $E+1$ voting power signs `posVoteSigningBytes('readiness', 0, statement)`.
   - The Malachite driver (`attachConsensusDriver`) stages readiness collection before sealing old-epoch signing in its fenced durable journal (`CONSENSUS_ENGINES.md`), guaranteeing crash-safe handover with zero double-signing.
2. **Weak Subjectivity Period ($W_{\text{ws}}$):**
   - Because validators whose unbonding period has elapsed have zero remaining slashable bond, a malicious cartel of *former* validators holding $> 2/3$ of an ancient epoch $E_{\text{old}}$ could forge an alternate history starting at $E_{\text{old}} + 1$ (long-range attack).
   - **Strict Protocol Bound:**
     $$W_{\text{ws}} = \text{params.unbondingEpochs} - \text{params.epochLookahead} - 1$$
     (With `unbondingEpochs = 21`, `epochLookahead = 1`, $W_{\text{ws}} = 19$ epochs.)
   - Any node or light client offline for $> W_{\text{ws}}$ epochs MUST reject unanchored historical sync from genesis and bootstrap from a trusted recent weak-subjectivity checkpoint (`epoch >= latestEpoch - W_ws`) distributed out-of-band or anchored on a live peer mesh (`$peers`). Within $W_{\text{ws}}$, any conflicting chain is provably slashable at 100% bond loss.

---

## 5. Censorship Resistance & Post-Quantum MEV Protection

### 5.1 FOCIL-Style Inclusion Lists (Multi-Proposer Input Cuts)

Even with honest $> 2/3$ stake, a single malicious or OFAC/MEV-censoring block proposer can delay targeted transactions for consecutive rounds. Chronolog Ledger integrates **Fork-Choice Enforced Inclusion Lists (FOCIL)** directly into the `chronolog-pos-consensus/v1` Malachite proposal validation hook (`BftVerification::validate_value` / `validate` step effect) without modifying Tendermint safety.

#### Committee Selection & Signed `InclusionList` Format
At every height $h$ in epoch $E$ when `config.focil.enabled === true`:
1. Select an ordered committee of $K = \min(\text{config.focil.committeeSizeK}, |V_E|)$ distinct validators **without replacement**, stake-weighted deterministically from `(epochSeed, height)`:
   ```text
   For slot s in 0 .. K-1:
     digest = hashDomain("chronolog-ledger/pos-vote/v1", canonicalCbor([
       "focil-committee", logId, epoch, config.epochSeed, height, s
     ]))
     Pick validator from remaining unselected validators using u128_be(digest[0..16]) % remainingPower.
   ```
2. Each committee member $v \in \text{ILCommittee}(E, h)$ constructs an `InclusionList` containing up to `maxIlItems` (default 128) and `maxIlBytes` (default 64 KiB) of pending inputs (public operations or `chronolog-encrypted-tx/v1` envelopes) that pass `precheckOp` locally:
   ```ts
   export interface FocilInclusionList {
     readonly format: 'chronolog-pos-consensus/v1'
     readonly kind: 'inclusion-list'
     readonly logId: string
     readonly contractId: string
     readonly epoch: number
     readonly height: number
     readonly committeeIndex: number      // 0 .. K-1
     readonly authorId: string            // validatorId
     /** Sorted unique SettlementInput refs whose bytes are available in public CAS / gossip. */
     readonly inputs: readonly SettlementInput[]
     readonly signature: string           // ML-DSA-65 over hashDomain("chronolog-ledger/pos-vote/v1", ["focil-il", ...])
   }
   ```
3. **Protocol Timing & Attester Satisfaction Rule:**
   - **Phase 1 ($[T_0, T_{\text{IL}}]$):** Committee members broadcast their signed `FocilInclusionList`s. Each honest validator verifies signatures and input availability (`precheckOp`), collecting valid ILs into a local view `observedILs(h)`. At deadline $T_{\text{IL}}$, each validator freezes `frozenILs(h)` (and rejects late ILs for height $h$).
   - **Phase 2 (Proposal Construction):** The height-$h$ proposer builds `SettlementDelta(h)` including all valid inputs from all observed ILs (up to block gas limit `maxBlockGas` and delta budget 65,536 inputs / 8 MiB), records `focilRoot` and `focilCommitteeBitset` in `PosBlockContext`, and broadcasts the Malachite `Proposal`.
   - **Phase 3 (Malachite `validate_value` Satisfaction Gate):** Before emitting a `Prevote(Val)` for `proposal`, every honest validator runs `checkFocilSatisfaction(proposal, delta, frozenILs(h), settledStateView)`:
     - Let `remainingGas = $fees.maxBlockGas - sumGas(delta.inputs)` and `remainingSlots = 65_536 - delta.inputs.length`.
     - For every `il` in `frozenILs(h)` and every `input` in `il.inputs`:
       - If `input` is already in `delta.inputs` OR already settled in an earlier height $\Rightarrow$ **satisfied**.
       - Else if `precheckOp(input, postDeltaPrecheckState)` is **invalid** (e.g., sender's nonce was already consumed by another tx in `delta`, or sender's balance was drained by an earlier tx in `delta`) $\Rightarrow$ **satisfied (conditionally invalidated)**.
       - Else if `input.gasLimit > remainingGas` OR `remainingSlots === 0` $\Rightarrow$ **satisfied (block full)**.
       - Else $\Rightarrow$ **UNSATISFIED**: return `Validity::Invalid`!
   - When `validate_value` returns `Validity::Invalid`, the Malachite driver prevotes `Nil` for this round. If $> 1/3$ of honest stake observed the omitted IL before $T_{\text{IL}}$, the censoring proposer **cannot reach $> 2/3$ prevotes**, triggering an immediate round change to a new proposer!
   - **Round-Change Liveness Escape:** To prevent stalling under extreme network asynchrony where validators have disjoint `frozenILs`, for `round >= 2` of height $h$, validators relax `frozenILs` to only require ILs that have been echoed by at least $f+1$ voting power (or after `round >= 4`, drop IL enforcement for that single height so liveness is never permanently blocked).
   - **Censorship Bound:** Under $f < 1/3$ Byzantine stake and $K = 16$, the probability that ALL 16 IL committee members are Byzantine in a given height is $< (1/3)^{16} \approx 2.3 \times 10^{-8}$.

### 5.2 Pure Post-Quantum Encrypted Mempool (`chronolog-encrypted-tx/v1`)

To defeat frontrunning, sandwiching, and toxic MEV while keeping consensus 100% pure post-quantum, Chronolog Ledger builds directly on Chronolog's native blind-validator opaque-envelope ordering (`SettlementInput { kind: 'envelope', id }`).

#### Cryptographic Design Tradeoff Analysis (Why Pure PQ Requires Care)

| Candidate Construction | Pure PQ? | NIST Standard? | Bandwidth / Complexity | Verdict |
| :--- | :---: | :---: | :--- | :--- |
| Threshold BLS / IBE (Shutter, Ferveo) | **No** (broken by Shor) | No | ~200 B | **FORBIDDEN** by `00-ARCHITECTURE.md` §4 |
| Lattice Threshold-ML-KEM / LWE DKG | Yes | **Not yet** (no FIPS standard; complex noise-flooding + ZK share proofs) | High DKG overhead, unaudited | **Deferred** to future `scheme: 'pq-threshold-kem-v2'` upgrade slot |
| **Per-Tx Shamir $(t, M)$ + ML-KEM-768 Wrap (`ml-kem-shamir-v1`)** | **Yes** (100% FIPS 203 + SHA-256 + AES-256-GCM) | **Yes** (FIPS 203 + FIPS 204) | ~11.4 KiB CAS blob for $M=10, t=7$; **32 B** digest in `SettlementDelta` | **SELECTED (v1 Default)** — zero elliptic curves, zero interactive DKG, instant epoch rotation, formally verifiable today |

#### Exact `chronolog-encrypted-tx/v1` Envelope Schema

Stored in public CAS (`cas:sha256-...`); only its 32-byte digest enters `SettlementDelta.inputs` as `{ kind: 'envelope', id }`:

```ts
export interface EncryptedMempoolEnvelope {
  readonly format: 'chronolog-encrypted-tx/v1'
  readonly scheme: 'ml-kem-shamir-v1'
  readonly logId: string                  // 64-hex
  readonly partitionKey: string           // canonical partitionKey(partition)
  readonly epoch: number                  // target PoS epoch
  readonly maxValidHeight: number         // expires if not settled by this height
  /** Plaintext anti-DoS fee & nonce header checked by precheckOp BEFORE settlement. */
  readonly header: {
    readonly sender: string               // 64-hex ML-DSA-65 pubkey hash
    readonly senderPubKey: string         // 3,904-hex ML-DSA-65 pubkey
    readonly nonce: number                // uint53 sequential sender nonce
    readonly gasLimit: number             // uint53 <= $fees.maxBlockGas
    readonly maxFeePerGas: string         // U256 decimal string
    readonly maxPriorityFeePerGas: string // U256 decimal string
    readonly payloadCiphertextLength: number // padded to 256-byte bucket (hides exact calldata size)
  }
  /** Deterministic decryption committee of size M sampled from epochSnapshots[epoch]
   *  using (epochSeed, floor(maxValidHeight / committeeWindow)) so the client knows M offline. */
  readonly committeeWindow: number
  readonly thresholdT: number             // t <= M; default M=10, t=7 (tolerates <1/3 Byzantine)
  /** Ordered M share slots matching the deterministic decryption committee. */
  readonly wrappedShares: readonly {
    readonly validatorId: string
    readonly shareIndex: number           // 1 .. M (Shamir x-coordinate in GF(2^8))
    readonly shareHash: string            // SHA-256(shareBytes[32] || u8(shareIndex) || headerDigest)
    /** RFC 9180 HPKE / ML-KEM-768 ciphertext wrapping the 32-byte Shamir share (1,088 B KEM ct + 48 B AEAD). */
    readonly kemCiphertext: string        // hex, 1,136 bytes
  }[]
  /** SHA-256 of the plaintext 32-byte symmetric key K_tx (binds all share interpolations to one unique key). */
  readonly keyCommitment: string
  /** hkdf-aes-256-gcm ciphertext of padded canonical signed Chronolog Operation.
   *  Nonce = 24-byte random salt; AAD = canonicalCbor(['chronolog-encrypted-tx/v1', logId, partitionKey, epoch, maxValidHeight, header, keyCommitment]). */
  readonly salt24: string                 // 48-hex (24 bytes)
  readonly ciphertext: string             // hex (padded plaintext + 16-byte GCM tag)
  /** Outer ML-DSA-65 signature by header.senderPubKey committing header + wrappedShares + keyCommitment + ciphertext. */
  readonly outerSignature: string         // 6,618-hex (3,309 B)
}
```

#### Exact Two-Phase Settle-Then-Reveal Execution Lifecycle

```
Height h (Settle Phase)                     Height h+1 (Reveal & Execute Phase)
┌──────────────────────────────────┐        ┌──────────────────────────────────────────┐
│ 1. User builds EncryptedEnvelope │        │ 4. Committee members observe finalized   │
│    (K_tx split (t,M) over GF(2⁸),│        │    SettlementStatement(h), decapsulate   │
│     wrapped via ML-KEM-768).     │        │    ML-KEM-768 shares, sign & broadcast   │
│ 2. precheckOp validates outer    │        │    DecryptionShareBundle(E, h, v).       │
│    header (nonce, fee, sig)      │        │ 5. Proposer of h+1 attaches >= t valid   │
│    WITHOUT decrypting payload!   │───────▶│    shares per envelope in context        │
│ 3. Blind Malachite validators    │        │    (prevHeightDecryptRef).               │
│    settle 32-byte envelope digest│        │ 6. Deterministic TopicKernel reconstructs│
│    in SettlementDelta(h) in a    │        │    K_tx (Lagrange over GF(2⁸)), verifies │
│    fixed, immutable order.       │        │    SHA-256(K_tx)==keyCommitment, opens   │
└──────────────────────────────────┘        │    AEAD, and executes ops in h's EXACT   │
                                            │    committed order!                      │
                                            └──────────────────────────────────────────┘
```

#### Deterministic Edge-Case Handling (Griefing & Withholding Resistance)
1. **Valid Reveal & Decryption:** The kernel selects the canonically lowest $t$ valid shares (each verified against `wrappedShares[j].shareHash`), performs deterministic Lagrange interpolation over $\text{GF}(2^8)$ (irreducible polynomial $x^8 + x^4 + x^3 + x + 1$, `0x11B`), checks `SHA-256(K_tx) === keyCommitment`, decrypts `ciphertext` with `hkdf-aes-256-gcm` and the exact AAD, verifies that the inner signed Chronolog Operation's author equals `header.sender` and its nonce equals `header.nonce`, and executes it in the exact position committed at height $h$.
2. **Malicious Sender (Inconsistent Shamir Polynomial or Garbage Ciphertext):**
   - If the lowest $t$ hash-verified shares interpolate a `K_tx` whose `SHA-256(K_tx) !== keyCommitment`, OR AEAD decryption fails, OR inner operation does not match `header.sender`/`header.nonce`:
   - The transaction **deterministically resolves to a paid no-op**: the kernel increments `header.sender`'s nonce and charges `minEncryptedPenaltyGas` (e.g. 50,000 gas $\times$ `baseFee`) from the sender's balance in `$fees`.
   - Result: A malicious sender can NEVER cause consensus disagreement, stall the chain, or grief validators for free.
3. **Malicious Committee Member (Invalid Share or Withholding):**
   - Any revealed share failing `SHA-256(shareBytes || shareIndex || headerDigest) === shareHash` is rejected immediately during proposal assembly and ignored; the offending validator is marked as having missed the reveal.
   - Because $M$ is chosen with $t \le M - f_M$ (default $M = 10, t = 7$ or $M = 16, t = 11$, tolerating $< 1/3$ Byzantine members; note that if $t = \lfloor M/2 \rfloor + 1$ is configured for higher liveness tolerance up to $< 1/2$ crash/withholding, secrecy holds against $< 1/2$ colluding committee members—recommended default: **$M = 13, t = 9$** gives secrecy against up to 8 colluding committee members AND liveness against up to 4 offline/Byzantine members!), honest committee members always reach $t$ shares.
   - If in a pathological network stall fewer than $t$ shares arrive by height $h + 1$, the proposer may defer reveal by up to `maxRevealDelayBlocks = 2`; if still $< t$ shares after `maxRevealDelayBlocks`, the envelope expires unexecuted with zero fee charged to the sender, and all non-revealing committee members incur `missedRevealCount` penalties in `$staking.endBlockTick`.
4. **Bandwidth & Storage Budget:**
   - At $M = 13$, one `chronolog-encrypted-tx/v1` blob is $13 \times 1,136 + \sim 4,000 \approx 18.8$ KiB in CAS, while its `SettlementDelta` entry is **only 32 bytes**. A block settling 200 encrypted swaps adds just 6.4 KiB to the Malachite consensus proposal and ~3.7 MiB to out-of-band CAS blob gossip.
   - Decryption share bundles are tiny: $t = 9$ shares $\times$ 32 bytes = **288 bytes** per encrypted tx plus 1 ML-DSA-65 signature (3,309 B) amortized across ALL encrypted txs settled at height $h$ per committee validator!

---

## 6. Post-Quantum Light-Client Sync Protocol

Light clients (browser wallets, mobile apps, and foreign logs' `$peers` light-client reducers in Spec 04) track finalized headers and validator-set transitions of any TSA or PoS BFT Chronolog log in O(epochs) work without downloading or replaying transactions.

### 6.1 Light-Client State & Transition Verification

```ts
export interface LightClientTrustedState {
  readonly logId: string
  readonly partition: Partition
  readonly contractId: string
  readonly activeContract: ConsensusContract  // PosConsensusConfig or TsaConsensusConfig
  readonly epoch: number
  readonly height: number
  readonly statementId: string
  readonly throughMs: number
  readonly verifiedStateRoot: string | null   // from PosBlockContext.prevStateRoot (height - 1)
  readonly verifiedPartitionRoot: string | null
  readonly weakSubjectivityEpochFloor: number // reject headers older than this without re-anchoring
}
```

#### Header Sync Algorithm (`syncLightClient`)
1. **Bootstrap:** Initialize from either (a) genesis `ConsensusContract` (if within $W_{\text{ws}}$ or TSA mode) or (b) a trusted weak-subjectivity `EpochValidatorSnapshot` + `SettlementStatement` within $W_{\text{ws}}$ epochs of wall-clock head.
2. **Epoch-Skipping Traversal ($E_{\text{cur}} \to E_{\text{target}}$):**
   - For each epoch transition $e = E_{\text{cur}}, \dots, E_{\text{target}} - 1$, the light client fetches ONLY the single epoch-handover `SettlementStatement(h_end(e))` (where `statement.next !== null`) and its `SettlementProof { commit, readiness }`:
     - Verify `statement.contract === trusted.contractId` and `statement.epoch === trusted.epoch`.
     - Verify `proof.commit` satisfies `trusted.activeContract` ($> 2/3$ of Epoch $e$ voting power).
     - Verify `proof.readiness` satisfies `statement.next` ($> 2/3$ of Epoch $e+1$ voting power).
     - Advance `trusted.activeContract = statement.next`, `trusted.epoch = e + 1`, `trusted.contractId = consensusContractId(statement.next)`.
   - Notice: **zero intermediate blocks inside epoch $e$ need to be downloaded** unless verifying an intermediate state root! (At the target epoch $E_{\text{target}}$, the light client fetches the single latest `SettlementStatement(h_target)` + `proof.commit` to obtain `verifiedStateRoot` / `verifiedPartitionRoot` for height `h_target - 1`, then verifies any `chronolog-state-proof/v1` from Spec 04 directly against `verifiedPartitionRoot`!)
3. **Conflicting-Header Detection (Bisection & Slashing):**
   - Light clients connect to $\ge 2$ independent peers (primary + witness). If a witness supplies a valid signed `SettlementStatement` at the same `(epoch, height)` with a different `statementId`, the light client immediately constructs `PosEquivocationEvidence` (`settlement-equivocation`) or `TsaEquivocationProof`, halts state acceptance, and broadcasts the proof for on-log slashing.

### 6.2 Post-Quantum Bandwidth & Verification Latency Analysis

Because ML-DSA-65 signatures (3,309 B) are ~52× larger than classical Ed25519 (64 B) and cannot be classically BLS-aggregated, bandwidth budgeting is a first-class engineering constraint:

| Validator Set Size ($N$) | Min $>2/3$ Signers ($k$) | Raw Single-Height QC (`quorum-cert-raw`) | Raw Epoch Handover (`commit` + `readiness`) | Raw Verify CPU (JS/WASM) | Spec 05 PQ STARK QC (`quorum-cert-stark`) | STARK Verify CPU (`chronolog:zk`) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `16` | `11` | `36.4 KB` | `72.8 KB` | `~2.8 ms` | `~65 KB` | `~8 ms` |
| `64` | `43` | `142.3 KB` | `284.6 KB` | `~10.8 ms` | `~78 KB` | `~10 ms` |
| `128` | `86` | `284.6 KB` | `569.2 KB` | `~21.5 ms` | `~92 KB` | `~12 ms` |
| `256` (max) | `171` | `565.8 KB` | `1,131.6 KB` | `~42.8 ms` | `~110 KB` | `~14 ms` |
| **30-Epoch Catch-Up ($N=128$)** | `30 × 2 × 86` | `17.1 MB` (raw chain) | — | `~645 ms` | **`~115 KB`** (batched recursive STARK) | **`~15 ms`** |

**Key Engineering Decisions:**
1. **Within `SETTLEMENT_CANONICAL_LIMITS`:** Even at the hard cap $N = 256$, a raw dual-certificate epoch handover is `1.13 MB`, comfortably inside Chronolog's `2 MiB` canonical settlement limit (`settlement.ts:72`).
2. **Canonical Fallback vs STARK Fast Path:** `chronolog-pos-consensus/v1` ALWAYS accepts `'quorum-cert-raw'` as the permissionless fallback (so consensus liveness never depends on external STARK provers). When `config.starkQuorumVkRef !== null`, light clients and `$peers` bridges prefer `'quorum-cert-stark'` (Spec 05), which proves in zero-knowledge/hash-based STARK that:
   - Every `1`-bit in `signerBitset` corresponds to a valid ML-DSA-65 signature by `validators[i].mlDsa65PubKey` over `posVoteSigningBytes(phase, round, statement)`,
   - The validator set hashes to `consensusContractId(config)`, and
   - `signedVotingPower * 3 > totalVotingPower * 2`.
   Any invalid STARK proof rejects deterministically with `zk:invalid_proof` / `zk:public_input_mismatch`.

---

## 7. Threat Model, Formal Verification Obligations & Acceptance Tests

### 7.1 Threat Model Matrix

| Threat / Adversary | Assumption | Mechanism & Defense | Error / Outcome |
| :--- | :--- | :--- | :--- |
| **TSA Equivocation** (split view to two clients) | Malicious TSA sequencer | `SettlementAdmission` detects duplicate `(contract, epoch, height)`, halts advancement without rewind, builds `TsaEquivocationProof` | `consensus:tsa_equivocation` + 100% hub bond slash + L2 escape hatch |
| **TSA / L2 Censorship** | Malicious TSA ignores user tx | Parent-hub `$l2` forced-inclusion queue + mandatory `forcedInclusionWatermark` | `consensus:forced_inclusion_missed` + direct hub forced exit |
| **PoS Double-Signing ($<1/3$ stake)** | Byzantine validator(s) | Malachite prevents conflicting commit; `submitSlashEvidence` slashes & tombstones; emergency handover if $>10\%$ tombstoned | Base + correlated slash; chain continues uninterrupted |
| **PoS Safety Cartel ($\ge 1/3$ stake)** | Coordinated Byzantine cartel | `SettlementAdmission` halts on conflict; correlated slashing formula reaches `10000` bps | **100% stake burn** across bonded + unbonding + redelegated stake |
| **Long-Range Nothing-at-Stake** | Old withdrawn keys ($>W_{\text{ws}}$) | Weak-subjectivity bound $W_{\text{ws}} = \text{unbondingEpochs} - \text{epochLookahead} - 1$ | Rejected by light clients outside $W_{\text{ws}}$ |
| **Single-Proposer Censorship** | Malicious PoS block proposer | FOCIL $K$-member stake-weighted IL committee; `validate_value` rejects proposals omitting satisfiable IL ops | `Validity::Invalid` $\to$ `Prevote(Nil)` $\to$ round change |
| **Frontrunning / Sandwich MEV** | Malicious proposer / observer | `chronolog-encrypted-tx/v1`: $(t, M)$ Shamir + ML-KEM-768 settled as opaque digest at $h$, revealed & executed at $h+1$ | Cryptographic secrecy pre-settlement under $<t$ corrupt committee members |
| **Encrypted-Tx Griefing** | Malicious user sends bogus shares/ciphertext | Plaintext anti-DoS header verified by `precheckOp`; failed decryption charges `minEncryptedPenaltyGas` & increments nonce | Paid no-op; zero consensus stall |
| **Validator Crash / Stale Process Double-Sign** | Crashed/restarted validator process | `ProtocolStepJournal` monotonic ownership fence + commit-before-sign `persist` effect | Stale process rejected by fence before emitting any signature |

### 7.2 Formal Verification Obligations

All models below are mandatory CI/release gates for `chronolog-ledger` Consensus v1:

1. **TLA+ Safety & Liveness Specifications (`verification/tla/`):**
   - `TsaEquivocationAndForcedInclusion.tla`:
     - *Safety:* `NoRewindOnEquivocation` (a replica never advances past a conflicting height or rewinds a pinned frontier), `EquivocationImpliesSlashableProof` (whenever two honest replicas accept distinct statements at height $h$ with $2t > n$, the union of their evidence yields a valid `TsaEquivocationProof` with non-empty `offendingSigners`).
     - *Liveness:* `ForcedInclusionBoundedExit` (under fair hub liveness, every `$l2` inbox entry is either settled in a child TSA batch within `forcedInclusionWindowBlocks` or triggers `consensus:forced_inclusion_missed`).
   - `PosEpochHandoverAndSlashing.tla`:
     - *Safety:* `UniqueActiveEpochContract` (dual `commit` + `readiness` certificates guarantee no two honest nodes activate conflicting `ConsensusContract`s at epoch $E+1$), `NoDoubleSlash` (each `evidenceDigest` slashes at most once, modulo bounded catch-up up to 100%), `StakeConservation` (bonded + unbonding + burned + whistleblower == initial total), `CartelFullSlash` ($\ge 1/3$ equivocating stake reaches `slashBps === 10000`), and `WeakSubjectivitySafety` (no unslashable fork within $W_{\text{ws}}$).
   - `FocilInclusionLiveness.tla`:
     - *Liveness:* Under partial synchrony (post-GST), $f < 1/3$ Byzantine stake, and at least 1 honest validator in the $K$-member IL committee, every valid `precheckOp`-passing operation submitted before $T_{\text{IL}}$ with gas $\le$ available block gas is included within $\le 2$ rounds.
2. **Stateright Adversarial Model Checking (`protocols/tests/pos_stateright.rs`):**
   - Extends Chronolog's existing Malachite Stateright 0.31.0 harness over the real Rust `BftHost` + `StepMachine`:
     - Skewed non-unit voting power distributions (`[40, 25, 20, 15]`, `[34, 33, 33]`, `[50, 20, 15, 10, 5]`) verifying exact $>2/3$ agreement and zero safety violations under arbitrary message reordering, duplication, drop, and crash/restart.
     - Explicit Byzantine actor emitting conflicting prevotes/precommits and malformed proposals while honest nodes reject via FOCIL `Validity::Invalid` and progress across rounds.
     - Epoch rollover crash injection between `readiness` staging, old-signing closure, and terminal `commit` emission verifying the `persist` ownership fence prevents self-equivocation.
3. **Tamarin / ProVerif Symbolic Security Proof (`verification/tamarin/encrypted_mempool.spthy`):**
   - Symbolic Dolev-Yao model of `chronolog-encrypted-tx/v1` (`ml-kem-shamir-v1` with ML-KEM-768, $(t, M)$ secret sharing, `shareHash`, `keyCommitment`, and `hkdf-aes-256-gcm` AAD):
     - *Lemma `PreSettlementSecrecy`:* For any adversary corrupting strictly fewer than $t$ decryption committee members, the plaintext inner operation is unreachable prior to the `Settled(h)` event.
     - *Lemma `HeaderPayloadBinding`:* No adversary can transplant a valid ciphertext into a different `(logId, epoch, header.sender, header.nonce)` without breaking AEAD authentication.
     - *Lemma `HonestRevealReconstruction`:* Once `Settled(h)` occurs and $\ge t$ honest committee members run `Reveal`, every honest verifier derives the unique `K_tx` matching `keyCommitment` even in the presence of up to $M - t$ forged shares.

### 7.3 Deterministic Simulation Testing (DST) & Acceptance Test Suite

Every test below MUST execute deterministically with seeded PRNGs and pass across Node (`node:sqlite`), Browser (IndexedDB), and `workerd` with bit-identical `stateRoot`, `partitionRoot`, and `slashingLedger` digests:

| Test File | Verified Behavior & Pass Criterion |
| :--- | :--- |
| `tests/consensus/monotonic-upgrade-ladder.test.ts` | Log starts eventual (`local-eventual`) $\to$ `$admission.activateConsensus` to TSA (`tsa-soft`) $\to$ certified dual-proof handover to Raft (`bft-prefix`, `faultModel: 'cft'`) $\to$ certified handover to PoS BFT (`bft-prefix`, `faultModel: 'bft'`). Verifies downgrade attempts (`PoS -> TSA`) fail deterministically and `UP-4` `FinalityTier` updates monotonically. |
| `tests/consensus/tsa-equivocation.test.ts` | Single and 2-of-3 TSA sequencers sign conflicting batches at height 5. Verifies clients halt at height 4 without rewind, produce canonical `TsaEquivocationProof` (`consensus:tsa_equivocation`), and hub submission slashes 100% of overlapping signer bonds. |
| `tests/consensus/tsa-forced-inclusion.test.ts` | User enqueues tx in parent hub `$l2` inbox; TSA omits it beyond `forcedInclusionWindowBlocks`. Verifies `consensus:forced_inclusion_missed` rejection on both hub anchor and child light-client-aware replicas. |
| `tests/consensus/pos-weighted-quorum.test.ts` | Malachite WASI reactor + `PosVerifier` run 5-validator skewed weights `[40, 25, 20, 10, 5]`. Verifies `66` power fails quorum (`66*3 = 198 <= 200`), `67` passes (`67*3 = 201 > 200`), and stateless `selectProposer` matches empirical weight distribution. |
| `tests/consensus/pos-slashing-correlated.test.ts` | Injects (a) 1 validator (5% power) double-signing $\to$ base + correlated slash, tombstoned, chain continues; (b) 4 validators totaling 34% power double-signing in adjacent epochs $\to$ incremental catch-up slashes **100%** of bonded + unbonding + redelegated stake; (c) duplicate or expired evidence rejects with `consensus:slash_evidence_invalid`. |
| `tests/consensus/pos-downtime-jail.test.ts` | Validator goes offline beyond `downtimeWindowBlocks * (1 - minSignedPerWindowBps/10000)`. Verifies deterministic 1% downtime slash, jailing, exclusion from next epoch snapshot, and successful `unjail()` only after `jailDurationEpochs`. |
| `tests/consensus/pos-epoch-handover.test.ts` | Full epoch turnover with stake changes, key rotation, and emergency handover when >10% stake is tombstoned. Verifies missing `proof.readiness` blocks activation and crash/restart mid-handover recovers cleanly. |
| `tests/consensus/focil-censorship-resistance.test.ts` | Byzantine proposer drops a valid `precheckOp`-passing tx present in honest ILs. Verifies honest validators return `Validity::Invalid`, prevote `Nil`, rotate to next proposer, and settle the tx on round 1 while filling-block gas exception works cleanly. |
| `tests/consensus/encrypted-mempool-mev.test.ts` | 100 encrypted swaps (`M=13, t=9`) + 10 malicious malformed envelopes + 3 Byzantine withholding validators. Verifies zero plaintext leakage before height $h$ settlement, deterministic execution at height $h+1$ in height $h$'s exact order, paid no-op on malformed envelopes, and `missedRevealCount` tracking on withholders. |
| `tests/consensus/pq-light-client-sync.test.ts` | Light client syncs across 10 PoS epochs using (a) raw ML-DSA-65 QCs and (b) Spec 05 STARK-aggregated QCs; verifies `chronolog-state-proof/v1` against `prevStateRoot`, rejects stale headers outside $W_{\text{ws}}$, and extracts slashing proof upon witness conflict. |
