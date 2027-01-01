# Spec 25 — ZK-Verified Auto-Research & Private-Task Benchmark Markets

Status: design & reference example (`crates/examples/benchmark/`, `examples/benchmark-demo/`). The contract checks no proof itself: it believes scores that the hub's `proofVerifier` signed. While a prize waits for its winner's key, no other score is recorded (`LOCKED`); it can be once the key is there or the time for it is over.

**What the key is worth to whoever pays.** The evaluator opens the candidate with the key, hashes that key itself and prints the hash beside the score, so it is part of what the proof covers. The verifier's statement names it (`keyCommitment`), and the contract takes a score only if it is the one that was submitted (`BAD_PROOF`). The prize is paid for a key with this very hash. So the key that is shown is the one that the score was reached with, as far as the verifier is honest.

**What is real in the example.** The evaluator (`crates/examples/evaluator`) scores a candidate that is closed with a key, on tasks that only its run sees. One such run has a Wasm-native proof of Chronolog's (its `docs/WASM_NATIVE_PROOFS.md`): `examples/benchmark-demo/proved/score.json`, made by `prove.ts` beside it. `provedScore` checks that proof with nothing of the curator's but what was handed over, and the suite takes it from there to the paid prize. The candidate is a toy, six tasks for a rule with three weights. Its 72,734 instructions took 24 seconds to prove, on one thread of a busy laptop, and the proof has 1.2 MB. A real evaluation is far more work, and one that doesn't fit into the prover's memory needs shards (§5). *The construction of these proofs is Chronolog's own, and nobody outside has reviewed it.* So who pays prizes by it trusts that it hides the tasks and proves what it says.

This specification defines a **curator-operated, zero-knowledge-verified auto-research and private-task benchmark market** built strictly **on top of** Chronolog and Chronolog Ledger's existing core primitives.

Per Architectural Principle 6 (*"Examples and infrastructure lie apart: what only shows a use is in `examples/` and `crates/examples`, is never in the package, and nothing general rests on it"*), **no new kernel primitive, host import, cryptographic suite, or core package API is added** for this workload. Everything below composes Chronolog's sealed private domains, cross-domain/cross-log `shown` rows, proofs of hidden runs, and the ledger's existing contract / signed-statement / `U256`-conserving transaction kernel.

---

## 1. Architectural Separation: Core Primitives vs. Application Layer

| Layer | Where it lives | What it provides |
|---|---|---|
| **Core: Sealed Domains & Cross-Domain / Cross-Log Encryption** | Chronolog (`docs/SOVEREIGN_DOMAINS.md §6`, `docs/POST_QUANTUM_CRYPTOGRAPHY.md`, `docs/CROSS_DOMAIN.md`, `docs/SHOWN.md`) | ML-KEM-768 recipient lockboxes (`hpke-mlkem768-aes256gcm`), epoch-scoped AES-256-GCM content sealing, optional `authorTime: 'sealed'` and `author: 'pseudonym'`, sibling-domain `shown` (`of: ['self', domain]`), cross-log `shown` + asynchronous `outbox`, and Plonky3 BLAKE3 STARK `proof: ['zk', ...]`. |
| **Core: Deterministic Private Evaluation Proofs** | Chronolog (`docs/WASM_NATIVE_PROOFS.md`, `docs/WASI_PROCESS_PROOFS.md`, `docs/WASM_RULES.md`) | Proofs of hidden runs (`posix/v1`, `chronolog-wasm-rules/v2`) binding a deterministic Wasm evaluator module, a committed VFS prolly tree (`chronolog/vfs`), salted private inputs/reads (`32`-byte private salt), exact metered fuel, and deterministic stdout. |
| **Core: Value Conservation & Settlement** | Chronolog Ledger (`Spec 03`, `Spec 04`, `Spec 17`) | `U256` balances, accounts under `terms`, zero-import Wasm contracts, ML-DSA-65 signed statements (`StatementCore`), and atomic all-or-nothing transitions. |
| **Application Layer: Benchmark Market & Auto-Research Loop** | `crates/examples/benchmark/`, `examples/benchmark-demo/` | Curator-operated benchmark hub contract (`benchmark`), pure fixed-point scoring & anti-overfitting query-budget accounting (`scoring.rs`), Mode A (public artifact) & Mode B (private research IP atomic key-swap) settlement, salted WASI journal-to-statement bridge, and scientific lineage DAG records. |

---

## 2. Roles and Cross-Domain / Cross-Log Topology

A benchmark market involves four logical roles, each operating with minimum necessary disclosure over Chronolog's existing domain-privacy and cross-log boundaries:

1. **Sponsor:** Funds a bounty pool in an asset on the public (or consortium) **Ledger Domain** and specifies acceptance thresholds (`thresholdPpm`, `targetPpm`, `minImprovementPpm`, `maxFuel`, `maxQueries`, `queryFee`, `deadlineMs`). A sponsor may be an individual principal or a multi-party account under `account` (`crates/contracts/account`).
2. **Curator:** Owns the private holdout task suite in a **Sealed Private Domain** (or separate private Chronolog) with `DomainPrivacy = { content: { group: 'curator' }, authorTime: 'sealed', author: 'pseudonym', hostView: 'opaque' }`.
   - The holdout suite lives in a committed `chronolog/vfs` prolly tree whose root hash is `suiteRoot` (32 bytes).
   - The deterministic scoring harness is a pinned, float-free or canonical-NaN Wasm module (`chronolog-wasm-rules/v2`) addressed by `evaluatorRef` (32-byte CAS digest `cas:sha256-...`).
   - Only `suiteRoot`, `evaluatorRef`, `maxFuel`, and `maxMemoryBytes` are published to the Ledger Domain (directly or via a verified `shown` row from the curator's domain/log). Holdout tasks **never** leave the curator's sealed domain.
   - Optionally, the curator publishes a **well-formedness baseline proof**: a proof of a hidden run showing that a reference baseline candidate evaluates cleanly on `suiteRoot` under `evaluatorRef` within `(maxFuel, maxMemoryBytes)` and yields a valid integer `scorePpm`.
3. **Researcher / Auto-Research Agent:** Iteratively produces candidate artifacts (model weights/adapters, synthesis programs, heuristic kernels, proof scripts) and submits evaluation requests on the Ledger Domain, paying `queryFee` to the sponsor/curator and burning one unit of its per-benchmark query budget.
   - In **Mode A**, the candidate artifact is public (referenced by CAS digest `candidateRef`).
   - In **Mode B**, the candidate artifact is encrypted under a fresh 256-bit content key `K` and committed via `keyCommitment = SHA-256(K)`. To let the curator execute it inside the prover without disclosing `K` publicly, the researcher seals `(encryptedArtifactRef, K)` directly to the curator's ML-KEM-768 `wrapKey` (or posts it into a 2-party sealed cross-domain/cross-log inbox using Chronolog's `hpke-mlkem768-aes256gcm` lockbox + `outbox` delivery) *or* runs the salted prover locally over an oblivious/enclave-shared holdout witness; in either workflow, on-ledger settlement binds the bounty strictly to the hash-locked preimage `K`!
4. **Proof Verifier (`proofVerifier`):** A pinned principal (or multi-party verification committee `account` / attestation service) that checks the proof of the evaluator's run off-chain (or in a Chronolog derivation) and issues an ML-DSA-65 signed `ZkScoreStatement` (`chronolog-ledger/benchmark/zk-score/v1`) to the Ledger Domain. Because agreement sits outside ZK (per `docs/CROSS_DOMAIN.md §4`), replicas verify one ML-DSA-65 signature rather than re-running either the evaluator or the STARK prover inside the ledger reducer.

```mermaid
flowchart LR
  subgraph Private["Curator Sealed Domain (ML-KEM-768 / AES-256-GCM)"]
    VFS["Private Holdout Suite<br/>(chronolog/vfs: suiteRoot)"]
    Prover["Proof of the hidden run<br/>(wasi-proc-v3, 32B salt)"]
    VFS --> Prover
  end

  subgraph Researcher["Researcher / Auto-Research Agent"]
    Cand["Candidate Artifact<br/>Mode A: public CAS<br/>Mode B: Enc_K(artifact) + SHA256(K)"]
    Lin["Scientific Lineage DAG<br/>(ResearchLineageNode)"]
    Cand --> Lin
  end

  subgraph Ledger["Settlement Ledger Domain (crates/examples/benchmark)"]
    Hub["Benchmark Hub contract<br/>Query Budget + Mode A/B Escrow"]
    Verifier["Proof Verifier<br/>(ML-DSA-65 ZkScoreStatement)"]
  end

  Researcher -- "SubmitEval + queryFee" --> Hub
  Researcher -. "Mode B: HPKE-ML-KEM-768 sealed inbox" .-> Prover
  Prover -- "Proof of a hidden run" --> Verifier
  Verifier -- "Signed ZkScoreStatement" --> Hub
  Hub -- "Mode A: instant payout / Mode B: lock until RevealKey(K)" --> Researcher
```

---

## 3. Anti-Overfitting: Query-Budget Accounting & Holdout Rotation

Adaptive querying of a private test set leaks information over time (adaptive overfitting / Goodhart's Law). The application layer counters this with three orthogonal mechanisms:

1. **Paid evaluations (`queryFee`):** Every `SubmitEval` atomically transfers `queryFee` (in the hub's settlement asset, `U256`) directly from the submitting author to `benchmark.sponsor` (enforced via `said.want(benchmark.sponsor, config.asset, queryFee)`, which the book checks against non-owed gives).
2. **Monotonic Per-Principal Query Caps (`maxQueries`):** For each `(benchId, author)` pair, the hub maintains a state row at `b"q/" || benchId[..16] || author[..16]` holding `QueryCount { used: u32 }`. Every submission invokes `consume_query_budget(used, maxQueries)`:
   - Strictly monotonic: `used' = used + 1`.
   - Refuses with `BUDGET_EXHAUSTED` (`ask:no(8)`) once `used >= maxQueries`.
   - Combined with identity/stake-gated admission (e.g., Chronolog `from:<source>/<audience>` seat-showing joins or `account` sponsor policies), Sybil query farming is bounded.
3. **Epoch Holdout Rotation:** Curators rotate holdout suites across epochs by creating a successor benchmark with a fresh `suiteRoot` (drawn from a newer sealed VFS snapshot) and transferring unspent bounty after `deadlineMs` (`ReclaimExpired`), while preserving cross-epoch provenance via `ResearchLineageNode`.

---

## 4. Two Settlement Modes

All scores are expressed as **deterministic integer parts-per-million (`scorePpm: u64`, in `0..=1_000_000`)**. Zero floating-point values ever appear in ledger rules, contract state, or CBOR.

### 4.1 Mode A — Public Artifact, Private Holdout Tasks

1. Researcher publishes the candidate artifact to CAS (`candidateRef`) and submits `SubmitEval { subId, author, benchId, candidateRef, keyCommitment: null }`, paying `queryFee` and burning 1 query credit.
2. The curator runs `evaluatorRef` over the tasks and the candidate as a hidden run of Chronolog's (its `docs/WASI_PROCESS_PROOFS.md`): with 32 new random bytes as salt, and with the question itself as the `place` that the proof is for (`runPlace`: the ledger, the submission, the benchmark, its fuel, the tasks' and the candidate's hash, the evaluator, the key's hash). The curator proves it.
   - *Open* are the program, what it may do, how it ended, what it printed and what it took (`PROVED_RUN_OPEN`). *Closed* is the input, with the tasks and the key in it.
   - The evaluator reads nothing but its input, and prints `{ scorePpm, suiteRootHex, candidateRefHex, keyCommitmentHex }`, each hash worked out by itself. That is what ties the closed input to the question.
   - The tasks begin with 32 random bytes. Otherwise somebody could guess few and short tasks by their hash.
3. `proofVerifier` checks the proof (`provedScore` / `provedShardedScore`, on `provedRun` / `verifyProvedRuns` of `@chronolog/ledger/proofs` and `ZkProofChecker` of `@chronolog/ledger/node`) and signs the `ZkScoreStatement` (or general `ProvedRunStatement` / M-of-N checker account `recordProvedRun` in `@chronolog/ledger/kit`). A proof made for another question is refused, and so is one of a run that read a file, could start other programs, didn't end well or took too much fuel.
4. Anyone submits `RecordZkScore { subId, benchId, fuelUsed, scorePpm }` carrying the signed statement.
5. The hub contract verifies the statement, marks `sub.scored = true`, and checks:
   - No active Mode B reveal lock is held on `benchId`.
   - `qualifies_for_bounty(scorePpm, thresholdPpm, bestScorePpm, minImprovementPpm, fuelUsed, maxFuel)` holds:
     - `scorePpm <= 1_000_000` and `fuelUsed <= maxFuel`
     - `scorePpm >= thresholdPpm`
     - If a prior winner exists (`bestScorePpm > 0`), `scorePpm > bestScorePpm` and `scorePpm >= bestScorePpm + minImprovementPpm`.
6. If qualified, the hub computes `payout = milestone_payout(bountyRemaining, scorePpm, thresholdPpm, targetPpm)`:
   - If `scorePpm >= targetPpm`: `payout = bountyRemaining` (full remaining bounty).
   - Otherwise (`thresholdPpm <= scorePpm < targetPpm`): overflow-safe exact integer floor `floor(bountyRemaining * scorePpm / targetPpm)` (always `<= bountyRemaining`).
7. The hub updates `bestScorePpm`, `bestWinner`, decrements `bountyRemaining -= payout`, and atomically pays `payout` to `sub.author` in the same transaction.

### 4.2 Mode B — Private Research IP, Atomic ZK Fair Exchange

When a researcher wants to prove a private artifact beats the benchmark **before** disclosing the decryption key to the public/sponsor:

1. Researcher encrypts the artifact with a fresh 256-bit symmetric key `K` (e.g., AES-256-GCM over the artifact bundle), publishes the ciphertext CAS digest as `candidateRef`, and computes `keyCommitment = SHA-256(K)`.
2. Researcher calls `SubmitEval { subId, author, benchId, candidateRef, keyCommitment: Some(keyCommitment) }`, paying `queryFee` and burning 1 query credit.
3. The evaluator runs as a hidden run (obtaining `K` through a curator-sealed ML-KEM-768 channel or oblivious witness, checking `SHA-256(K) == keyCommitment` inside the guest, decrypting `candidateRef`, and scoring on private `suiteRoot`).
4. On `RecordZkScore`, if the submission qualifies and no lock is active, the hub **does NOT pay out yet** and **does NOT advance `bestScorePpm` yet** (preventing score-griefing by unrevealed submissions). Instead, it atomically locks:
   - `bountyRemaining -= payout`
   - `lockedBounty = payout`
   - `pendingWinner = Some(sub.author)`
   - `pendingKeyCommitment = Some(keyCommitment)`
   - `pendingScorePpm = scorePpm`
   - `pendingRevealDeadlineMs = q.at_ms + hub.revealWindowMs`
5. **Atomic Swap (`RevealKey`):** Before `pendingRevealDeadlineMs`, the winner (or any holder of `K`) submits `RevealKey { benchId, secretKey: K }`. The hub verifies `SHA-256(K) == pendingKeyCommitment` in constant time (`verify_key_commitment`), stores `revealedKey = Some(K)` in benchmark state (making `K` permanently readable by the sponsor/public on-log), promotes `bestScorePpm = pendingScorePpm` and `bestWinner = Some(pendingWinner)`, clears the lock, and atomically pays `lockedBounty` to `pendingWinner`.
6. **Timeout Forfeit (`ForfeitUnrevealed`):** If `q.at_ms >= pendingRevealDeadlineMs` without a valid reveal, anyone may call `ForfeitUnrevealed { benchId }`. The hub returns `lockedBounty` back into `bountyRemaining` and clears the pending lock, leaving `bestScorePpm` untouched.
7. **Unconditional Sponsor Reclaim (`ReclaimExpired`):** Once `q.at_ms >= deadlineMs` and `lockedBounty == 0`, anyone may call `ReclaimExpired { benchId }`, returning all `bountyRemaining` unconditionally to `benchmark.sponsor`. Because any expired Mode B lock can always be cleared via `ForfeitUnrevealed` first, the sponsor's unspent funds can never be permanently trapped.

---

## 5. Parallel Task Continuation Sharding & Recursive STARK Aggregation

Large benchmark suites (hundreds or thousands of holdout tasks) are more than one proof takes. Chronolog's deterministic WASI continuations (`docs/WASM_CONTINUATIONS.md`, `docs/CONTINUATION_CHAINS.md`) partition evaluation cleanly:

1. **Deterministic Sharding:** The suite manifest under `suiteRoot` partitions tasks into $M$ disjoint shards $(S_0, \dots, S_{M-1})$ with integer weights $(w_0, \dots, w_{M-1})$ summing to $W = \sum_i w_i > 0$. `suiteRoot` is the hash of that list (`suiteRootOf`), so whoever hands in proofs chooses neither the shards nor their weights.
2. **Parallel Salted Proving:** Each shard $i$ executes `evaluatorRef` under its own 32-byte private salt $\sigma_i$ and fuel slice $F_i$ ($\sum_i F_i \le \text{maxFuel}$), giving a proof whose printed line has the shard's own root and score $s_i \in [0, 10^6]$, so $n_i = w_i \cdot s_i$. It is made for the question with that root in place of the suite's (`shardQuestion`), and `provedShardedScore` takes one for each shard, in order.
3. **Recursive STARK Aggregation:** *(not built)* An aggregating program, itself run hidden, checks the others' proofs by `chronolog_proc.zk_verify`, so that its own proof has them in it. It (or the pinned `proofVerifier` committee) verifies all $M$ shard receipts against the single committed `suiteRoot` manifest, sums `totalFuel = sum(fuelUsed_i)`, computes the exact integer composite score:
   $$\text{scorePpm} = \left\lfloor \frac{\sum_{i=0}^{M-1} n_i}{W} \right\rfloor \in [0, 1\_000\_000]$$
   and emits a single canonical `ZkScoreStatement` for the ledger. The hub contract remains completely agnostic to shard count $M$.

---

## 6. Verifiable Scientific Lineage DAGs

Autonomous research loops generate branching trees of hypotheses, ablations, and model checkpoints. Each iteration optionally writes a canonical `ResearchLineageNode` (in a dedicated application topic or account note, referencing on-ledger `benchId`, `subId`, and `ZkScoreStatement` digest):

- Every node pins its `parentRefs` (0 for root baselines, $\ge 1$ for merges/distillations), `benchId`, `subId`, `candidateRef`, `suiteRoot`, `evaluatorRef`, `scorePpm`, `fuelUsed`, and `notesDigest` (CAS digest of code diff / prompt / training trace).
- Because `candidateRef`, `suiteRoot`, `evaluatorRef`, and `scorePpm` match the verified `ZkScoreStatement`, any third party can audit the full causal improvement trajectory without ever seeing the private holdout tasks.

---

## 7. Canonical Schemas (Ledger CBOR)

All schemas use Chronolog Ledger canonical CBOR (Spec 03 / `crates/book/src/cbor.rs`): UTF-8 text map keys sorted by byte length first, then ASCII lexicographic order; unsigned integers (`u32`, `u64`); 32-byte fixed-width `Id`s; 32-byte big-endian `Amount` (`U256`); zero floats.

### 7.1 State Keys (Hub)

| Key | Length | Value Schema |
|---|---|---|
| `b"hub"` | 3 bytes | `BenchmarkHubConfig` |
| `b"bench/" \|\| benchId[0..32]` | 38 bytes | `BenchmarkRecord` |
| `b"q/" \|\| benchId[0..16] \|\| principalId[0..16]` | 34 bytes | `QueryCount` |
| `b"sub/" \|\| subId[0..32]` | 36 bytes | `EvalSubmission` |

### 7.2 `BenchmarkHubConfig` (`b"hub"`)

```text
{
  "asset":          Id,   // 32-byte settlement resourceId
  "proofVerifier":  Id,   // 32-byte principalId authorized to sign ZkScoreStatement
  "revealWindowMs": u64   // Mode B key-reveal window in milliseconds (> 0)
}
```

### 7.3 `BenchmarkSpec` / `BenchmarkRecord` (`b"bench/" || benchId`)

```text
{
  "maxFuel":                 u64,
  "sponsor":                 Id,
  "queryFee":                Amount,
  "suiteRoot":               Id,
  "targetPpm":               u64,           // full-bounty score target (<= 1_000_000)
  "bestWinner":              Id | null,
  "deadlineMs":              u64,
  "maxQueries":              u32,
  "revealedKey":             bytes | null,  // Mode B revealed decryption key (1..=256 bytes)
  "bestScorePpm":            u64,
  "evaluatorRef":            Id,
  "lockedBounty":            Amount,
  "thresholdPpm":            u64,           // minimum qualifying score (1..=targetPpm)
  "pendingWinner":           Id | null,
  "bountyRemaining":         Amount,
  "pendingScorePpm":         u64,
  "minImprovementPpm":       u64,
  "pendingKeyCommitment":    Id | null,     // SHA-256(secretKey)
  "pendingRevealDeadlineMs": u64
}
```

### 7.4 `QueryCount` (`b"q/" || benchId[..16] || principalId[..16]`)

```text
{
  "used": u32
}
```

### 7.5 `EvalSubmission` (`b"sub/" || subId`)

```text
{
  "author":        Id,
  "scored":        bool,
  "benchId":       Id,
  "candidateRef":  Id,
  "keyCommitment": Id | null   // null => Mode A; 32-byte SHA-256(K) => Mode B
}
```

### 7.6 `ZkScoreStatement`

Signed statement with `typeId = statement_type("chronolog-ledger/benchmark/zk-score/v1")`:

```text
{
  "subId":        Id,
  "benchId":      Id,
  "fuelUsed":     u64,
  "scorePpm":     u64,
  "suiteRoot":    Id,
  "candidateRef": Id,
  "evaluatorRef": Id,
  "keyCommitment": Id | null   // hash of the key that opened the candidate for the evaluator
}
```

### 7.7 `BenchmarkWish` (Contract Input `choice!`)

The hub begins with `asset`, `proofVerifier` and `revealWindowMs` (its `First.input`, [Spec 03 §1.2](03-RESOURCES-AND-AUTHORITY.md)). What it is asked afterwards is one of:

- `{ "kind": "createBenchmark", "bounty": Amount, "benchId": Id, "maxFuel": u64, "sponsor": Id, "queryFee": Amount, "suiteRoot": Id, "targetPpm": u64, "deadlineMs": u64, "maxQueries": u32, "evaluatorRef": Id, "thresholdPpm": u64, "minImprovementPpm": u64 }`
- `{ "kind": "submitEval", "subId": Id, "author": Id, "benchId": Id, "candidateRef": Id, "keyCommitment": Id | null }`
- `{ "kind": "recordZkScore", "subId": Id, "benchId": Id, "fuelUsed": u64, "scorePpm": u64 }`
- `{ "kind": "recordVerifiedZkScore", "subId": Id, "benchId": Id, "proofRef": Id }` — trustless on-chain `wasm-native/v1` verification via Chronolog's `state.zk_verify` host word: every replica verifies the declared `HandedProof` bundle (`proofRef`) directly inside Wasm against the contract-derived `runPlace(log, domain, ScoreQuestion)` and `evaluatorRef`, requiring no `proofVerifier` signature or `ZkScoreStatement`.
- `{ "kind": "revealKey", "benchId": Id, "secretKey": bytes }`
- `{ "kind": "forfeitUnrevealed", "benchId": Id }`
- `{ "kind": "reclaimExpired", "benchId": Id }`

### 7.8 `ResearchLineageNode` (Off-Contract Lineage Record)

```text
{
  "subId":        Id,
  "benchId":      Id,
  "fuelUsed":     u64,
  "scorePpm":     u64,
  "suiteRoot":    Id,
  "parentRefs":   Id[],
  "notesDigest":  Id,
  "candidateRef": Id,
  "evaluatorRef": Id
}
```

---

## 8. Safety & Conservation Invariants

1. **Bounty Conservation:** For every benchmark, at all times:
   $$\text{bountyRemaining} + \text{lockedBounty} + \sum \text{paidOut} + \text{reclaimed} = \text{initialBounty}$$
   Enforced jointly by `milestone_payout(...) <= remaining_bounty` in `scoring.rs` and the ledger kernel's `U256` balance conservation (`nothing_is_made`).
2. **Query-Budget Monotonicity:** For every `(benchId, principal)`, `QueryCount.used` is non-decreasing and strictly `<= maxQueries`; once `used == maxQueries`, all further `SubmitEval` calls fail with `ask:no(8)`.
3. **Strict Improvement & Fuel Gating:** No submission earns bounty unless `scorePpm <= 1_000_000`, `fuelUsed <= maxFuel`, `scorePpm >= thresholdPpm`, and (if `bestScorePpm > 0`) `scorePpm > bestScorePpm` and `scorePpm >= bestScorePpm + minImprovementPpm`.
4. **Submission Replay Resistance:** Every `subId` is unique (`ALREADY_EXISTS`) and scored at most once (`sub.scored == true` refuses subsequent `RecordZkScore`).
5. **Mode B Atomic Fair Exchange:** `lockedBounty` leaves the hub if and only if `RevealKey` supplies a preimage `K` satisfying `SHA-256(K) == pendingKeyCommitment` before `pendingRevealDeadlineMs`, atomically publishing `K` in `revealedKey` and paying `pendingWinner`. Unrevealed submissions never advance `bestScorePpm` and forfeit their lock back to `bountyRemaining` once `pendingRevealDeadlineMs` passes.
6. **Unconditional Sponsor Liveness:** After `deadlineMs` (and after forfeiting any expired Mode B lock), `ReclaimExpired` returns 100% of `bountyRemaining` exclusively to `sponsor`.
7. **Post-Quantum & Tier-1 Deterministic:** ML-DSA-65 statements, ML-KEM-768 + AES-256-GCM sealed curator domains, SHA-256 commitments, BLAKE3 state trees, hash-based proofs without a trusted setup; zero classical public-key crypto, zero floats in ledger rules or CBOR.
