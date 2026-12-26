# 23 — 3-Tier Verified Compute Market Protocol

This specification defines the **3-Tier Verified LLM Compute Market** on Chronolog Ledger: a practical, post-quantum, metered compute settlement protocol combining off-the-shelf verifiable inference stacks, statistical fingerprinting for closed frontier models, and certified on-log provider reputation.

- Pure `#![no_std]` settlement, slashing & reputation base: [`crates/contracts/compute_sla/src/lib.rs`](../../crates/contracts/compute_sla/src/lib.rs)
- Zero-import Wasm market contract: [`crates/contracts/compute/src/lib.rs`](../../crates/contracts/compute/src/lib.rs)
- TypeScript SDK, off-the-shelf attestation/fingerprint adapters & integration tests: [`packages/kit/src/compute.ts`](../../packages/kit/src/compute.ts), [`packages/kit/src/compute.test.ts`](../../packages/kit/src/compute.test.ts)

---

## 1. Practical 3-Tier Architecture

Verification cost must match workload economics. Spec 23 does **not** pretend to ZK-prove 70B+ parameter LLMs, nor does it reinvent hardware attestation or inference runtimes from scratch. One small, generic Wasm settlement contract (`compute.wasm`) settles all three practical tiers under a single escrow, billing, latency SLA, collateral, and reputation state machine:

| Tier | Practical Workload Class | Verification Mechanism | Settlement Statement | Finality & Collateral |
| --- | --- | --- | --- | --- |
| **Tier 1** | Small deterministic verifiers only (reward models, classifiers, embeddings, deterministic tool runs, verification harnesses) | Chronolog `wasi-proc-v3` hash-based STARK receipts (RISC Zero STARK / FRI / Binius / Plonky3 — zero trusted setup) | `chronolog-ledger/compute/zk-receipt/v1` | **Instant atomic settlement** (`SettleTier1`); zero provider bond required |
| **Tier 2** | Frontier open-weight LLM inference (70B–671B+ unmodified `vLLM` / NVIDIA NIM) | Turnkey Confidential GPU/CPU enclaves (NVIDIA CC `NVAT` + TDX/SEV-SNP, Phala `dstack`, NEAR AI Cloud, Tinfoil, Chutes) bridged across a PQ boundary (~4–8% overhead) | `chronolog-ledger/compute/tee-attestation/v1` | **Instant atomic settlement** when `challengeMs == 0`, or optional audit window `challengeMs > 0`; zero provider bond required |
| **Tier 3** | Commodity open-weight GPUs & semi-verified closed frontier API resellers | Optimistic delivery + slashable collateral bond + open-weight commitments (**TOPLOC**, **PoL**, **PoSP** random sampling) OR black-box **statistical fingerprinting** (`MET`, `single-token`, `logprob-drift`, `agent-prov`) | `chronolog-ledger/compute/dispute-verdict/v1` & `chronolog-ledger/compute/fingerprint-audit/v1` | **Delayed settlement** after `challengeMs`; locks `ceil(escrow * effectiveBondBps / 10_000)` provider collateral |

### Job State Machine

```mermaid
stateDiagram-v2
    [*] --> Open: "openJob (buyer escrows budget; Tier 3 locks effective bond)"
    Open --> Settled: "settleTier1 (Tier 1 ZK receipt + reputation update)"
    Open --> Settled: "deliver (Tier 2 TEE attestation, challengeMs == 0 + reputation)"
    Open --> DeliveredPending: "deliver (Tier 2 challengeMs > 0, or Tier 3 provider)"
    Open --> ExpiredRefunded: "refundExpired (atMs >= deadlineMs, unconditional)"
    DeliveredPending --> Settled: "finalize (atMs >= deliveredMs + challengeMs + reputation)"
    DeliveredPending --> Challenged: "challenge (challenger posts challengeBond)"
    Challenged --> Slashed: "resolveDispute (providerCheated == true -> slash + ratchet)"
    Challenged --> Settled: "resolveDispute (providerCheated == false -> pay + reputation)"
```

---

## 2. Billing, Latency SLA, Slashing & Reputation Mathematics

All settlement and reputation math is strictly integer (`u64` / `u128`), overflow-safe, zero-float, and implemented in `crates/contracts/compute_sla`.

### 2.1 Metered Token Billing (`bill_tokens`)

Given `tokens_used: u64`, `max_tokens: u64`, `price_per_1k: u128`, and `escrow: u128`:

1. Reject (`None`) if `tokens_used > max_tokens`.
2. Compute `raw = tokens_used * price_per_1k` with checked `u128` multiplication.
3. Compute overflow-safe ceiling division per 1,000 tokens:
   - `cost = 0` if `raw == 0`
   - `cost = (raw - 1) / 1_000 + 1` otherwise (exact `ceil(raw / 1_000)` without `raw + 999` overflow).
4. Reject (`None`) if `cost > escrow`.
5. Return `(provider_pay = cost, buyer_refund = escrow - cost)`.

At `openJob`, the contract enforces `bill_tokens(max_tokens, max_tokens, price_per_1k, escrow).is_some()`. Unused tokens are refunded to the buyer automatically at settlement.

### 2.2 Latency SLA Penalty (`apply_latency_sla`)

- For Tier 1 and instant Tier 2: `elapsed_ms = at_ms.saturating_sub(created_ms)`.
- For deferred Tier 2 and Tier 3: `elapsed_ms = delivered_ms.saturating_sub(created_ms)` (unaffected by `challengeMs`).
- If `elapsed_ms <= sla_ms` or `penalty_bps == 0`: return `(provider_pay, buyer_refund)` unchanged.
- Otherwise, let `bps = min(penalty_bps, 10_000)` and compute overflow-safe floor division:
  `penalty = (provider_pay / 10_000) * bps + ((provider_pay % 10_000) * bps) / 10_000`.
- Return `(provider_pay - penalty, buyer_refund + penalty)`. When `elapsed_ms > sla_ms`, the provider's `slaMisses` counter increments by 1.

### 2.3 Dynamic Collateral Bond & Misconduct Ratchet (`effective_bond_bps`, `bond_required`)

To make inference providership sticky and repeat cheating progressively unprofitable:

- `effective_bond_bps(base_bond_bps, slashes, fingerprint_fails) = base_bond_bps + 5_000 * slashes + 2_500 * fingerprint_fails` (saturating `u64`).
- `bond_required(escrow, eff_bps) = ceil(escrow * eff_bps / 10_000)`, decomposed overflow-safely as `(escrow / 10_000) * eff_bps + ceil(((escrow % 10_000) * eff_bps) / 10_000)`.
- Clean providers lock only `base_bond_bps`; each slash adds +50% escrow collateral requirement, and each failed fingerprint audit adds +25%.

### 2.4 Dispute Slashing Split (`slash_split`)

When `provider_cheated == true`:

1. `challenger_reward = floor(bond_locked * min(challenger_bps, 10_000) / 10_000)`
2. `buyer_refund_and_comp = escrow + (bond_locked - challenger_reward)`
3. `provider_remainder = 0` (full `bond_locked` forfeited; `Provider.slashes += 1`)
4. Challenger's posted `challenge_bond` is returned in full alongside `challenger_reward`.

When `provider_cheated == false`:

1. Provider's `bond_locked` is unlocked; `completedJobs` / `totalTokensServed` / `slaMisses` update.
2. Provider receives `provider_pay + challenge_bond` (forfeited by the false challenger).
3. Buyer receives any unused-token + SLA `buyer_refund`.

### 2.5 On-Log Provider Reputation (`reputation_bps`)

Each provider's state row `prov/<providerId>` stores certified integer reputation counters updated atomically on every settlement, slash, and statistical fingerprint audit:

- `completedJobs`, `totalTokensServed`, `slaMisses`, `slashes`, `fingerprintPasses`, `fingerprintFails`, `registeredMs`.
- `reputation_bps(...) -> 0..=10_000` (zero floats):
  - Brand-new provider (`trials == 0`): starts at `5_000` bps (50%), preventing instant Sybil equality with proven providers.
  - Otherwise: `trials = completedJobs + fingerprintPasses + fingerprintFails`, `onTime = completedJobs.saturating_sub(slaMisses)`, `base = floor((onTime + fingerprintPasses) * 10_000 / trials)`.
  - Sticky misconduct deductions: `score = base.saturating_sub(2_500 * slashes + 2_000 * fingerprintFails)`.
- **Auto-Suspension:** If `MarketConfig.maxFingerprintFails > 0` and `Provider.fingerprintFails >= maxFingerprintFails`, `RecordFingerprintAudit` sets `Provider.active = false`. Suspended providers cannot accept new jobs or self-reactivate via `RegisterProvider`, though they can still withdraw unlocked bond.
- **Cross-Log Portability:** Because `prov/<providerId>` is a standard Chronolog state-tree row, any autonomous agent on *any* Chronolog log can verify a provider's age (`registeredMs`), bond, slash count, and reputation via Chronolog `shown` proofs (`docs/SHOWN.md`) before routing prompts.

### 2.6 Exact Conservation Invariants

1. `bill_tokens(...) == Some((pay, refund)) ==> pay + refund == escrow`.
2. `apply_latency_sla(pay, refund, ...) == (pay', refund') ==> pay' + refund' == pay + refund == escrow`.
3. `slash_split(bond_locked, escrow, bps) == (buyer, challenger, provider) ==> buyer + challenger + provider == bond_locked + escrow`.
4. `0 <= Provider.lockedBond <= Provider.bond`, and market account balance strictly equals `sum(Provider.bond) + sum(Job.escrow) + sum(Job.challengeBond)`.
5. Any `Open` job with `atMs >= deadlineMs` can be refunded unconditionally to `buyer` via `RefundExpired`.

---

## 3. Tier 1 Alignment with Chronolog `wasi-proc-v3`

Tier 1 targets **small deterministic workloads where hash-based validity proofs are practical today** (classifiers, reward models, embeddings, deterministic tool execution, verification harnesses) using Chronolog's existing WASI process proof system (`chronolog-wasi-process-run/v3`, see `chronolog/docs/WASI_PROCESS_PROOFS.md`):

- Hash-based, transparent, post-quantum proof systems only (Chronolog's RISC Zero STARK / FRI, and compatible hash-based backends such as Binius, Plonky3, or BLAKE3 Proofs-by-Design — zero trusted setup, zero classical elliptic curves).
- The verifier checks the receipt against `chronolog-wasi-process-run/v3`, confirms `(module, input, outputs)` match `(modelDigest, promptCommitment, outputCommitment, tokensUsed)`, hashes `journalDigest = SHA-256(journalJsonBytes)`, and emits an ML-DSA-65 signed `chronolog-ledger/compute/zk-receipt/v1` statement.

---

## 4. Strict Post-Quantum Boundary (Principle 7)

Hardware TEE vendor roots (Intel TDX PCK/DCAP, AMD SEV-SNP VCEK, NVIDIA NRAS) currently use classical signatures (ECDSA / RSA). To strictly enforce **AGENTS.md Principle 7**:

1. **Zero classical cryptography ever enters `compute.wasm`, `compute_sla`, or ledger CBOR verification.**
2. An off-log or enclave-resident **PQ Attestation Verifier** (or a Chronolog RISC Zero STARK-wrapped quote verifier) verifies the off-the-shelf vendor quote chain and emits a strictly post-quantum **ML-DSA-65 signed statement** (`chronolog-ledger/compute/tee-attestation/v1`) binding `providerStack`, `enclaveMeasurement`, `modelDigest`, `promptCommitment`, `outputCommitment`, `tokensUsed`, and `seed`.
3. `compute.wasm` stays small, generic, and 100% post-quantum: it validates only kernel-checked ML-DSA-65 statements.

---

## 5. Prompt & Output Privacy

Prompts never appear in plaintext on the ledger:

1. **Salted Prompt Commitment:** `promptCommitment = SHA-256("chronolog-ledger/compute/prompt-commit/v1" || modelDigest || SHA-256(promptBytes) || salt)`.
2. **ML-KEM-768 Transport (`PromptEnvelope`):** The buyer encapsulates a symmetric key to the enclave's or provider's ML-KEM-768 public key and encrypts `(promptBytes, salt)` under `aes-256-gcm` or `chacha20-poly1305`.
3. **Salted / Optimistic Output Commitment:** Plain salted hash (`commitOutput`) or optimistic proof-bound hash (`commitOptimisticOutput` binding `TOPLOC` / `proof-of-logits` / `proof-of-sampling` artifacts alongside the output).

---

## 6. Off-the-Shelf Integration Matrix

### 6.1 Hardware TEE & Deterministic Proof Stacks (Tier 1 & Tier 2)

| Stack (`providerStack`) | Runtime / Hardware | Practical Overhead & Capabilities | Enclave / Proof Measurement | SDK Adapter |
| --- | --- | --- | --- | --- |
| **`nvidia-nvat`** | NVIDIA H100 / H200 / B200 CC + `nv-attestation-sdk` (`NVAT` / `nvattest`) + Intel TDX / AMD SEV-SNP inside Confidential Containers (`CoCo`) + `Trustee` | ~4–8% overhead running unmodified `vLLM` or NVIDIA NIM; full GPU memory encryption | `SHA-256("chronolog-ledger/compute/nvidia-nvat-measurement/v1" \|\| cpuTeeMeasurement \|\| gpuRimDigest \|\| containerImageDigest)` | `fromNvidiaNvatBundle(...)` |
| **`dstack`** | Phala `dstack` (`dstack-verifier`) on TDX + Confidential GPU | Open-source reproducible TEE runtime binding Docker Compose + OS image + CPU/GPU hardware quote into one app measurement | `SHA-256("chronolog-ledger/compute/dstack-measurement/v1" \|\| appComposeDigest \|\| tdxQuoteDigest \|\| gpuEvidenceDigest)` | `fromDstackQuote(...)` |
| **`near-ai`** | NEAR AI Cloud | Turnkey attested frontier inference emitting per-request cryptographic attestation certificates | `SHA-256("chronolog-ledger/compute/turnkey-measurement/v1" \|\| "near-ai" \|\| providerCertificateDigest)` | `fromTurnkeyAttestation({ stack: 'near-ai', ... })` |
| **`tinfoil`** | Tinfoil (`tinfoil_config.yml` + RA-TLS) | Zero-retention enclaves with reproducible container verification and RA-TLS session binding | `SHA-256("chronolog-ledger/compute/turnkey-measurement/v1" \|\| "tinfoil" \|\| providerCertificateDigest)` | `fromTurnkeyAttestation({ stack: 'tinfoil', ... })` |
| **`chutes`** | Chutes Confidential Inference | Hardware-isolated TEE inference cluster for open-weight models | `SHA-256("chronolog-ledger/compute/turnkey-measurement/v1" \|\| "chutes" \|\| providerCertificateDigest)` | `fromTurnkeyAttestation({ stack: 'chutes', ... })` |
| **`risc0-wasi`** | Chronolog `wasi-proc-v3` + RISC Zero STARK | Transparent hash-based STARK proof for small deterministic verifiers / reward models / tool runs | `SHA-256(journalJsonBytes)` (`chronolog-wasi-process-run/v3`) | `fromWasiProcessJournal(...)` |

### 6.2 Practical Open-Weight Optimistic Verification (Tier 3)

All three proven blockchain/decentralized-AI mechanisms bind directly into `ComputeJob.outputCommitment` via `commitOptimisticOutput(...)` and settle via Tier 3 challenge/slash:

| Profile (`OptimisticProfile`) | Mechanism | Overhead | What It Catches |
| --- | --- | --- | --- |
| **`toploc`** (Prime Intellect, ICML 2025, open-source) | Locality-sensitive hashing + polynomial commitment over top-k hidden activations (~258 bytes / 32 tokens) | ~1% | Silent quantization, layer pruning, model substitution, prompt tampering |
| **`proof-of-logits`** (Ambient PoL) | Lightweight logit-fingerprint spot-checking over selected token steps | ~0.1% | Model swap and output fabrication at near-zero compute cost |
| **`proof-of-sampling`** (Hyperbolic PoSP / spML) | Game-theoretic random audit sampling backed by slashable provider collateral bonds | ~1–5% amortized | Lazy/dishonest execution across arbitrary commodity GPUs |

### 6.3 Statistical Fingerprinting for Closed Frontier Models & Black-Box APIs

When reselling closed frontier APIs where neither weights nor hardware TEEs are accessible, auditors run periodic canary/fingerprint probes against bonded providers and submit integer-scored `FingerprintAudit` statements (`scorePpm`, `thresholdPpm` in parts-per-million, zero floats):

| Method (`FingerprintMethod`) | Statistical Test | Practical Role |
| --- | --- | --- |
| **`met`** | Model Equality Testing — two-sample Maximum Mean Discrepancy (MMD) over completions | Detects silent model substitution, distillation swaps, or unannounced quantization |
| **`single-token`** | "One Token Is Enough" — low-cost 1-token behavioral probes scored by Jensen-Shannon Divergence (JSD) | Ultra-cheap continuous canary monitoring per provider |
| **`logprob-drift`** | Continuous mean-logprob drift tracking when endpoints expose `logprobs` | High-sensitivity detection of backend routing changes or temperature tampering |
| **`agent-prov`** | Agentic Provenance (`AgentProv`) — MMD over structured tool-call / action distributions | Robust against system-prompt injection and hidden chain-of-thought reasoning |

Failed fingerprint audits both:
1. Update the provider's permanent on-log reputation (`RecordFingerprintAudit` -> increments `fingerprintFails`, ratchets future collateral multiplier via `effective_bond_bps`, and auto-suspends once `maxFingerprintFails` is reached), AND
2. Convert directly into a Tier 3 `ComputeDisputeVerdict` (`verdictFromFingerprintAudit`) to slash the dishonest reseller's locked bond and refund/compensate affected buyers!

---

## 7. Canonical Schemas

All records use Chronolog Ledger canonical CBOR (Spec 00 §2.3: map keys sorted by byte length ascending, then lexicographically; `Amount` encoded as 32-byte big-endian `U256`, constrained to `< 2^128` for balances).

### 7.1 State Keys

| Key | Schema | Meaning |
| --- | --- | --- |
| `b"market"` | `ComputeMarketConfig` | Market asset, arbitrator/verifier principal, challenge window, bond multiplier, challenger bounty share, fingerprint suspension threshold |
| `b"prov/" \|\| providerId` | `ProviderRecord` (`ComputeProvider`) | Provider ownership, bond, locked bond, active flag, and certified integer reputation counters |
| `b"job/" \|\| jobId` | `ComputeJob` | Active job parameters, escrow, locked bond, timing, delivery metadata, and dispute state (dropped upon terminal settlement/refund) |

### 7.2 Market, Provider & Job Records

```ts
interface ComputeMarketConfig {
  asset: Bytes32
  arbitrator: Bytes32
  challengeMs: U64
  bondMultiplierBps: U64
  challengerBps: U64         // <= 10_000
  maxFingerprintFails: U64   // 0 = no auto-suspend
}

interface ProviderRecord {   // ComputeProvider
  owner: Bytes32
  bond: U256
  lockedBond: U256
  active: boolean
  completedJobs: U64
  totalTokensServed: U64
  slaMisses: U64
  slashes: U64
  fingerprintPasses: U64
  fingerprintFails: U64
  registeredMs: U64
}

interface ComputeJob {
  buyer: Bytes32
  provider: Bytes32
  tier: 1 | 2 | 3
  modelDigest: Bytes32
  promptCommitment: Bytes32
  maxTokens: U64
  pricePer1k: U256
  escrow: U256
  bondLocked: U256
  createdMs: U64
  deadlineMs: U64
  slaMs: U64
  penaltyBps: U64            // <= 10_000
  status: 0 | 1 | 2          // 0 = open, 1 = delivered_pending, 2 = challenged
  deliveredMs: U64
  tokensUsed: U64
  outputCommitment: Bytes32 | null
  challenger: Bytes32 | null
  challengeBond: U256
}
```

### 7.3 Signed Statement Payloads (`ComputeReceipt` & Audit Family)

```ts
// Statement type: "chronolog-ledger/compute/zk-receipt/v1"
interface ZkComputeReceipt {
  jobId: Bytes32
  modelDigest: Bytes32
  promptCommitment: Bytes32
  outputCommitment: Bytes32
  tokensUsed: U64
  journalDigest: Bytes32     // SHA-256 of chronolog-wasi-process-run/v3 journal
}

// Statement type: "chronolog-ledger/compute/tee-attestation/v1"
interface TeeComputeAttestation {
  jobId: Bytes32
  seed: U64
  tokensUsed: U64
  modelDigest: Bytes32
  providerStack: 'dstack' | 'nvidia-nvat' | 'near-ai' | 'tinfoil' | 'chutes' | 'risc0-wasi'
  outputCommitment: Bytes32
  promptCommitment: Bytes32
  enclaveMeasurement: Bytes32
}

// Statement type: "chronolog-ledger/compute/dispute-verdict/v1"
interface ComputeDisputeVerdict {
  jobId: Bytes32
  evidenceDigest: Bytes32
  providerCheated: boolean
}

// Statement type: "chronolog-ledger/compute/fingerprint-audit/v1"
interface FingerprintAudit {
  provider: Bytes32
  modelDigest: Bytes32
  method: 'met' | 'single-token' | 'logprob-drift' | 'agent-prov'
  sampleCount: U64
  scorePpm: U64              // integer divergence score in parts-per-million
  thresholdPpm: U64          // maximum allowed divergence in ppm
  passed: boolean            // must equal (scorePpm <= thresholdPpm)
  evidenceDigest: Bytes32
}
```

### 7.4 Private Prompt Envelope

```ts
interface PromptCommitment {
  modelDigest: Bytes32
  promptHash: Bytes32
  salt: Bytes32
  commitment: Bytes32
}

interface PromptEnvelope {
  jobId: Bytes32
  kemAlg: 'ml-kem-768'
  aeadAlg: 'aes-256-gcm' | 'chacha20-poly1305'
  kemCiphertext: Uint8Array
  nonce: Bytes12
  ciphertext: Uint8Array
  promptCommitment: Bytes32
}
```

### 7.5 Contract Inputs (`ComputeWish`)

```ts
type ComputeWish =
  | {
      kind: 'begin'
      asset: Bytes32
      arbitrator: Bytes32
      challengeMs: U64
      bondMultiplierBps: U64
      challengerBps: U64
      maxFingerprintFails: U64
    }
  | { kind: 'registerProvider'; provider: Bytes32; bondDeposit: U256 }
  | { kind: 'withdrawBond'; provider: Bytes32; amount: U256 }
  | {
      kind: 'openJob'
      buyer: Bytes32
      jobId: Bytes32
      provider: Bytes32
      tier: 1 | 2 | 3
      modelDigest: Bytes32
      promptCommitment: Bytes32
      maxTokens: U64
      pricePer1k: U256
      escrow: U256
      deadlineMs: U64
      slaMs: U64
      penaltyBps: U64
    }
  | { kind: 'settleTier1'; jobId: Bytes32; tokensUsed: U64; outputCommitment: Bytes32 }
  | { kind: 'deliver'; jobId: Bytes32; tokensUsed: U64; outputCommitment: Bytes32 }
  | { kind: 'finalize'; jobId: Bytes32 }
  | { kind: 'challenge'; jobId: Bytes32; challenger: Bytes32; challengeBond: U256 }
  | { kind: 'resolveDispute'; jobId: Bytes32; providerCheated: boolean }
  | { kind: 'refundExpired'; jobId: Bytes32 }
  | { kind: 'recordFingerprintAudit'; provider: Bytes32; passed: boolean }
```

### 7.6 Refusal Codes

| Code | Name | Meaning |
| --- | --- | --- |
| `ask:no(1)` | `NOT_NAMED` | Required state key or market balance row omitted from `Ask.reads` / `rows` |
| `ask:no(2)` | `MALFORMED` | Invalid CBOR, out-of-range parameter, duplicate `Begin`, or overflow |
| `ask:no(3)` | `NOT_AUTHORIZED` | Missing required signer/account approval or missing/mismatched signed statement |
| `ask:no(4)` | `NOT_FOUND` | Market provider or job row does not exist (or provider inactive/suspended) |
| `ask:no(5)` | `ALREADY_EXISTS` | Job ID already active |
| `ask:no(6)` | `INSUFFICIENT_BOND` | Free provider collateral (`bond - lockedBond`) too low for withdrawal or Tier 3 effective bond lock |
| `ask:no(7)` | `WRONG_STATE` | Job tier/status or suspended provider state disallows this transition |
| `ask:no(8)` | `TOO_EARLY` | Challenge window or expiration deadline not yet elapsed |
| `ask:no(9)` | `TOO_LATE` | Job deadline or challenge window has already elapsed |
| `ask:no(10)` | `BILLING_INVALID` | `tokensUsed > maxTokens` or billed cost exceeds `escrow` |
