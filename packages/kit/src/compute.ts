import {
  codec, concatBytes, prefixedHash, sha256, statementType, utf8,
  type Of, type SignedStatement,
} from '@chronolog-ledger/core'
import { accountOf } from './accounts.js'
import { signStatement, type Asking, type IntentPlan, type LedgerId, type Party, type Signer, type Thing } from './intent.js'

/**
 * 3-Tier Verified Compute Market (`crates/contracts/compute`, Spec 23).
 *
 * Practical, post-quantum compute settlement combining:
 * - Tier 1: Small deterministic verifiers / reward models / tool runs proven with Chronolog `wasi-proc-v3`
 *   RISC Zero STARK receipts (`chronolog-ledger/compute/zk-receipt/v1`).
 * - Tier 2: Frontier LLM inference inside off-the-shelf confidential enclaves (`nvidia-nvat`, `dstack`, `near-ai`,
 *   `tinfoil`, `chutes`) bridged across a strict PQ boundary (`chronolog-ledger/compute/tee-attestation/v1`).
 * - Tier 3: Optimistic collateral-bonded inference with open-weight activation/logit commitments (Prime Intellect
 *   `TOPLOC`, Ambient `PoL`, Hyperbolic `PoSP` sampling) and black-box statistical fingerprinting (`MET`,
 *   `single-token`, `logprob-drift`, `agent-prov`) backed by on-log provider reputation and slashing.
 */
const { amount, choice, flag, id, nullable, oneOf, raw, record, sized, u32, u64 } = codec

export const MARKET_KEY = utf8('market')
export const providerKey = (providerId: Uint8Array): Uint8Array => concatBytes(utf8('prov/'), providerId)
export const jobKey = (jobId: Uint8Array): Uint8Array => concatBytes(utf8('job/'), jobId)

export const ZK_RECEIPT_TYPE_NAME = 'chronolog-ledger/compute/zk-receipt/v1'
export const TEE_ATTESTATION_TYPE_NAME = 'chronolog-ledger/compute/tee-attestation/v1'
export const DISPUTE_VERDICT_TYPE_NAME = 'chronolog-ledger/compute/dispute-verdict/v1'
export const FINGERPRINT_AUDIT_TYPE_NAME = 'chronolog-ledger/compute/fingerprint-audit/v1'

export const ZK_RECEIPT_STATEMENT_TYPE = statementType(ZK_RECEIPT_TYPE_NAME)
export const TEE_ATTESTATION_STATEMENT_TYPE = statementType(TEE_ATTESTATION_TYPE_NAME)
export const DISPUTE_VERDICT_STATEMENT_TYPE = statementType(DISPUTE_VERDICT_TYPE_NAME)
export const FINGERPRINT_AUDIT_STATEMENT_TYPE = statementType(FINGERPRINT_AUDIT_TYPE_NAME)

export const JOB_STATUS_OPEN = 0
export const JOB_STATUS_DELIVERED_PENDING = 1
export const JOB_STATUS_CHALLENGED = 2

export const COMPUTE_ERRORS: Readonly<Record<number, string>> = {
  1: 'compute:not_named',
  2: 'compute:malformed',
  3: 'compute:not_authorized',
  4: 'compute:not_found',
  5: 'compute:already_exists',
  6: 'compute:insufficient_bond',
  7: 'compute:wrong_state',
  8: 'compute:too_early',
  9: 'compute:too_late',
  10: 'compute:billing_invalid',
}

/** Off-the-shelf verified compute stacks supported by PQ attestation bridge adapters (Spec 23 §6). */
export const PROVIDER_STACKS = ['dstack', 'nvidia-nvat', 'near-ai', 'tinfoil', 'chutes', 'risc0-wasi'] as const
export const ProviderStack = oneOf(...PROVIDER_STACKS)
export type ProviderStack = Of<typeof ProviderStack>

/** Practical open-weight optimistic verification commitment profiles for Tier 3 (Spec 23 §6.2). */
export const OPTIMISTIC_PROFILES = ['toploc', 'proof-of-logits', 'proof-of-sampling'] as const
export const OptimisticProfile = oneOf(...OPTIMISTIC_PROFILES)
export type OptimisticProfile = Of<typeof OptimisticProfile>

/** Established statistical fingerprinting methods for closed frontier models & black-box APIs (Spec 23 §6.3). */
export const FINGERPRINT_METHODS = ['met', 'single-token', 'logprob-drift', 'agent-prov'] as const
export const FingerprintMethod = oneOf(...FINGERPRINT_METHODS)
export type FingerprintMethod = Of<typeof FingerprintMethod>

export const ComputeMarketConfig = record({
  asset: id,
  arbitrator: id,
  challengeMs: u64,
  bondMultiplierBps: u64,
  challengerBps: u64,
  maxFingerprintFails: u64,
})
export type ComputeMarketConfig = Of<typeof ComputeMarketConfig>

export const ComputeProvider = record({
  owner: id,
  bond: amount,
  lockedBond: amount,
  active: flag,
  completedJobs: u64,
  totalTokensServed: u64,
  slaMisses: u64,
  slashes: u64,
  fingerprintPasses: u64,
  fingerprintFails: u64,
  registeredMs: u64,
})
export type ComputeProvider = Of<typeof ComputeProvider>

export const ComputeJob = record({
  buyer: id,
  provider: id,
  tier: u32,
  modelDigest: id,
  promptCommitment: id,
  maxTokens: u64,
  pricePer1k: amount,
  escrow: amount,
  bondLocked: amount,
  createdMs: u64,
  deadlineMs: u64,
  slaMs: u64,
  penaltyBps: u64,
  status: u32,
  deliveredMs: u64,
  tokensUsed: u64,
  outputCommitment: nullable(id),
  challenger: nullable(id),
  challengeBond: amount,
})
export type ComputeJob = Of<typeof ComputeJob>

export const ZkComputeReceipt = record({
  jobId: id,
  modelDigest: id,
  promptCommitment: id,
  outputCommitment: id,
  tokensUsed: u64,
  journalDigest: id,
})
export type ZkComputeReceipt = Of<typeof ZkComputeReceipt>

export const TeeComputeAttestation = record({
  jobId: id,
  seed: u64,
  tokensUsed: u64,
  modelDigest: id,
  providerStack: ProviderStack,
  outputCommitment: id,
  promptCommitment: id,
  enclaveMeasurement: id,
})
export type TeeComputeAttestation = Of<typeof TeeComputeAttestation>

export const ComputeDisputeVerdict = record({
  jobId: id,
  evidenceDigest: id,
  providerCheated: flag,
})
export type ComputeDisputeVerdict = Of<typeof ComputeDisputeVerdict>

/**
 * Statistical fingerprint audit payload (`chronolog-ledger/compute/fingerprint-audit/v1`).
 * Uses strictly integer parts-per-million (`scorePpm`, `thresholdPpm`) — zero floats in CBOR.
 */
export const FingerprintAudit = record({
  provider: id,
  modelDigest: id,
  method: FingerprintMethod,
  sampleCount: u64,
  scorePpm: u64,
  thresholdPpm: u64,
  passed: flag,
  evidenceDigest: id,
})
export type FingerprintAudit = Of<typeof FingerprintAudit>

export const PromptCommitment = record({
  modelDigest: id,
  promptHash: id,
  salt: id,
  commitment: id,
})
export type PromptCommitment = Of<typeof PromptCommitment>

/** ML-KEM-768 encrypted prompt transport envelope for confidential inference (Spec 23 §5). */
export const PromptEnvelope = record({
  jobId: id,
  kemAlg: oneOf('ml-kem-768'),
  aeadAlg: oneOf('aes-256-gcm', 'chacha20-poly1305'),
  kemCiphertext: raw,
  nonce: sized(12),
  ciphertext: raw,
  promptCommitment: id,
})
export type PromptEnvelope = Of<typeof PromptEnvelope>

export const ComputeWish = choice({
  begin: {
    asset: id,
    arbitrator: id,
    challengeMs: u64,
    bondMultiplierBps: u64,
    challengerBps: u64,
    maxFingerprintFails: u64,
  },
  registerProvider: {
    provider: id,
    bondDeposit: amount,
  },
  withdrawBond: {
    provider: id,
    amount,
  },
  openJob: {
    buyer: id,
    jobId: id,
    provider: id,
    tier: u32,
    modelDigest: id,
    promptCommitment: id,
    maxTokens: u64,
    pricePer1k: amount,
    escrow: amount,
    deadlineMs: u64,
    slaMs: u64,
    penaltyBps: u64,
  },
  settleTier1: {
    jobId: id,
    tokensUsed: u64,
    outputCommitment: id,
  },
  deliver: {
    jobId: id,
    tokensUsed: u64,
    outputCommitment: id,
  },
  finalize: {
    jobId: id,
  },
  challenge: {
    jobId: id,
    challenger: id,
    challengeBond: amount,
  },
  resolveDispute: {
    jobId: id,
    providerCheated: flag,
  },
  refundExpired: {
    jobId: id,
  },
  recordFingerprintAudit: {
    provider: id,
    passed: flag,
  },
})
export type ComputeWish = Of<typeof ComputeWish>

/* ---- Private & optimistic verification commitments ---- */

/** Builds a salted private commitment over `(modelDigest, sha256(promptBytes), salt)`. */
export function commitPrompt(modelDigest: Uint8Array, promptBytes: Uint8Array, salt: Uint8Array): PromptCommitment {
  const promptHash = sha256(promptBytes)
  const commitment = prefixedHash('chronolog-ledger/compute/prompt-commit/v1', modelDigest, promptHash, salt)
  return { modelDigest, promptHash, salt, commitment }
}

/** Builds a salted commitment over a job's output bytes. */
export function commitOutput(jobId: Uint8Array, outputBytes: Uint8Array, salt: Uint8Array): Uint8Array {
  return prefixedHash('chronolog-ledger/compute/output-commit/v1', jobId, sha256(outputBytes), salt)
}

/**
 * Binds an optimistic open-weight verification artifact (Prime Intellect `TOPLOC` polynomial proof,
 * Ambient `proof-of-logits` logit fingerprint, or `proof-of-sampling` seed trace) together with output bytes
 * into a single 32-byte `outputCommitment` checked on Tier 3 challenge.
 */
export function commitOptimisticOutput(params: {
  readonly profile: OptimisticProfile
  readonly jobId: Uint8Array
  readonly outputBytes: Uint8Array
  readonly proofBytes: Uint8Array
  readonly salt: Uint8Array
}): Uint8Array {
  return prefixedHash(
    'chronolog-ledger/compute/optimistic-output/v1',
    utf8(params.profile),
    params.jobId,
    sha256(params.outputBytes),
    sha256(params.proofBytes),
    params.salt,
  )
}

/* ---- Deterministic billing, SLA, slashing & reputation math (mirrors `crates/contracts/compute_sla`) ---- */

export function billTokens(
  tokensUsed: bigint,
  maxTokens: bigint,
  pricePer1k: bigint,
  escrow: bigint,
): { readonly providerPay: bigint; readonly buyerRefund: bigint } | null {
  if (tokensUsed < 0n || maxTokens < 0n || pricePer1k < 0n || escrow < 0n || tokensUsed > maxTokens) return null
  const raw = tokensUsed * pricePer1k
  const cost = raw === 0n ? 0n : (raw - 1n) / 1_000n + 1n
  if (cost > escrow) return null
  return { providerPay: cost, buyerRefund: escrow - cost }
}

export function applyLatencySla(
  providerPay: bigint,
  buyerRefund: bigint,
  elapsedMs: bigint,
  slaMs: bigint,
  penaltyBps: bigint,
): { readonly providerPay: bigint; readonly buyerRefund: bigint } {
  if (elapsedMs <= slaMs || penaltyBps <= 0n || providerPay <= 0n) return { providerPay, buyerRefund }
  const clamped = penaltyBps > 10_000n ? 10_000n : penaltyBps
  const penalty = (providerPay * clamped) / 10_000n
  return { providerPay: providerPay - penalty, buyerRefund: buyerRefund + penalty }
}

export function bondRequired(escrow: bigint, bondMultiplierBps: bigint): bigint {
  if (escrow <= 0n || bondMultiplierBps <= 0n) return 0n
  const raw = escrow * bondMultiplierBps
  return (raw - 1n) / 10_000n + 1n
}

export function slashSplit(
  bondLocked: bigint,
  escrow: bigint,
  challengerBps: bigint,
): { readonly buyerPayout: bigint; readonly challengerReward: bigint; readonly providerRemainder: bigint } {
  const clamped = challengerBps > 10_000n ? 10_000n : challengerBps < 0n ? 0n : challengerBps
  const challengerReward = (bondLocked * clamped) / 10_000n
  const buyerComp = bondLocked - challengerReward
  return { buyerPayout: escrow + buyerComp, challengerReward, providerRemainder: 0n }
}

/** Pure integer provider reputation score (`0n..=10_000n` bps), matching `compute_sla::reputation_bps`. */
export function reputationBps(
  p: Pick<ComputeProvider, 'completedJobs' | 'slaMisses' | 'slashes' | 'fingerprintPasses' | 'fingerprintFails'>,
): bigint {
  const trials = p.completedJobs + p.fingerprintPasses + p.fingerprintFails
  const onTime = p.completedJobs > p.slaMisses ? p.completedJobs - p.slaMisses : 0n
  const base = trials === 0n ? 5_000n : ((onTime + p.fingerprintPasses) * 10_000n) / trials
  const penalty = p.slashes * 2_500n + p.fingerprintFails * 2_000n
  return base > penalty ? (base - penalty > 10_000n ? 10_000n : base - penalty) : 0n
}

/** Effective Tier 3 collateral multiplier in bps after misconduct ratchets, matching `compute_sla::effective_bond_bps`. */
export function effectiveBondBps(
  baseBondBps: bigint,
  p: Pick<ComputeProvider, 'slashes' | 'fingerprintFails'>,
): bigint {
  return baseBondBps + p.slashes * 5_000n + p.fingerprintFails * 2_500n
}

/** Evaluates a provider against an autonomous agent's routing policy (age, free bond, reputation, clean audit record). */
export function meetsProviderPolicy(
  p: ComputeProvider,
  nowMs: bigint,
  policy: {
    readonly minReputationBps?: bigint
    readonly minAgeMs?: bigint
    readonly minFreeBond?: bigint
    readonly maxSlashes?: bigint
    readonly maxFingerprintFails?: bigint
  },
): boolean {
  if (!p.active) return false
  const age = nowMs >= p.registeredMs ? nowMs - p.registeredMs : 0n
  const freeBond = p.bond >= p.lockedBond ? p.bond - p.lockedBond : 0n
  if (policy.minReputationBps !== undefined && reputationBps(p) < policy.minReputationBps) return false
  if (policy.minAgeMs !== undefined && age < policy.minAgeMs) return false
  if (policy.minFreeBond !== undefined && freeBond < policy.minFreeBond) return false
  if (policy.maxSlashes !== undefined && p.slashes > policy.maxSlashes) return false
  if (policy.maxFingerprintFails !== undefined && p.fingerprintFails > policy.maxFingerprintFails) return false
  return true
}

/* ---- Off-the-shelf PQ attestation & statistical fingerprint adapters (Spec 23 §6) ---- */

/**
 * Tier 1 adapter: binds a Chronolog `chronolog-wasi-process-run/v3` RISC Zero STARK journal
 * into a `ZkComputeReceipt` payload for small deterministic verifiers / reward models / tool runs.
 */
export function fromWasiProcessJournal(params: {
  readonly jobId: Uint8Array
  readonly modelDigest: Uint8Array
  readonly promptCommitment: Uint8Array
  readonly outputCommitment: Uint8Array
  readonly tokensUsed: bigint
  readonly journalJsonBytes: Uint8Array
}): ZkComputeReceipt {
  return {
    jobId: params.jobId,
    modelDigest: params.modelDigest,
    promptCommitment: params.promptCommitment,
    outputCommitment: params.outputCommitment,
    tokensUsed: params.tokensUsed,
    journalDigest: sha256(params.journalJsonBytes),
  }
}

/**
 * Tier 2 adapter for Phala `dstack` (`dstack-verifier`): binds Docker Compose digest,
 * Intel TDX quote digest, and GPU evidence digest into one reproducible enclave measurement.
 */
export function fromDstackQuote(params: {
  readonly jobId: Uint8Array
  readonly appComposeDigest: Uint8Array
  readonly tdxQuoteDigest: Uint8Array
  readonly gpuEvidenceDigest: Uint8Array
  readonly modelDigest: Uint8Array
  readonly promptCommitment: Uint8Array
  readonly outputCommitment: Uint8Array
  readonly tokensUsed: bigint
  readonly seed: bigint
}): TeeComputeAttestation {
  return {
    jobId: params.jobId,
    seed: params.seed,
    tokensUsed: params.tokensUsed,
    modelDigest: params.modelDigest,
    providerStack: 'dstack',
    outputCommitment: params.outputCommitment,
    promptCommitment: params.promptCommitment,
    enclaveMeasurement: prefixedHash(
      'chronolog-ledger/compute/dstack-measurement/v1',
      params.appComposeDigest,
      params.tdxQuoteDigest,
      params.gpuEvidenceDigest,
    ),
  }
}

/**
 * Tier 2 adapter for NVIDIA Confidential Computing (`nv-attestation-sdk` / `NVAT` + CoCo/Trustee):
 * binds CPU TEE measurement (TDX / SEV-SNP), GPU RIM digest (H100/H200/B200), and container image digest.
 */
export function fromNvidiaNvatBundle(params: {
  readonly jobId: Uint8Array
  readonly cpuTeeMeasurement: Uint8Array
  readonly gpuRimDigest: Uint8Array
  readonly containerImageDigest: Uint8Array
  readonly modelDigest: Uint8Array
  readonly promptCommitment: Uint8Array
  readonly outputCommitment: Uint8Array
  readonly tokensUsed: bigint
  readonly seed: bigint
}): TeeComputeAttestation {
  return {
    jobId: params.jobId,
    seed: params.seed,
    tokensUsed: params.tokensUsed,
    modelDigest: params.modelDigest,
    providerStack: 'nvidia-nvat',
    outputCommitment: params.outputCommitment,
    promptCommitment: params.promptCommitment,
    enclaveMeasurement: prefixedHash(
      'chronolog-ledger/compute/nvidia-nvat-measurement/v1',
      params.cpuTeeMeasurement,
      params.gpuRimDigest,
      params.containerImageDigest,
    ),
  }
}

/**
 * Tier 2 adapter for turnkey attested inference providers (`near-ai`, `tinfoil`, `chutes`):
 * binds the provider's verified per-request attestation / RA-TLS certificate digest into a PQ statement payload.
 */
export function fromTurnkeyAttestation(params: {
  readonly stack: 'near-ai' | 'tinfoil' | 'chutes'
  readonly jobId: Uint8Array
  readonly providerCertificateDigest: Uint8Array
  readonly modelDigest: Uint8Array
  readonly promptCommitment: Uint8Array
  readonly outputCommitment: Uint8Array
  readonly tokensUsed: bigint
  readonly seed: bigint
}): TeeComputeAttestation {
  return {
    jobId: params.jobId,
    seed: params.seed,
    tokensUsed: params.tokensUsed,
    modelDigest: params.modelDigest,
    providerStack: params.stack,
    outputCommitment: params.outputCommitment,
    promptCommitment: params.promptCommitment,
    enclaveMeasurement: prefixedHash(
      'chronolog-ledger/compute/turnkey-measurement/v1',
      utf8(params.stack),
      params.providerCertificateDigest,
    ),
  }
}

/**
 * Builds and evaluates a statistical fingerprint audit (`met`, `single-token`, `logprob-drift`, `agent-prov`)
 * using strictly integer parts-per-million divergence scores (`scorePpm <= thresholdPpm`).
 */
export function buildFingerprintAudit(params: {
  readonly provider: Uint8Array
  readonly modelDigest: Uint8Array
  readonly method: FingerprintMethod
  readonly sampleCount: bigint
  readonly scorePpm: bigint
  readonly thresholdPpm: bigint
  readonly probeTranscriptBytes: Uint8Array
}): FingerprintAudit {
  if (params.sampleCount <= 0n) throw new RangeError('fingerprint: sampleCount must be positive')
  return {
    provider: params.provider,
    modelDigest: params.modelDigest,
    method: params.method,
    sampleCount: params.sampleCount,
    scorePpm: params.scorePpm,
    thresholdPpm: params.thresholdPpm,
    passed: params.scorePpm <= params.thresholdPpm,
    evidenceDigest: prefixedHash(
      'chronolog-ledger/compute/fingerprint-evidence/v1',
      utf8(params.method),
      params.modelDigest,
      sha256(params.probeTranscriptBytes),
    ),
  }
}

/** Converts a failed `FingerprintAudit` into a Tier 3 `ComputeDisputeVerdict` to slash a dishonest frontier reseller. */
export function verdictFromFingerprintAudit(jobId: Uint8Array, audit: FingerprintAudit): ComputeDisputeVerdict {
  return {
    jobId,
    evidenceDigest: audit.evidenceDigest,
    providerCheated: !audit.passed,
  }
}

/** Signs a Tier 1 ZK receipt statement using ML-DSA-65. */
export const signZkComputeReceipt = (ledger: LedgerId, receipt: ZkComputeReceipt, verifier: Signer): SignedStatement =>
  signStatement(ledger, ZK_RECEIPT_STATEMENT_TYPE, ZkComputeReceipt, receipt, [verifier])

/** Signs a Tier 2 TEE attestation statement across the PQ boundary using ML-DSA-65. */
export const signTeeComputeAttestation = (ledger: LedgerId, attestation: TeeComputeAttestation, verifier: Signer): SignedStatement =>
  signStatement(ledger, TEE_ATTESTATION_STATEMENT_TYPE, TeeComputeAttestation, attestation, [verifier])

/** Signs a Tier 3 dispute adjudication verdict using ML-DSA-65. */
export const signComputeDisputeVerdict = (ledger: LedgerId, verdict: ComputeDisputeVerdict, arbitrator: Signer): SignedStatement =>
  signStatement(ledger, DISPUTE_VERDICT_STATEMENT_TYPE, ComputeDisputeVerdict, verdict, [arbitrator])

/** Signs a statistical fingerprint audit statement using ML-DSA-65. */
export const signFingerprintAudit = (ledger: LedgerId, audit: FingerprintAudit, auditor: Signer): SignedStatement =>
  signStatement(ledger, FINGERPRINT_AUDIT_STATEMENT_TYPE, FingerprintAudit, audit, [auditor])

/* ---- Transaction plan builders ---- */

const partyAuth = (party: Party): { readonly signers: readonly Uint8Array[]; readonly after: readonly Asking[] } =>
  party instanceof Uint8Array ? { signers: [party], after: [] } : { signers: [], after: [party] }

const marketAsk = (
  at: Thing | { readonly thing: null; readonly program: Uint8Array },
  wish: ComputeWish,
  more: Partial<Asking> = {},
): Asking => ({
  ...at,
  input: ComputeWish.encode(wish),
  reads: [MARKET_KEY, ...more.reads ?? []],
  ...more,
})

/** Creates a new Verified Compute Market thing. */
export const newComputeMarket = (program: Uint8Array, cfg: ComputeMarketConfig, by: Uint8Array): IntentPlan => ({
  asks: [marketAsk({ thing: null, program }, { kind: 'begin', ...cfg })],
  signers: [by],
})

/** Registers a compute provider or tops up its collateral bond. */
export function registerProvider(
  at: Thing,
  cfg: ComputeMarketConfig,
  provider: Party,
  bondDeposit: bigint,
): IntentPlan {
  const who = accountOf(provider)
  const auth = partyAuth(provider)
  const ask = marketAsk(at, { kind: 'registerProvider', provider: who, bondDeposit }, {
    reads: [MARKET_KEY, providerKey(who)],
    signers: bondDeposit === 0n ? auth.signers : [],
    after: auth.after,
  })
  return {
    asks: [ask],
    takes: bondDeposit > 0n
      ? [{ from: { owner: who, resourceId: cfg.asset }, amount: bondDeposit, to: at.thing, by: provider }]
      : [],
  }
}

/** Withdraws unlocked collateral bond back to the provider. */
export function withdrawBond(
  at: Thing,
  cfg: ComputeMarketConfig,
  provider: Party,
  amountValue: bigint,
): IntentPlan {
  const who = accountOf(provider)
  const auth = partyAuth(provider)
  return {
    asks: [marketAsk(at, { kind: 'withdrawBond', provider: who, amount: amountValue }, {
      reads: [MARKET_KEY, providerKey(who)],
      rows: [{ owner: at.thing, resourceId: cfg.asset }],
      pays: [{ of: cfg.asset, to: who }],
      signers: auth.signers,
      after: auth.after,
    })],
  }
}

/** Opens a Tier 1, Tier 2, or Tier 3 compute job and escrows the buyer's maximum budget. */
export function openComputeJob(
  at: Thing,
  cfg: ComputeMarketConfig,
  params: {
    readonly buyer: Party
    readonly jobId: Uint8Array
    readonly provider: Uint8Array
    readonly tier: 1 | 2 | 3
    readonly modelDigest: Uint8Array
    readonly promptCommitment: Uint8Array
    readonly maxTokens: bigint
    readonly pricePer1k: bigint
    readonly escrow: bigint
    readonly deadlineMs: bigint
    readonly slaMs: bigint
    readonly penaltyBps: bigint
  },
): IntentPlan {
  const buyerId = accountOf(params.buyer)
  const auth = partyAuth(params.buyer)
  const ask = marketAsk(at, {
    kind: 'openJob',
    buyer: buyerId,
    jobId: params.jobId,
    provider: params.provider,
    tier: params.tier,
    modelDigest: params.modelDigest,
    promptCommitment: params.promptCommitment,
    maxTokens: params.maxTokens,
    pricePer1k: params.pricePer1k,
    escrow: params.escrow,
    deadlineMs: params.deadlineMs,
    slaMs: params.slaMs,
    penaltyBps: params.penaltyBps,
  }, {
    reads: [MARKET_KEY, jobKey(params.jobId), providerKey(params.provider)],
    after: auth.after,
  })
  return {
    asks: [ask],
    takes: [{ from: { owner: buyerId, resourceId: cfg.asset }, amount: params.escrow, to: at.thing, by: params.buyer }],
  }
}

/** Atomically settles a Tier 1 job with a verified ZK receipt statement and updates provider reputation. */
export function settleTier1Job(
  at: Thing,
  cfg: ComputeMarketConfig,
  job: Pick<ComputeJob, 'buyer' | 'provider'>,
  params: {
    readonly jobId: Uint8Array
    readonly tokensUsed: bigint
    readonly outputCommitment: Uint8Array
    readonly receipt: SignedStatement
    readonly submitter?: Uint8Array
  },
): IntentPlan {
  return {
    asks: [marketAsk(at, {
      kind: 'settleTier1',
      jobId: params.jobId,
      tokensUsed: params.tokensUsed,
      outputCommitment: params.outputCommitment,
    }, {
      reads: [MARKET_KEY, jobKey(params.jobId), providerKey(job.provider)],
      rows: [{ owner: at.thing, resourceId: cfg.asset }],
      pays: [{ of: cfg.asset, to: job.provider }, { of: cfg.asset, to: job.buyer }],
    })],
    statements: [params.receipt],
    signers: params.submitter ? [params.submitter] : [],
  }
}

/**
 * Delivers output for a Tier 2 (TEE-attested) or Tier 3 (optimistic provider-signed) job.
 * When `tier === 2` and `cfg.challengeMs === 0n`, settles atomically and updates provider reputation in the same transaction.
 */
export function deliverJob(
  at: Thing,
  cfg: ComputeMarketConfig,
  job: Pick<ComputeJob, 'buyer' | 'provider' | 'tier'>,
  params: {
    readonly jobId: Uint8Array
    readonly tokensUsed: bigint
    readonly outputCommitment: Uint8Array
    readonly attestation?: SignedStatement
    readonly by?: Party
  },
): IntentPlan {
  const instantSettle = job.tier === 2 && cfg.challengeMs === 0n
  const signerParty = params.by ?? (job.tier === 3 ? job.provider : undefined)
  const auth = signerParty ? partyAuth(signerParty) : { signers: [], after: [] }
  return {
    asks: [marketAsk(at, {
      kind: 'deliver',
      jobId: params.jobId,
      tokensUsed: params.tokensUsed,
      outputCommitment: params.outputCommitment,
    }, {
      reads: [MARKET_KEY, jobKey(params.jobId), ...(instantSettle ? [providerKey(job.provider)] : [])],
      ...(instantSettle ? {
        rows: [{ owner: at.thing, resourceId: cfg.asset }],
        pays: [{ of: cfg.asset, to: job.provider }, { of: cfg.asset, to: job.buyer }],
      } : {}),
      signers: auth.signers,
      after: auth.after,
    })],
    statements: params.attestation ? [params.attestation] : [],
  }
}

/** Finalizes an unchallenged delivered job after `challengeMs` has elapsed and updates provider reputation. */
export function finalizeJob(
  at: Thing,
  cfg: ComputeMarketConfig,
  job: Pick<ComputeJob, 'buyer' | 'provider'>,
  jobId: Uint8Array,
  submitter?: Uint8Array,
): IntentPlan {
  return {
    asks: [marketAsk(at, { kind: 'finalize', jobId }, {
      reads: [MARKET_KEY, jobKey(jobId), providerKey(job.provider)],
      rows: [{ owner: at.thing, resourceId: cfg.asset }],
      pays: [{ of: cfg.asset, to: job.provider }, { of: cfg.asset, to: job.buyer }],
    })],
    signers: submitter ? [submitter] : [],
  }
}

/** Challenges a delivered job within its challenge window, posting `challengeBond`. */
export function challengeJob(
  at: Thing,
  cfg: ComputeMarketConfig,
  params: {
    readonly jobId: Uint8Array
    readonly challenger: Party
    readonly challengeBond: bigint
  },
): IntentPlan {
  const challengerId = accountOf(params.challenger)
  const auth = partyAuth(params.challenger)
  return {
    asks: [marketAsk(at, {
      kind: 'challenge',
      jobId: params.jobId,
      challenger: challengerId,
      challengeBond: params.challengeBond,
    }, {
      reads: [MARKET_KEY, jobKey(params.jobId)],
      after: auth.after,
    })],
    takes: [{ from: { owner: challengerId, resourceId: cfg.asset }, amount: params.challengeBond, to: at.thing, by: params.challenger }],
  }
}

/** Resolves a challenged job via arbitrator signature or a signed `chronolog-ledger/compute/dispute-verdict/v1` statement. */
export function resolveComputeDispute(
  at: Thing,
  cfg: ComputeMarketConfig,
  job: Pick<ComputeJob, 'buyer' | 'provider' | 'challenger'>,
  params: {
    readonly jobId: Uint8Array
    readonly providerCheated: boolean
    readonly verdict?: SignedStatement
    readonly by?: Uint8Array
  },
): IntentPlan {
  const pays = [
    { of: cfg.asset, to: job.buyer },
    { of: cfg.asset, to: job.provider },
    ...(job.challenger ? [{ of: cfg.asset, to: job.challenger }] : []),
  ]
  const signers = params.verdict ? (params.by ? [params.by] : []) : [params.by ?? cfg.arbitrator]
  return {
    asks: [marketAsk(at, {
      kind: 'resolveDispute',
      jobId: params.jobId,
      providerCheated: params.providerCheated,
    }, {
      reads: [MARKET_KEY, jobKey(params.jobId), providerKey(job.provider)],
      rows: [{ owner: at.thing, resourceId: cfg.asset }],
      pays,
    })],
    statements: params.verdict ? [params.verdict] : [],
    signers,
  }
}

/** Records a signed statistical fingerprint audit on a provider's on-log reputation state. */
export function recordFingerprintAudit(
  at: Thing,
  params: {
    readonly provider: Uint8Array
    readonly passed: boolean
    readonly audit: SignedStatement
    readonly submitter?: Uint8Array
  },
): IntentPlan {
  return {
    asks: [marketAsk(at, {
      kind: 'recordFingerprintAudit',
      provider: params.provider,
      passed: params.passed,
    }, {
      reads: [MARKET_KEY, providerKey(params.provider)],
    })],
    statements: [params.audit],
    signers: params.submitter ? [params.submitter] : [],
  }
}

/** Unconditionally refunds an expired open job to its buyer and unlocks any provider collateral. */
export function refundExpiredJob(
  at: Thing,
  cfg: ComputeMarketConfig,
  job: Pick<ComputeJob, 'buyer' | 'provider' | 'bondLocked'>,
  jobId: Uint8Array,
  submitter?: Uint8Array,
): IntentPlan {
  return {
    asks: [marketAsk(at, { kind: 'refundExpired', jobId }, {
      reads: [MARKET_KEY, jobKey(jobId), ...(job.bondLocked > 0n ? [providerKey(job.provider)] : [])],
      rows: [{ owner: at.thing, resourceId: cfg.asset }],
      pays: [{ of: cfg.asset, to: job.buyer }],
    })],
    signers: submitter ? [submitter] : [],
  }
}
