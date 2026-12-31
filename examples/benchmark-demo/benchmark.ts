import {
  codec, concatBytes, equalBytes, fixedBytes, fromHex, sha256, statementType, toHex, uint32be, utf8,
  type Of, type SignedStatement,
} from '@chronolog-ledger/core'
import { accountOf, newContract, signStatement, type Asking, type Contract, type IntentPlan, type LedgerId, type Party, type Signer } from '@chronolog-ledger/kit'

/**
 * Application-layer SDK for curator-operated ZK-verified auto-research and private-task benchmark
 * markets (Spec 25, `crates/examples/benchmark`).
 *
 * How a score comes out of a proof is in `run.ts`. Everything else is the ledger's: accounts with programs, signed statements, and a kernel by which nothing is made or lost.
 */
const { amount, choice, flag, id, list, nullable, raw, record, u32, u64 } = codec

/** Maximum fixed-point score in parts per million (100.0000% = 1_000_000 ppm). */
export const MAX_SCORE_PPM = 1_000_000n

/** Canonical statement type name for verified benchmark ZK scores. */
export const ZK_SCORE_STATEMENT_NAME = 'chronolog-ledger/benchmark/zk-score/v1'
export const ZK_SCORE_STATEMENT_TYPE = statementType(ZK_SCORE_STATEMENT_NAME)

/** What a hub begins with, and so what its id stands for. */
export const BenchmarkHubConfig = record({
  asset: id,
  proofVerifier: id,
  revealWindowMs: u64,
})
export type BenchmarkHubConfig = Of<typeof BenchmarkHubConfig>

export const BenchmarkRecord = record({
  maxFuel: u64,
  sponsor: id,
  queryFee: amount,
  suiteRoot: id,
  targetPpm: u64,
  bestWinner: nullable(id),
  deadlineMs: u64,
  maxQueries: u32,
  revealedKey: nullable(raw),
  bestScorePpm: u64,
  evaluatorRef: id,
  lockedBounty: amount,
  thresholdPpm: u64,
  pendingWinner: nullable(id),
  bountyRemaining: amount,
  pendingScorePpm: u64,
  minImprovementPpm: u64,
  pendingKeyCommitment: nullable(id),
  pendingRevealDeadlineMs: u64,
})
export type BenchmarkRecord = Of<typeof BenchmarkRecord>

export const QueryCount = record({ used: u32 })
export type QueryCount = Of<typeof QueryCount>

export const EvalSubmission = record({
  author: id,
  scored: flag,
  benchId: id,
  candidateRef: id,
  keyCommitment: nullable(id),
})
export type EvalSubmission = Of<typeof EvalSubmission>

export const ZkScoreStatement = record({
  subId: id,
  benchId: id,
  fuelUsed: u64,
  scorePpm: u64,
  suiteRoot: id,
  candidateRef: id,
  evaluatorRef: id,
  /** Hash of the key that opened the candidate for the evaluator. Null: that was open to all. */
  keyCommitment: nullable(id),
})
export type ZkScoreStatement = Of<typeof ZkScoreStatement>

export const BenchmarkWish = choice({
  createBenchmark: {
    bounty: amount,
    benchId: id,
    maxFuel: u64,
    sponsor: id,
    queryFee: amount,
    suiteRoot: id,
    targetPpm: u64,
    deadlineMs: u64,
    maxQueries: u32,
    evaluatorRef: id,
    thresholdPpm: u64,
    minImprovementPpm: u64,
  },
  submitEval: {
    subId: id,
    author: id,
    benchId: id,
    candidateRef: id,
    keyCommitment: nullable(id),
  },
  recordZkScore: {
    subId: id,
    benchId: id,
    fuelUsed: u64,
    scorePpm: u64,
  },
  recordVerifiedZkScore: {
    subId: id,
    benchId: id,
    proofRef: id,
  },
  revealKey: {
    benchId: id,
    secretKey: raw,
  },
  forfeitUnrevealed: {
    benchId: id,
  },
  reclaimExpired: {
    benchId: id,
  },
})
export type BenchmarkWish = Of<typeof BenchmarkWish>

/** Off-contract verifiable scientific lineage DAG node (Spec 25 §6). */
export const ResearchLineageNode = record({
  subId: id,
  benchId: id,
  fuelUsed: u64,
  scorePpm: u64,
  suiteRoot: id,
  parentRefs: list(id),
  notesDigest: id,
  candidateRef: id,
  evaluatorRef: id,
})
export type ResearchLineageNode = Of<typeof ResearchLineageNode>

/** State-key helpers matching `crates/examples/benchmark/src/lib.rs` byte-for-byte. */
export const HUB_KEY = utf8('hub')
export const benchKey = (benchId: Uint8Array): Uint8Array => concatBytes(utf8('bench/'), fixedBytes(benchId))
export const queryKey = (benchId: Uint8Array, principal: Uint8Array): Uint8Array =>
  concatBytes(utf8('q/'), fixedBytes(benchId).slice(0, 16), fixedBytes(principal).slice(0, 16))
export const subKey = (subId: Uint8Array): Uint8Array => concatBytes(utf8('sub/'), fixedBytes(subId))

/** Mode B hash commitment `SHA-256(secretKey)`. */
export const keyCommitmentOf = (secretKey: Uint8Array): Uint8Array => sha256(secretKey)

/** Signs a `ZkScoreStatement` with the hub's pinned `proofVerifier` signer(s). */
export const signZkScoreStatement = (
  ledger: LedgerId,
  statement: ZkScoreStatement,
  verifiers: readonly Signer[],
): SignedStatement => signStatement(ledger, ZK_SCORE_STATEMENT_TYPE, ZkScoreStatement, statement, verifiers)

const askHub = (
  at: Contract,
  wish: BenchmarkWish,
  more: Partial<Asking> = {},
): Asking => ({ ...at, input: BenchmarkWish.encode(wish), ...more })

/** Creates a new benchmark hub configured with settlement asset, proof verifier, and Mode B reveal window. */
export const newBenchmarkHub = (program: Uint8Array, config: BenchmarkHubConfig, by: Uint8Array): IntentPlan => ({
  asks: [newContract(program, BenchmarkHubConfig.encode(config))],
  signers: [by],
})

export interface CreateBenchmarkParams {
  readonly benchId: Uint8Array
  readonly sponsor: Party
  readonly bounty: bigint
  readonly queryFee: bigint
  readonly suiteRoot: Uint8Array
  readonly evaluatorRef: Uint8Array
  readonly maxFuel: bigint
  readonly maxQueries: number
  readonly thresholdPpm: bigint
  readonly targetPpm: bigint
  readonly minImprovementPpm: bigint
  readonly deadlineMs: bigint
}

/** Creates and funds a new private-task benchmark pool on the hub. */
export function createBenchmark(hub: Contract, config: BenchmarkHubConfig, p: CreateBenchmarkParams): IntentPlan {
  const sponsor = accountOf(p.sponsor)
  const wish: BenchmarkWish = {
    kind: 'createBenchmark',
    bounty: p.bounty,
    benchId: p.benchId,
    maxFuel: p.maxFuel,
    sponsor,
    queryFee: p.queryFee,
    suiteRoot: p.suiteRoot,
    targetPpm: p.targetPpm,
    deadlineMs: p.deadlineMs,
    maxQueries: p.maxQueries,
    evaluatorRef: p.evaluatorRef,
    thresholdPpm: p.thresholdPpm,
    minImprovementPpm: p.minImprovementPpm,
  }
  return {
    // A sponsor that is an account speaks to the hub by being asked before it
    asks: [askHub(hub, wish, { after: p.sponsor instanceof Uint8Array ? [] : [p.sponsor] })],
    gives: [{ from: { owner: p.sponsor, resourceId: config.asset }, amount: p.bounty, to: hub.at }],
  }
}

export interface SubmitEvalParams {
  readonly subId: Uint8Array
  readonly benchId: Uint8Array
  readonly author: Uint8Array
  readonly candidateRef: Uint8Array
  readonly keyCommitment: Uint8Array | null
}

/** Submits a Mode A (`keyCommitment: null`) or Mode B (`keyCommitment: SHA-256(key)`) candidate, paying `queryFee` to sponsor and consuming 1 query credit. */
export function submitEval(
  hub: Contract,
  config: BenchmarkHubConfig,
  benchmark: Pick<BenchmarkRecord, 'sponsor' | 'queryFee'>,
  p: SubmitEvalParams,
): IntentPlan {
  const wish: BenchmarkWish = {
    kind: 'submitEval',
    subId: p.subId,
    author: p.author,
    benchId: p.benchId,
    candidateRef: p.candidateRef,
    keyCommitment: p.keyCommitment,
  }
  const paysFee = benchmark.queryFee > 0n && !equalBytes(p.author, benchmark.sponsor)
  return {
    asks: [askHub(hub, wish)],
    gives: paysFee
      ? [{ from: { owner: p.author, resourceId: config.asset }, amount: benchmark.queryFee, to: benchmark.sponsor }]
      : [],
    signers: [p.author],
  }
}

export interface RecordZkScoreParams {
  readonly subId: Uint8Array
  readonly benchId: Uint8Array
  readonly scorePpm: bigint
  readonly fuelUsed: bigint
  readonly statement: SignedStatement
  /** Mode A recipient who may receive immediate payout if the score qualifies; omit/null for Mode B locking. */
  readonly payoutRecipient?: Uint8Array | null
  readonly caller: Uint8Array
}

/** Records a verified `ZkScoreStatement`; pays Mode A milestone immediately or locks Mode B bounty until key reveal. */
export function recordZkScore(hub: Contract, config: BenchmarkHubConfig, p: RecordZkScoreParams): IntentPlan {
  const wish: BenchmarkWish = {
    kind: 'recordZkScore',
    subId: p.subId,
    benchId: p.benchId,
    fuelUsed: p.fuelUsed,
    scorePpm: p.scorePpm,
  }
  const payout = p.payoutRecipient
    ? { from: [{ owner: hub.at, resourceId: config.asset }], pays: [{ of: config.asset, to: p.payoutRecipient }] }
    : {}
  return {
    asks: [askHub(hub, wish, payout)],
    statements: [p.statement],
    signers: [p.caller],
  }
}

export interface RecordVerifiedZkScoreParams {
  readonly subId: Uint8Array
  readonly benchId: Uint8Array
  /** CAS SHA-256 digest (32 bytes) of the `HandedProof` JSON bundle stored via `ledger.putContent(JSON.stringify(bundle))`. */
  readonly proofRef: Uint8Array
  /** Mode A recipient who may receive immediate payout if the score qualifies; omit/null for Mode B locking. */
  readonly payoutRecipient?: Uint8Array | null
  readonly caller: Uint8Array
}

/**
 * Trustless on-chain `wasm-native/v1` verification via Chronolog's `state.zk_verify`:
 * requires no `proofVerifier` signature — every replica verifies the declared proof bundle directly inside Wasm.
 */
export function recordVerifiedZkScore(hub: Contract, config: BenchmarkHubConfig, p: RecordVerifiedZkScoreParams): IntentPlan {
  const wish: BenchmarkWish = {
    kind: 'recordVerifiedZkScore',
    subId: p.subId,
    benchId: p.benchId,
    proofRef: p.proofRef,
  }
  const payout = p.payoutRecipient
    ? { from: [{ owner: hub.at, resourceId: config.asset }], pays: [{ of: config.asset, to: p.payoutRecipient }] }
    : {}
  return {
    asks: [askHub(hub, wish, { ...payout, content: [p.proofRef] })],
    signers: [p.caller],
  }
}

/** Mode B atomic fair exchange: reveals decryption key matching `pendingKeyCommitment` before deadline, paying `lockedBounty` to `winner`. */
export function revealBenchmarkKey(
  hub: Contract,
  config: BenchmarkHubConfig,
  p: { readonly benchId: Uint8Array; readonly secretKey: Uint8Array; readonly winner: Uint8Array; readonly caller: Uint8Array },
): IntentPlan {
  return {
    asks: [
      askHub(
        hub,
        { kind: 'revealKey', benchId: p.benchId, secretKey: p.secretKey },
        { from: [{ owner: hub.at, resourceId: config.asset }], pays: [{ of: config.asset, to: p.winner }] },
      ),
    ],
    signers: [p.caller],
  }
}

/** Returns an unrevealed Mode B lock back into `bountyRemaining` once `pendingRevealDeadlineMs` has passed. */
export function forfeitUnrevealed(
  hub: Contract,
  p: { readonly benchId: Uint8Array; readonly caller: Uint8Array },
): IntentPlan {
  return {
    asks: [askHub(hub, { kind: 'forfeitUnrevealed', benchId: p.benchId })],
    signers: [p.caller],
  }
}

/** Unconditionally returns `bountyRemaining` to `sponsor` once `deadlineMs` has elapsed and no Mode B lock is active. */
export function reclaimExpiredBenchmark(
  hub: Contract,
  config: BenchmarkHubConfig,
  p: { readonly benchId: Uint8Array; readonly sponsor: Uint8Array; readonly caller: Uint8Array },
): IntentPlan {
  return {
    asks: [
      askHub(
        hub,
        { kind: 'reclaimExpired', benchId: p.benchId },
        { from: [{ owner: hub.at, resourceId: config.asset }], pays: [{ of: config.asset, to: p.sponsor }] },
      ),
    ],
    signers: [p.caller],
  }
}
