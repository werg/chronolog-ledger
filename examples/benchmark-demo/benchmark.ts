import {
  codec, concatBytes, equalBytes, fixedBytes, fromHex, sha256, statementType, toHex, uint32be, utf8,
  type Of, type SignedStatement,
} from '@chronolog-ledger/core'
import { accountOf, signStatement, type Asking, type IntentPlan, type LedgerId, type Party, type Signer, type Thing } from '@chronolog-ledger/kit'

/**
 * Application-layer SDK for curator-operated ZK-verified auto-research and private-task benchmark
 * markets (Spec 25, `crates/examples/benchmark`).
 *
 * Built strictly on top of Chronolog's sealed domains, salted `wasi-proc-v3` RISC Zero process
 * proofs, and Chronolog Ledger's core `Thing` / signed-statement / `U256`-conserving kernel.
 */
const { amount, choice, flag, id, list, nullable, raw, record, u32, u64 } = codec

/** Maximum fixed-point score in parts per million (100.0000% = 1_000_000 ppm). */
export const MAX_SCORE_PPM = 1_000_000n

/** Canonical statement type name for verified benchmark ZK scores. */
export const ZK_SCORE_STATEMENT_NAME = 'chronolog-ledger/benchmark/zk-score/v1'
export const ZK_SCORE_STATEMENT_TYPE = statementType(ZK_SCORE_STATEMENT_NAME)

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
  begin: { asset: id, proofVerifier: id, revealWindowMs: u64 },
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

/** Canonical bridge parameters binding a salted `chronolog-wasi-process-run/v3` receipt to a submission. */
export const SaltedWasiJournalBridge = record({
  subId: id,
  benchId: id,
  maxFuel: u64,
  suiteRoot: id,
  candidateRef: id,
  evaluatorRef: id,
  keyCommitment: nullable(id),
  maxMemoryBytes: u64,
})
export type SaltedWasiJournalBridge = Of<typeof SaltedWasiJournalBridge>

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

/**
 * Chronolog `chronolog-wasi-process-run/v3` journal format (`chronolog/docs/WASI_PROCESS_PROOFS.md`).
 * `preState`, `input`, and `reads` are salted with a 32-byte private salt hiding private holdout tasks.
 */
export interface WasiProcessRunV3Journal {
  readonly format: 'chronolog-wasi-process-run/v3'
  readonly profile: 'wasi-proc-v3'
  readonly io: 'posix/v1'
  readonly module: string
  readonly rules: 'chronolog-wasm-rules/v2'
  readonly maxMemoryBytes: number
  readonly preState: string
  readonly input: string
  readonly reads: string
  readonly postState: string
  readonly outputs: string
  readonly outcome: 'exit' | 'fuel_exhausted' | 'stack_exhausted' | 'trapped' | 'module_rejected'
  readonly exitCode: number | null
  readonly fuel: { readonly limit: number; readonly used: number }
}

/** Deterministic evaluator output committed inside `journal.outputs`. */
export interface BenchmarkEvaluatorOutput {
  readonly exitCode: number
  readonly stdout: string
  readonly stderr: string
}

/** Parsed JSON payload emitted on `stdout` by a deterministic benchmark evaluator. */
export interface EvaluatorStdoutScore {
  readonly scorePpm: number
  readonly suiteRootHex: string
  readonly candidateRefHex: string
  /** The hash of the key that the evaluator opened the candidate with, as it worked it out itself. Null if it had none. */
  readonly keyCommitmentHex: string | null
}

/** Chronolog's domain-separated WASI proof hash: `SHA-256(u32be(len(d)) || d || 0x00 || x)`. */
export function wasiDomainHash(domain: string, payload: Uint8Array): Uint8Array {
  const d = utf8(domain)
  return sha256(concatBytes(uint32be(d.length), d, Uint8Array.of(0), payload))
}

const HEX_64 = /^[0-9a-f]{64}$/u
const CAS_SHA256 = /^cas:sha256-([0-9a-f]{64})$/u

function parseHex32(hex: string, label: string): Uint8Array {
  if (!HEX_64.test(hex)) throw new TypeError(`benchmark: invalid 32-byte hex for ${label}`)
  return fromHex(hex)
}

function parseCasSha256(ref: string): Uint8Array {
  const match = CAS_SHA256.exec(ref)
  if (!match) throw new TypeError('benchmark: invalid cas:sha256 module ref')
  return fromHex(match[1]!)
}

/**
 * Verifies a Chronolog `chronolog-wasi-process-run/v3` salted receipt journal against a benchmark
 * bridge specification and converts it into a canonical `ZkScoreStatement` ready to be signed by
 * `proofVerifier`.
 *
 * When the curator optionally passes `privateReadsCheck: { salt, readsCanonicalJson }`, this also
 * confirms the salted `reads` commitment against the curator's private holdout read-set witness.
 */
export function saltedWasiJournalToZkScoreStatement(
  bridge: SaltedWasiJournalBridge,
  journal: WasiProcessRunV3Journal,
  outputCanonicalJson: string,
  privateReadsCheck?: { readonly salt: Uint8Array; readonly readsCanonicalJson: string },
): ZkScoreStatement {
  if (journal.format !== 'chronolog-wasi-process-run/v3') throw new TypeError('benchmark: unsupported journal format')
  if (journal.profile !== 'wasi-proc-v3') throw new TypeError('benchmark: unsupported WASI profile')
  if (journal.io !== 'posix/v1') throw new TypeError('benchmark: unsupported WASI io profile')
  if (journal.rules !== 'chronolog-wasm-rules/v2') throw new TypeError('benchmark: unsupported Wasm rules')
  if (journal.outcome !== 'exit' || journal.exitCode !== 0) throw new TypeError('benchmark: evaluator did not exit cleanly')

  const moduleRef = parseCasSha256(journal.module)
  if (!equalBytes(moduleRef, bridge.evaluatorRef)) throw new TypeError('benchmark: evaluator module mismatch')

  if (!Number.isSafeInteger(journal.maxMemoryBytes) || journal.maxMemoryBytes <= 0 || BigInt(journal.maxMemoryBytes) > bridge.maxMemoryBytes) {
    throw new RangeError('benchmark: maxMemoryBytes exceeds benchmark limit')
  }
  if (!Number.isSafeInteger(journal.fuel.limit) || !Number.isSafeInteger(journal.fuel.used) || journal.fuel.used < 0 || journal.fuel.limit < 0) {
    throw new RangeError('benchmark: invalid fuel meter')
  }
  const fuelUsed = BigInt(journal.fuel.used)
  if (BigInt(journal.fuel.limit) > bridge.maxFuel || fuelUsed > bridge.maxFuel) {
    throw new RangeError('benchmark: fuel exceeds benchmark maxFuel')
  }

  // Validate 32-byte salted commitments are well-formed hex
  parseHex32(journal.preState, 'preState')
  parseHex32(journal.input, 'input')
  const readsCommit = parseHex32(journal.reads, 'reads')
  parseHex32(journal.postState, 'postState')
  const outputsCommit = parseHex32(journal.outputs, 'outputs')

  if (privateReadsCheck) {
    const salt = fixedBytes(privateReadsCheck.salt, 32)
    const expectedReads = wasiDomainHash('chronolog-wasi-reads/v1', concatBytes(salt, utf8(privateReadsCheck.readsCanonicalJson)))
    if (!equalBytes(expectedReads, readsCommit)) throw new TypeError('benchmark: salted private reads commitment mismatch')
  }

  const expectedOutputs = wasiDomainHash('chronolog-wasi-outputs/v1', utf8(outputCanonicalJson))
  if (!equalBytes(expectedOutputs, outputsCommit)) throw new TypeError('benchmark: outputs digest mismatch')

  const parsedOutput = JSON.parse(outputCanonicalJson) as Partial<BenchmarkEvaluatorOutput>
  if (parsedOutput.exitCode !== 0 || typeof parsedOutput.stdout !== 'string') {
    throw new TypeError('benchmark: malformed evaluator output')
  }
  const scorePayload = JSON.parse(parsedOutput.stdout) as Partial<EvaluatorStdoutScore>
  if (typeof scorePayload.scorePpm !== 'number' || !Number.isInteger(scorePayload.scorePpm) || scorePayload.scorePpm < 0 || BigInt(scorePayload.scorePpm) > MAX_SCORE_PPM) {
    throw new RangeError('benchmark: scorePpm must be an integer in 0..=1_000_000')
  }
  if (typeof scorePayload.suiteRootHex !== 'string' || !equalBytes(parseHex32(scorePayload.suiteRootHex, 'suiteRootHex'), bridge.suiteRoot)) {
    throw new TypeError('benchmark: suiteRoot mismatch in evaluator stdout')
  }
  if (typeof scorePayload.candidateRefHex !== 'string' || !equalBytes(parseHex32(scorePayload.candidateRefHex, 'candidateRefHex'), bridge.candidateRef)) {
    throw new TypeError('benchmark: candidateRef mismatch in evaluator stdout')
  }
  const { keyCommitmentHex: openedWith } = scorePayload
  if (bridge.keyCommitment === null ? openedWith !== null : typeof openedWith !== 'string' || !equalBytes(parseHex32(openedWith, 'keyCommitmentHex'), bridge.keyCommitment)) {
    throw new TypeError('benchmark: the evaluator opened the candidate with another key')
  }

  return {
    subId: bridge.subId,
    benchId: bridge.benchId,
    fuelUsed,
    scorePpm: BigInt(scorePayload.scorePpm),
    suiteRoot: bridge.suiteRoot,
    candidateRef: bridge.candidateRef,
    evaluatorRef: bridge.evaluatorRef,
    keyCommitment: bridge.keyCommitment,
  }
}

/** Helper to construct a valid salted `chronolog-wasi-process-run/v3` journal (for curators/tests). */
export function buildSaltedWasiJournal(params: {
  readonly evaluatorRef: Uint8Array
  readonly suiteRoot: Uint8Array
  readonly candidateRef: Uint8Array
  readonly keyCommitment: Uint8Array | null
  readonly scorePpm: number
  readonly fuelLimit: number
  readonly fuelUsed: number
  readonly maxMemoryBytes: number
  readonly salt: Uint8Array
  readonly readsCanonicalJson: string
  readonly preStateCanonicalJson?: string
  readonly stdinBytes?: Uint8Array
}): { readonly journal: WasiProcessRunV3Journal; readonly outputCanonicalJson: string } {
  const salt = fixedBytes(params.salt, 32)
  const stdout = JSON.stringify({
    candidateRefHex: toHex(fixedBytes(params.candidateRef)),
    keyCommitmentHex: params.keyCommitment && toHex(fixedBytes(params.keyCommitment)),
    scorePpm: params.scorePpm,
    suiteRootHex: toHex(fixedBytes(params.suiteRoot)),
  })
  const outputCanonicalJson = JSON.stringify({ exitCode: 0, stderr: '', stdout })
  const preState = toHex(wasiDomainHash('chronolog-wasi-pre-state/v2', concatBytes(salt, utf8(params.preStateCanonicalJson ?? '{}'))))
  const input = toHex(wasiDomainHash('chronolog-wasi-input/v1', concatBytes(salt, params.stdinBytes ?? new Uint8Array())))
  const reads = toHex(wasiDomainHash('chronolog-wasi-reads/v1', concatBytes(salt, utf8(params.readsCanonicalJson))))
  const postState = toHex(wasiDomainHash('chronolog-wasi-post-state/v1', utf8('{"commands":[],"writes":[]}')))
  const outputs = toHex(wasiDomainHash('chronolog-wasi-outputs/v1', utf8(outputCanonicalJson)))
  return {
    outputCanonicalJson,
    journal: {
      format: 'chronolog-wasi-process-run/v3',
      profile: 'wasi-proc-v3',
      io: 'posix/v1',
      module: `cas:sha256-${toHex(fixedBytes(params.evaluatorRef))}`,
      rules: 'chronolog-wasm-rules/v2',
      maxMemoryBytes: params.maxMemoryBytes,
      preState,
      input,
      reads,
      postState,
      outputs,
      outcome: 'exit',
      exitCode: 0,
      fuel: { limit: params.fuelLimit, used: params.fuelUsed },
    },
  }
}

/** Signs a `ZkScoreStatement` with the hub's pinned `proofVerifier` signer(s). */
export const signZkScoreStatement = (
  ledger: LedgerId,
  statement: ZkScoreStatement,
  verifiers: readonly Signer[],
): SignedStatement => signStatement(ledger, ZK_SCORE_STATEMENT_TYPE, ZkScoreStatement, statement, verifiers)

const askHub = (
  at: Thing | { readonly thing: null; readonly program: Uint8Array },
  wish: BenchmarkWish,
  reads: readonly Uint8Array[],
  more: Partial<Asking> = {},
): Asking => ({ ...at, input: BenchmarkWish.encode(wish), reads, ...more })

/** Creates a new benchmark hub thing configured with settlement asset, proof verifier, and Mode B reveal window. */
export const newBenchmarkHub = (program: Uint8Array, config: BenchmarkHubConfig, by: Uint8Array): IntentPlan => ({
  asks: [askHub({ thing: null, program }, { kind: 'begin', ...config }, [HUB_KEY])],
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
export function createBenchmark(hub: Thing, config: BenchmarkHubConfig, p: CreateBenchmarkParams): IntentPlan {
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
    asks: [askHub(hub, wish, [HUB_KEY, benchKey(p.benchId)])],
    takes: [{ from: { owner: sponsor, resourceId: config.asset }, amount: p.bounty, to: hub.thing, by: p.sponsor }],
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
  hub: Thing,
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
    asks: [askHub(hub, wish, [HUB_KEY, benchKey(p.benchId), queryKey(p.benchId, p.author), subKey(p.subId)])],
    takes: paysFee
      ? [{ from: { owner: p.author, resourceId: config.asset }, amount: benchmark.queryFee, to: benchmark.sponsor, by: p.author }]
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
export function recordZkScore(hub: Thing, config: BenchmarkHubConfig, p: RecordZkScoreParams): IntentPlan {
  const wish: BenchmarkWish = {
    kind: 'recordZkScore',
    subId: p.subId,
    benchId: p.benchId,
    fuelUsed: p.fuelUsed,
    scorePpm: p.scorePpm,
  }
  const payout = p.payoutRecipient
    ? { rows: [{ owner: hub.thing, resourceId: config.asset }], pays: [{ of: config.asset, to: p.payoutRecipient }] }
    : {}
  return {
    asks: [askHub(hub, wish, [HUB_KEY, benchKey(p.benchId), subKey(p.subId)], payout)],
    statements: [p.statement],
    signers: [p.caller],
  }
}

/** Mode B atomic fair exchange: reveals decryption key matching `pendingKeyCommitment` before deadline, paying `lockedBounty` to `winner`. */
export function revealBenchmarkKey(
  hub: Thing,
  config: BenchmarkHubConfig,
  p: { readonly benchId: Uint8Array; readonly secretKey: Uint8Array; readonly winner: Uint8Array; readonly caller: Uint8Array },
): IntentPlan {
  return {
    asks: [
      askHub(
        hub,
        { kind: 'revealKey', benchId: p.benchId, secretKey: p.secretKey },
        [HUB_KEY, benchKey(p.benchId)],
        { rows: [{ owner: hub.thing, resourceId: config.asset }], pays: [{ of: config.asset, to: p.winner }] },
      ),
    ],
    signers: [p.caller],
  }
}

/** Returns an unrevealed Mode B lock back into `bountyRemaining` once `pendingRevealDeadlineMs` has passed. */
export function forfeitUnrevealed(
  hub: Thing,
  p: { readonly benchId: Uint8Array; readonly caller: Uint8Array },
): IntentPlan {
  return {
    asks: [askHub(hub, { kind: 'forfeitUnrevealed', benchId: p.benchId }, [HUB_KEY, benchKey(p.benchId)])],
    signers: [p.caller],
  }
}

/** Unconditionally returns `bountyRemaining` to `sponsor` once `deadlineMs` has elapsed and no Mode B lock is active. */
export function reclaimExpiredBenchmark(
  hub: Thing,
  config: BenchmarkHubConfig,
  p: { readonly benchId: Uint8Array; readonly sponsor: Uint8Array; readonly caller: Uint8Array },
): IntentPlan {
  return {
    asks: [
      askHub(
        hub,
        { kind: 'reclaimExpired', benchId: p.benchId },
        [HUB_KEY, benchKey(p.benchId)],
        { rows: [{ owner: hub.thing, resourceId: config.asset }], pays: [{ of: config.asset, to: p.sponsor }] },
      ),
    ],
    signers: [p.caller],
  }
}
