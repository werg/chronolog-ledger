import { codec, concatBytes, equalBytes, fromHex, prefixedHash, uint32be, utf8, type Of } from '@chronolog-ledger/core'
import type { LedgerId } from '@chronolog-ledger/kit'
import { provedRun, verifyProvedRuns, type HandedProof } from '@chronolog-ledger/runtime'
import { MAX_SCORE_PPM, type ZkScoreStatement } from './benchmark.js'

/**
 * From a proof to a score (Spec 25 §4). The tasks of a benchmark are private: the curator runs the evaluator over them as a hidden run of Chronolog's
 * (its docs/WASI_PROCESS_PROOFS.md) and hands over a proof. Whoever signs scores checks it here, with nothing of the curator's but that proof.
 */
const { id, nullable, record, u64 } = codec

/** What a score is asked for: a candidate that somebody handed in, and how it is to be judged. */
export const ScoreQuestion = record({
  subId: id,
  benchId: id,
  maxFuel: u64,
  suiteRoot: id,
  candidateRef: id,
  evaluatorRef: id,
  keyCommitment: nullable(id),
})
export type ScoreQuestion = Of<typeof ScoreQuestion>

/** What the proof is made for: this question, on this ledger. A proof for another one is refused, so nobody hands in the score of somebody else as their own. */
export const runPlace = ({ logId, domainId }: LedgerId, question: ScoreQuestion): Uint8Array =>
  prefixedHash('chronolog-ledger/benchmark/run/v1', logId, uint32be(utf8(domainId).length), utf8(domainId), ScoreQuestion.encode(question))

/** The memory that the example's evaluator gets, in bytes. */
export const MEMORY = 16 * 1024 * 1024

/**
 * The statement that whoever checks proofs signs (`signZkScoreStatement`), if the proof holds. It throws if not. What it goes by:
 * the run was for this question and by this evaluator (`provedRun`); it took no more fuel than the benchmark allows; and what it says it scored, for which tasks
 * and with which key, is what was asked. The input stays closed, with the tasks in it and the key of a candidate that nobody has paid for yet.
 */
export async function provedScore(ledger: LedgerId, question: ScoreQuestion, proof: HandedProof): Promise<ZkScoreStatement> {
  const { stdout, fuelUsed } = await provedRun(proof, { program: question.evaluatorRef, place: runPlace(ledger, question), maxFuel: question.maxFuel })
  const said = JSON.parse(stdout) as { readonly candidateRefHex: string; readonly keyCommitmentHex: string | null; readonly scorePpm: number; readonly suiteRootHex: string }
  if (!Number.isSafeInteger(said.scorePpm) || said.scorePpm < 0 || BigInt(said.scorePpm) > MAX_SCORE_PPM) throw new RangeError('benchmark: no score between 0 and a million')
  if (!equalBytes(fromHex(said.suiteRootHex), question.suiteRoot)) throw new Error('benchmark: it was scored on other tasks')
  if (!equalBytes(fromHex(said.candidateRefHex), question.candidateRef)) throw new Error('benchmark: another candidate was scored')
  const key = said.keyCommitmentHex === null ? null : fromHex(said.keyCommitmentHex)
  if (key === null || question.keyCommitment === null ? key !== question.keyCommitment : !equalBytes(key, question.keyCommitment)) throw new Error('benchmark: the evaluator opened the candidate with another key')
  const { maxFuel: _, ...of } = question
  return { ...of, fuelUsed, scorePpm: BigInt(said.scorePpm) }
}

/** One weighted shard of a multi-shard benchmark evaluation (Spec 25 §5). */
export interface ScoreShard {
  readonly proof: HandedProof
  readonly place: Uint8Array
  readonly weight: bigint
  readonly maxFuel?: bigint
}

/**
 * Verifies an ordered list of weighted evaluation shards via `verifyProvedRuns` (sharing one `verifiedBatches` cache
 * and enforcing aggregate `question.maxFuel`), combining integer shard scores into one canonical `ZkScoreStatement`.
 */
export async function provedShardedScore(ledger: LedgerId, question: ScoreQuestion, shards: readonly ScoreShard[]): Promise<ZkScoreStatement> {
  let totalWeight = 0n
  for (const s of shards) {
    if (s.weight <= 0n) throw new RangeError('benchmark: shard weight must be positive')
    totalWeight += s.weight
  }
  const { runs, totalFuelUsed } = await verifyProvedRuns(
    shards.map(s => ({ proof: s.proof, place: s.place, ...(s.maxFuel !== undefined ? { maxFuel: s.maxFuel } : {}) })),
    { program: question.evaluatorRef, maxTotalFuel: question.maxFuel },
  )
  let weightedSum = 0n
  for (let i = 0; i < runs.length; i++) {
    const said = JSON.parse(runs[i]!.stdout) as { readonly candidateRefHex: string; readonly keyCommitmentHex: string | null; readonly scorePpm: number; readonly suiteRootHex: string }
    if (!Number.isSafeInteger(said.scorePpm) || said.scorePpm < 0 || BigInt(said.scorePpm) > MAX_SCORE_PPM) throw new RangeError('benchmark: no score between 0 and a million')
    if (!equalBytes(fromHex(said.suiteRootHex), question.suiteRoot)) throw new Error('benchmark: shard was scored on other tasks')
    if (!equalBytes(fromHex(said.candidateRefHex), question.candidateRef)) throw new Error('benchmark: shard scored another candidate')
    const key = said.keyCommitmentHex === null ? null : fromHex(said.keyCommitmentHex)
    if (key === null || question.keyCommitment === null ? key !== question.keyCommitment : !equalBytes(key, question.keyCommitment)) throw new Error('benchmark: shard opened the candidate with another key')
    weightedSum += BigInt(said.scorePpm) * shards[i]!.weight
  }
  const { maxFuel: _, ...of } = question
  return { ...of, fuelUsed: totalFuelUsed, scorePpm: weightedSum / totalWeight }
}

/** What the example's evaluator reads (`crates/examples/evaluator`): the tasks, the candidate as it was handed in, and the key that opens it if it is closed. */
export const evaluatorInput = (tasks: Uint8Array, candidate: Uint8Array, key: Uint8Array | null = null): Uint8Array =>
  concatBytes(u32le(tasks.length), tasks, u32le(candidate.length), candidate, key ?? new Uint8Array())
const u32le = (n: number): Uint8Array => uint32be(n).reverse()
