import { codec, concatBytes, equalBytes, fromHex, prefixedHash, uint32be, utf8, type Of } from '@chronolog-ledger/core'
import type { LedgerId } from '@chronolog-ledger/kit'
import { provedRun, verifyProvedRuns, type HandedProof } from '@chronolog-ledger/runtime'
import { MAX_SCORE_PPM, type ZkScoreStatement } from './benchmark.js'

/**
 * From a proof to a score (Spec 25 §4). The tasks of a benchmark are private: the curator runs the evaluator over them as a hidden run of Chronolog's
 * (its docs/WASI_PROCESS_PROOFS.md) and hands over a proof. Whoever signs scores checks it here, with nothing of the curator's but that proof.
 */
const { id, list, nullable, record, u64 } = codec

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
  const { maxFuel: _, ...of } = question
  return { ...of, fuelUsed, scorePpm: scoreIn(stdout, question) }
}

/** The score that the evaluator printed, if it is that of this candidate, opened with this key, on these tasks. */
function scoreIn(stdout: string, { suiteRoot, candidateRef, keyCommitment }: ScoreQuestion): bigint {
  const said = JSON.parse(stdout) as { readonly candidateRefHex: string; readonly keyCommitmentHex: string | null; readonly scorePpm: number; readonly suiteRootHex: string }
  if (!Number.isSafeInteger(said.scorePpm) || said.scorePpm < 0 || BigInt(said.scorePpm) > MAX_SCORE_PPM) throw new RangeError('benchmark: no score between 0 and a million')
  if (!equalBytes(fromHex(said.suiteRootHex), suiteRoot)) throw new Error('benchmark: it was scored on other tasks')
  if (!equalBytes(fromHex(said.candidateRefHex), candidateRef)) throw new Error('benchmark: another candidate was scored')
  const key = said.keyCommitmentHex === null ? null : fromHex(said.keyCommitmentHex)
  if (key === null || keyCommitment === null ? key !== keyCommitment : !equalBytes(key, keyCommitment)) throw new Error('benchmark: the evaluator opened the candidate with another key')
  return BigInt(said.scorePpm)
}

/** A suite in shards (Spec 25 §5): the tasks of each by their root, as the evaluator prints it, and what its score counts. A benchmark's `suiteRoot` stands for all of it. */
export const SuiteManifest = list(record({ root: id, weight: u64 }))
export type SuiteManifest = Of<typeof SuiteManifest>
export const suiteRootOf = (manifest: SuiteManifest): Uint8Array => prefixedHash('chronolog-ledger/benchmark/suite/v1', SuiteManifest.encode(manifest))
/** What the run of one shard is asked, and so what its proof is made for (`runPlace`). */
export const shardQuestion = (question: ScoreQuestion, root: Uint8Array): ScoreQuestion => ({ ...question, suiteRoot: root })

/**
 * The same of a suite in shards, with a proof for each in the order of the manifest. That and the weights are the benchmark's own: whoever hands in proofs
 * can neither leave out a shard that went badly nor give one of them twice. All runs together take no more fuel than the benchmark allows.
 */
export async function provedShardedScore(ledger: LedgerId, question: ScoreQuestion, manifest: SuiteManifest, proofs: readonly HandedProof[]): Promise<ZkScoreStatement> {
  if (!equalBytes(suiteRootOf(manifest), question.suiteRoot)) throw new Error('benchmark: another suite')
  if (proofs.length !== manifest.length) throw new Error('benchmark: one proof for each shard')
  const whole = manifest.reduce((sum, s) => sum + s.weight, 0n)
  if (whole === 0n) throw new RangeError('benchmark: nothing in this suite counts')
  const asked = manifest.map(s => shardQuestion(question, s.root))
  const { runs, totalFuelUsed } = await verifyProvedRuns(
    asked.map((of, i) => ({ proof: proofs[i]!, place: runPlace(ledger, of) })), { program: question.evaluatorRef, maxTotalFuel: question.maxFuel })
  const sum = runs.reduce((n, run, i) => n + scoreIn(run.stdout, asked[i]!) * manifest[i]!.weight, 0n)
  const { maxFuel: _, ...of } = question
  return { ...of, fuelUsed: totalFuelUsed, scorePpm: sum / whole }
}

/** What the example's evaluator reads (`crates/examples/evaluator`): the tasks, the candidate as it was handed in, and the key that opens it if it is closed. */
export const evaluatorInput = (tasks: Uint8Array, candidate: Uint8Array, key: Uint8Array | null = null): Uint8Array =>
  concatBytes(u32le(tasks.length), tasks, u32le(candidate.length), candidate, key ?? new Uint8Array())
const u32le = (n: number): Uint8Array => uint32be(n).reverse()
