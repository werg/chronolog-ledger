import { describe, expect, it } from 'vitest'
import { fromHex, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import { asset, keySigner, type IntentPlan } from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import { programRef, proveWasiRun } from '@chronolog-ledger/runtime'
import { ONE, onceNo, openLog } from '@chronolog-ledger/runtime/fixture'
import { beginning, enter, genesisOf, signed } from '@chronolog-ledger/runtime/testing'
import {
  benchKey, BenchmarkRecord, createBenchmark, keyCommitmentOf, newBenchmarkHub,
  recordVerifiedZkScore, revealBenchmarkKey, submitEval, type BenchmarkHubConfig,
} from './benchmark.js'
import { candidate, evaluator, input, question, secretKey } from './proved/question.js'
import { MEMORY, runPlace, type ScoreQuestion } from './run.js'

const benchmarkProgram = program('benchmark')
const hashOfRef = (ref: string) => fromHex(ref.slice('cas:sha256-'.length))

describe('Spec 25 on-chain trustless state.zk_verify (wasm-native/v1)', () => {
  it('verifies a real wasm-native/v1 proof directly inside Wasm on a live multi-replica ledger with zero proofVerifier signature', async () => {
    const { net, clock, a, b, all, alice, bob, ref, start } = await openLog(ONE)
    const sponsor = keySigner(alice), researcher = keySigner(bob)
    const S = sponsor.principalId, R = researcher.principalId
    const usdc = asset(ref, S, { name: 'usdc', supply: 'fixed' })
    await start(
      genesisOf({
        assets: [usdc],
        accounts: [
          { owner: S, resourceId: usdc.resourceId, amount: 10_000n },
          { owner: R, resourceId: usdc.resourceId, amount: 1_000n },
        ],
      }),
      undefined,
      {},
      undefined,
      [benchmarkProgram.bytes],
    )

    let n = 0
    const run = async (plan: IntentPlan, by = [sponsor], on = a) => {
      clock.t++
      const entry = await signed(on, { ...plan, once: { id: onceNo(++n) } }, by)
      const { factId } = await enter(on, entry, { commandId: `zk-bench-${n}`, keys: [sponsor.publicKey, researcher.publicKey] })
      await net.settle()
      const [outcome, ...others] = all.map(r => r.outcome(factId))
      expect(all.map(r => r.status(factId))).toEqual(all.map(() => 'final'))
      expect(others).toEqual(others.map(() => outcome))
      return { outcome, entry }
    }

    // proofVerifier is an unused zero key: nobody ever signs a ZkScoreStatement
    const config: BenchmarkHubConfig = { asset: usdc.resourceId, proofVerifier: new Uint8Array(32), revealWindowMs: 3_600_000n }
    const begun = await run(newBenchmarkHub(benchmarkProgram.id, config, S))
    expect(begun.outcome).toBe('accepted')
    const hub = beginning(begun.entry)

    const evalModule = evaluator()
    const evaluatorRef = await programRef(evalModule)
    const benchId = question.benchId, subId = question.subId, commit = keyCommitmentOf(secretKey)
    const scoreQuestion: ScoreQuestion = {
      subId,
      benchId,
      maxFuel: question.maxFuel,
      suiteRoot: question.suiteRoot,
      candidateRef: sha256(candidate),
      evaluatorRef,
      keyCommitment: commit,
    }

    expect((await run(createBenchmark(hub, config, {
      benchId,
      sponsor: S,
      bounty: 1_000n,
      queryFee: 10n,
      suiteRoot: scoreQuestion.suiteRoot,
      evaluatorRef,
      maxFuel: scoreQuestion.maxFuel,
      maxQueries: 5,
      thresholdPpm: 500_000n,
      targetPpm: 1_000_000n,
      minImprovementPpm: 10_000n,
      deadlineMs: BigInt(clock.t) + 86_400_000n,
    }))).outcome).toBe('accepted')

    expect((await run(submitEval(hub, config, { sponsor: S, queryFee: 10n }, {
      subId,
      benchId,
      author: R,
      candidateRef: scoreQuestion.candidateRef,
      keyCommitment: commit,
    }), [researcher], b)).outcome).toBe('accepted')

    // Produce a real wasm-native/v1 proof bound to THIS live log's `{ logId, domainId }`
    const proved = await proveWasiRun({
      module: evalModule,
      place: runPlace(ref, scoreQuestion),
      stdin: input,
      maxFuel: Number(scoreQuestion.maxFuel),
      maxMemoryBytes: MEMORY,
    })
    expect(proved.exitCode).toBe(0)
    expect(JSON.parse(proved.stdout)).toMatchObject({ scorePpm: 833_333 })

    // Store both a tampered proof and the valid proof in CAS
    const badProofRef = hashOfRef(await a.putContent(utf8(JSON.stringify({ ...proved.bundle, blobs: {} }))))
    const validProofRef = hashOfRef(await a.putContent(utf8(JSON.stringify(proved.bundle))))

    // Tampered proof is refused with BAD_PROOF (no:11) on every replica
    expect((await run(recordVerifiedZkScore(hub, config, { subId, benchId, proofRef: badProofRef, caller: R }), [researcher], a)).outcome).toBe('no:11')

    // Valid proof verifies trustlessly on-chain via state.zk_verify across all replicas with ZERO verifier signature
    expect((await run(recordVerifiedZkScore(hub, config, { subId, benchId, proofRef: validProofRef, caller: R }), [researcher], a)).outcome).toBe('accepted')

    // Verify Mode B bounty lock across all replicas (milestone_payout(1000, 833333, 500000, 1000000) = 833)
    for (const r of all) {
      const rec = BenchmarkRecord.decode((await r.state(hub.at, benchKey(benchId)))!)
      expect(rec.pendingScorePpm).toBe(833_333n)
      expect(rec.lockedBounty).toBe(833n)
      expect(rec.pendingWinner).toEqual(R)
    }

    // Mode B atomic fair exchange: researcher reveals key and receives locked bounty on all replicas
    expect((await run(revealBenchmarkKey(hub, config, { benchId, secretKey, winner: R, caller: R }), [researcher], b)).outcome).toBe('accepted')
    for (const r of all) {
      expect((await r.balances(R)).get(toHex(usdc.resourceId))).toBe(1_000n - 10n + 833n)
      const rec = BenchmarkRecord.decode((await r.state(hub.at, benchKey(benchId)))!)
      expect(rec.bestScorePpm).toBe(833_333n)
      expect(rec.revealedKey).toEqual(secretKey)
      expect(rec.lockedBounty).toBe(0n)
    }
  }, 180_000)
})
