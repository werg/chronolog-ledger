import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { equalBytes, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import { acting, group, newAccount, rules, type Contract, type LedgerId } from '@chronolog-ledger/kit'
import { program, TEST_LEDGER, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import { asAPrice } from '../../packages/kit/src/payouts.fixture.js'
import { programRef, type HandedProof } from '@chronolog-ledger/runtime'
import {
  benchKey, BenchmarkHubConfig, BenchmarkRecord, BenchmarkWish, createBenchmark, EvalSubmission,
  forfeitUnrevealed, HUB_KEY, keyCommitmentOf, newBenchmarkHub, QueryCount, queryKey, reclaimExpiredBenchmark,
  recordZkScore, ResearchLineageNode, revealBenchmarkKey, signZkScoreStatement,
  subKey, submitEval,
} from './benchmark.js'
import { evaluator, input, question, secretKey } from './proved/question.js'
import { provedScore, provedShardedScore, shardQuestion, suiteRootOf, type ScoreQuestion } from './run.js'

/** A real proof, made by `proved/prove.ts`. */
const PROOF = JSON.parse(readFileSync(new URL('proved/score.json', import.meta.url), 'utf8')) as HandedProof

type Person = ReturnType<typeof testSigner>
const [sponsor, researcherA, researcherB, verifier, stranger] = [
  'bench-sponsor', 'bench-researcher-a', 'bench-researcher-b', 'bench-verifier', 'bench-stranger',
].map(testSigner) as [Person, Person, Person, Person, Person]
const S = sponsor.principalId
const RA = researcherA.principalId
const RB = researcherB.principalId
const V = verifier.principalId
const X = stranger.principalId

const benchmarkProgram = program('benchmark')
const accountProgram = program('account')

const idOf = (label: string) => sha256(utf8(`benchmark-demo/${label}`))
const REVEAL_WINDOW_MS = 3_600_000n
const DEADLINE_OFFSET_MS = 86_400_000n

const [
  MALFORMED,
  NOT_AUTHORIZED,
  ALREADY_EXISTS,
  NOT_FOUND,
  EXPIRED,
  NOT_EXPIRED,
  BUDGET_EXHAUSTED,
  LOCKED,
  INVALID_KEY,
  BAD_PROOF,
  NOTHING_TO_RECLAIM,
] = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map(n => `no:${n}`) as [
  string, string, string, string, string, string, string, string, string, string, string,
]

function setupWorld() {
  const everyone = [sponsor, researcherA, researcherB, verifier, stranger]
  const l0 = new TestLedger(everyone)
  const usdc = l0.asset(sponsor, 'usdc')
  const ledger = new TestLedger(everyone, {
    assets: [usdc],
    accounts: [
      { owner: S, resourceId: usdc.resourceId, amount: 10_000n },
      { owner: RA, resourceId: usdc.resourceId, amount: 1_000n },
      { owner: RB, resourceId: usdc.resourceId, amount: 1_000n },
    ],
  })
  const config: BenchmarkHubConfig = {
    asset: usdc.resourceId,
    proofVerifier: V,
    revealWindowMs: REVEAL_WINDOW_MS,
  }
  const [hubId] = ledger.apply(newBenchmarkHub(benchmarkProgram.id, config, S))
  const hub: Contract = { at: hubId!, program: benchmarkProgram.id }

  const readBench = (benchId: Uint8Array): BenchmarkRecord => BenchmarkRecord.decode(ledger.state.said(hub.at, benchKey(benchId))!)
  const readSub = (subId: Uint8Array): EvalSubmission => EvalSubmission.decode(ledger.state.said(hub.at, subKey(subId))!)
  const readQueries = (benchId: Uint8Array, who: Uint8Array): number => {
    const raw = ledger.state.said(hub.at, queryKey(benchId, who))
    return raw ? QueryCount.decode(raw).used : 0
  }

  return { ledger, usdc, config, hub, readBench, readSub, readQueries }
}

describe('Spec 25: ZK-Verified Auto-Research & Private-Task Benchmark Markets', () => {
  it('takes a score out of a real proof, whose tasks nobody but the curator sees', async () => {
    expect(await provedScore(TEST_LEDGER, question, PROOF)).toEqual({
      subId: question.subId, benchId: question.benchId, suiteRoot: question.suiteRoot, candidateRef: question.candidateRef, evaluatorRef: question.evaluatorRef,
      keyCommitment: keyCommitmentOf(secretKey), scorePpm: 833_333n, fuelUsed: expect.any(BigInt),
    })
    // What is handed over has neither the tasks nor the key in it
    const handed = Object.values(PROOF.blobs).map(bytes => Buffer.from(bytes, 'base64'))
    for (const secret of [input.subarray(4, 40), secretKey]) expect(handed.some(bytes => bytes.includes(Buffer.from(secret)))).toBe(false)
    // The proof names the program by the module that this source gives
    expect(await programRef(evaluator())).toEqual(question.evaluatorRef)
  }, 60_000)

  it('refuses the proof for anything else than it was made for, and one that was changed', async () => {
    const refused = (of: Partial<ScoreQuestion>, ledger: LedgerId = TEST_LEDGER, proof = PROOF) => expect(provedScore(ledger, { ...question, ...of }, proof)).rejects
    // The question is in what the proof is for: neither another candidate, key, benchmark or evaluator, nor another ledger
    for (const field of ['subId', 'benchId', 'suiteRoot', 'candidateRef', 'evaluatorRef', 'keyCommitment'] as const) await refused({ [field]: idOf('another') }).toThrow('WASI_PROCESS_PLACE_MISMATCH')
    await refused({ keyCommitment: null }).toThrow('WASI_PROCESS_PLACE_MISMATCH')
    await refused({}, { ...TEST_LEDGER, domainId: 'other' }).toThrow('WASI_PROCESS_PLACE_MISMATCH')
    const { certificate, blobs } = PROOF, ref = certificate.proof.receiptRef, receipt = Buffer.from(blobs[ref]!, 'base64')
    receipt[receipt.length - 9]! ^= 1
    const node = await programRef(receipt)
    await refused({}, TEST_LEDGER, { certificate: { ...certificate, proof: { ...certificate.proof, receiptRef: `cas:sha256-${toHex(node)}` } }, blobs: { ...blobs, changed: receipt.toString('base64') } }).toThrow('WASI_PROCESS_PROOF_INVALID')
  }, 60_000)

  it('takes the score of a suite in shards only with each of them, as the benchmark weighs them', async () => {
    const shard = { root: question.suiteRoot, weight: 3n }, other = { root: idOf('hard tasks'), weight: 1n }
    const of = (...manifest: readonly (typeof shard)[]) => ({ manifest, asked: { ...question, suiteRoot: suiteRootOf(manifest) } })
    const two = of(shard, other), none = of({ ...shard, weight: 0n })
    // The run of a shard is asked for its own tasks
    expect(shardQuestion(two.asked, shard.root)).toEqual(question)
    const one = of(shard)
    expect(await provedShardedScore(TEST_LEDGER, one.asked, one.manifest, [PROOF])).toMatchObject({ suiteRoot: suiteRootOf(one.manifest), scorePpm: 833_333n })
    // Not without the one that went badly, nor with another in its place, nor weighed otherwise
    await expect(provedShardedScore(TEST_LEDGER, two.asked, two.manifest, [PROOF])).rejects.toThrow('one proof for each shard')
    await expect(provedShardedScore(TEST_LEDGER, two.asked, two.manifest, [PROOF, PROOF])).rejects.toThrow('WASI_PROCESS_PLACE_MISMATCH')
    await expect(provedShardedScore(TEST_LEDGER, two.asked, [shard], [PROOF])).rejects.toThrow('another suite')
    await expect(provedShardedScore(TEST_LEDGER, none.asked, none.manifest, [PROOF])).rejects.toThrow('nothing in this suite counts')
  }, 60_000)

  it('describes where a result came from so that it reads back the same', () => {
    const node: ResearchLineageNode = {
      subId: idOf('sub'), benchId: idOf('bench'), fuelUsed: 1_234_567n, scorePpm: 842_500n, suiteRoot: idOf('suite'), parentRefs: [idOf('baseline-candidate')],
      notesDigest: idOf('experiment-diff-001'), candidateRef: idOf('candidate-alpha'), evaluatorRef: idOf('evaluator'),
    }
    expect(ResearchLineageNode.decode(ResearchLineageNode.encode(node))).toEqual(node)
  })

  it('enforces benchmark funding, query fees, and anti-overfitting per-principal query budget caps', () => {
    const { ledger, usdc, config, hub, readBench, readQueries } = setupWorld()
    expect(BenchmarkHubConfig.decode(ledger.state.said(hub.at, HUB_KEY)!)).toEqual(config)

    const benchId = idOf('bench-budget')
    const suiteRoot = idOf('suite-holdout-1')
    const evaluatorRef = idOf('eval-bin-1')
    const deadlineMs = ledger.now + DEADLINE_OFFSET_MS

    // Invalid benchmark (deadline in past) is refused
    expect(
      ledger.outcome(
        createBenchmark(hub, config, {
          benchId, sponsor: S, bounty: 1_000n, queryFee: 25n, suiteRoot, evaluatorRef,
          maxFuel: 2_000_000n, maxQueries: 2, thresholdPpm: 700_000n, targetPpm: 1_000_000n,
          minImprovementPpm: 50_000n, deadlineMs: ledger.now,
        }),
      ),
    ).toBe(MALFORMED)

    // Create benchmark funded with 1_000n
    ledger.apply(
      createBenchmark(hub, config, {
        benchId, sponsor: S, bounty: 1_000n, queryFee: 25n, suiteRoot, evaluatorRef,
        maxFuel: 2_000_000n, maxQueries: 2, thresholdPpm: 700_000n, targetPpm: 1_000_000n,
        minImprovementPpm: 50_000n, deadlineMs,
      }),
    )
    expect(ledger.balance(S, usdc)).toBe(9_000n)
    expect(ledger.balance(hub.at, usdc)).toBe(1_000n)
    expect(readBench(benchId).bountyRemaining).toBe(1_000n)

    // Duplicate benchmark id is refused
    expect(
      ledger.outcome(
        createBenchmark(hub, config, {
          benchId, sponsor: S, bounty: 500n, queryFee: 25n, suiteRoot, evaluatorRef,
          maxFuel: 2_000_000n, maxQueries: 2, thresholdPpm: 700_000n, targetPpm: 1_000_000n,
          minImprovementPpm: 50_000n, deadlineMs,
        }),
      ),
    ).toBe(ALREADY_EXISTS)

    const b = readBench(benchId)

    // Submitting without paying queryFee is refused
    expect(
      ledger.outcome(
        submitEval(hub, config, { sponsor: b.sponsor, queryFee: 0n }, {
          subId: idOf('sub-unpaid'), benchId, author: RA, candidateRef: idOf('cand-0'), keyCommitment: null,
        }),
      ),
    ).toBe('deal:underpaid')

    // Researcher A burns query 1 and query 2, paying 25n each directly to sponsor
    ledger.apply(submitEval(hub, config, b, { subId: idOf('sub-a1'), benchId, author: RA, candidateRef: idOf('cand-a1'), keyCommitment: null }))
    ledger.apply(submitEval(hub, config, b, { subId: idOf('sub-a2'), benchId, author: RA, candidateRef: idOf('cand-a2'), keyCommitment: null }))
    expect(readQueries(benchId, RA)).toBe(2)
    expect(ledger.balance(RA, usdc)).toBe(950n)
    expect(ledger.balance(S, usdc)).toBe(9_050n)

    // Researcher A's 3rd query exceeds maxQueries=2 and is refused
    expect(
      ledger.outcome(submitEval(hub, config, b, { subId: idOf('sub-a3'), benchId, author: RA, candidateRef: idOf('cand-a3'), keyCommitment: null })),
    ).toBe(BUDGET_EXHAUSTED)

    // Researcher B still has their own independent budget
    ledger.apply(submitEval(hub, config, b, { subId: idOf('sub-b1'), benchId, author: RB, candidateRef: idOf('cand-b1'), keyCommitment: null }))
    expect(readQueries(benchId, RB)).toBe(1)
    expect(ledger.balance(RB, usdc)).toBe(975n)
    expect(ledger.balance(S, usdc)).toBe(9_075n)
  })

  it('executes Mode A ZK score verification, improvement gating, and partial + full milestone payouts', () => {
    const { ledger, usdc, config, hub, readBench, readSub } = setupWorld()
    const benchId = idOf('bench-mode-a')
    const suiteRoot = idOf('suite-mode-a')
    const evaluatorRef = idOf('eval-mode-a')
    const deadlineMs = ledger.now + DEADLINE_OFFSET_MS

    ledger.apply(
      createBenchmark(hub, config, {
        benchId, sponsor: S, bounty: 1_000n, queryFee: 10n, suiteRoot, evaluatorRef,
        maxFuel: 2_000_000n, maxQueries: 5, thresholdPpm: 700_000n, targetPpm: 1_000_000n,
        minImprovementPpm: 50_000n, deadlineMs,
      }),
    )
    const b0 = readBench(benchId)

    const submitAndSign = (label: string, author: Uint8Array, scorePpm: number, fuelUsed: number, signer = verifier) => {
      const subId = idOf(`sub-${label}`)
      const candidateRef = idOf(`cand-${label}`)
      ledger.apply(submitEval(hub, config, b0, { subId, benchId, author, candidateRef, keyCommitment: null }))
      const stmt = { subId, benchId, fuelUsed: BigInt(fuelUsed), scorePpm: BigInt(scorePpm), suiteRoot, candidateRef, evaluatorRef, keyCommitment: null }
      return { subId, statement: signZkScoreStatement(ledger.ref, stmt, [signer]) }
    }

    // 1. Statement signed by an unauthorized party (stranger) is refused
    const bad = submitAndSign('bad-sig', RA, 800_000, 500_000, stranger)
    expect(
      ledger.outcome(recordZkScore(hub, config, { subId: bad.subId, benchId, scorePpm: 800_000n, fuelUsed: 500_000n, statement: bad.statement, payoutRecipient: RA, caller: X })),
    ).toBe(BAD_PROOF)

    // 2. Below-threshold score (650_000 < 700_000) is recorded with 0 payout
    const low = submitAndSign('low', RA, 650_000, 400_000)
    ledger.apply(recordZkScore(hub, config, { subId: low.subId, benchId, scorePpm: 650_000n, fuelUsed: 400_000n, statement: low.statement, payoutRecipient: RA, caller: X }))
    expect(readSub(low.subId).scored).toBe(true)
    expect(readBench(benchId).bestScorePpm).toBe(0n)
    expect(readBench(benchId).bountyRemaining).toBe(1_000n)

    // Replay of already-scored submission is refused
    expect(
      ledger.outcome(recordZkScore(hub, config, { subId: low.subId, benchId, scorePpm: 650_000n, fuelUsed: 400_000n, statement: low.statement, payoutRecipient: RA, caller: X })),
    ).toBe(ALREADY_EXISTS)

    // 3. Over-fuel submission (2_000_001 > 2_000_000) is recorded with 0 payout
    const overFuel = submitAndSign('over-fuel', RA, 900_000, 2_000_001)
    ledger.apply(recordZkScore(hub, config, { subId: overFuel.subId, benchId, scorePpm: 900_000n, fuelUsed: 2_000_001n, statement: overFuel.statement, payoutRecipient: RA, caller: X }))
    expect(readBench(benchId).bountyRemaining).toBe(1_000n)

    // 4. First qualifying Mode A submission (750_000 ppm) earns partial milestone: floor(1000 * 750_000 / 1_000_000) = 750n
    const raBefore = ledger.balance(RA, usdc)
    const win1 = submitAndSign('win-1', RA, 750_000, 900_000)
    ledger.apply(recordZkScore(hub, config, { subId: win1.subId, benchId, scorePpm: 750_000n, fuelUsed: 900_000n, statement: win1.statement, payoutRecipient: RA, caller: X }))
    // Paid 10n fee, received 750n payout -> net +740n
    expect(ledger.balance(RA, usdc)).toBe(raBefore - 10n + 750n)
    expect(readBench(benchId).bountyRemaining).toBe(250n)
    expect(readBench(benchId).bestScorePpm).toBe(750_000n)
    expect(equalBytes(readBench(benchId).bestWinner!, RA)).toBe(true)

    // 5. Small improvement (780_000 < 750_000 + 50_000) does NOT qualify for payout
    const small = submitAndSign('small-inc', RB, 780_000, 900_000)
    ledger.apply(recordZkScore(hub, config, { subId: small.subId, benchId, scorePpm: 780_000n, fuelUsed: 900_000n, statement: small.statement, payoutRecipient: RB, caller: X }))
    expect(readBench(benchId).bountyRemaining).toBe(250n)
    expect(readBench(benchId).bestScorePpm).toBe(750_000n)

    // 6. Full-target Mode A submission (1_000_000 ppm) wins all remaining 250n
    const rbBefore = ledger.balance(RB, usdc)
    const win2 = submitAndSign('win-2', RB, 1_000_000, 1_100_000)
    ledger.apply(recordZkScore(hub, config, { subId: win2.subId, benchId, scorePpm: 1_000_000n, fuelUsed: 1_100_000n, statement: win2.statement, payoutRecipient: RB, caller: X }))
    expect(ledger.balance(RB, usdc)).toBe(rbBefore - 10n + 250n)
    expect(readBench(benchId).bountyRemaining).toBe(0n)
    expect(readBench(benchId).bestScorePpm).toBe(1_000_000n)
    expect(equalBytes(readBench(benchId).bestWinner!, RB)).toBe(true)
    expect(ledger.balance(hub.at, usdc)).toBe(0n)
  })

  it('executes Mode B private-IP atomic ZK fair exchange (wrong key refused, valid key swaps key for bounty)', async () => {
    const { ledger, usdc, config, hub, readBench } = setupWorld()
    const { benchId, subId, suiteRoot, candidateRef, evaluatorRef, maxFuel } = question, keyCommitment = question.keyCommitment!
    const deadlineMs = ledger.now + DEADLINE_OFFSET_MS

    ledger.apply(
      createBenchmark(hub, config, {
        benchId, sponsor: S, bounty: 1_000n, queryFee: 20n, suiteRoot, evaluatorRef,
        maxFuel, maxQueries: 4, thresholdPpm: 700_000n, targetPpm: 1_000_000n,
        minImprovementPpm: 50_000n, deadlineMs,
      }),
    )

    ledger.apply(submitEval(hub, config, readBench(benchId), { subId, benchId, author: RA, candidateRef, keyCommitment }))

    // The verifier signs what the proof says: 833_333 ppm, which locks 833n and pays nothing yet
    const score = await provedScore(ledger.ref, question, PROOF)
    const stmt = signZkScoreStatement(ledger.ref, score, [verifier])
    const raAfterFee = ledger.balance(RA, usdc)
    // A score that was reached with another key, or that says of none, isn't one of what was submitted: its key would be worth nothing to whoever pays
    for (const openedWith of [null, keyCommitmentOf(utf8('another key'))]) {
      expect(ledger.outcome(recordZkScore(hub, config, { ...score, statement: signZkScoreStatement(ledger.ref, { ...score, keyCommitment: openedWith }, [verifier]), caller: X }))).toBe(BAD_PROOF)
    }
    ledger.apply(recordZkScore(hub, config, { ...score, statement: stmt, caller: X }))

    const locked = readBench(benchId)
    expect(locked.bountyRemaining).toBe(167n)
    expect(locked.lockedBounty).toBe(833n)
    expect(equalBytes(locked.pendingWinner!, RA)).toBe(true)
    expect(equalBytes(locked.pendingKeyCommitment!, keyCommitment)).toBe(true)
    expect(locked.pendingRevealDeadlineMs).toBe(ledger.now + REVEAL_WINDOW_MS)
    // Best score is NOT promoted until key is actually revealed
    expect(locked.bestScorePpm).toBe(0n)
    expect(ledger.balance(RA, usdc)).toBe(raAfterFee)

    // Wrong decryption key is refused
    expect(
      ledger.outcome(revealBenchmarkKey(hub, config, { benchId, secretKey: utf8('not-the-real-key'), winner: RA, caller: RA })),
    ).toBe(INVALID_KEY)

    // While the prize waits for its key, a better score is refused and not used up, so whoever holds the lock can't spoil it for others
    const rival = { subId: idOf('sub-mode-b-rival'), benchId, scorePpm: 950_000n, fuelUsed: 1_000_000n, caller: X }, rivalRef = idOf('rival-artifact')
    ledger.apply(submitEval(hub, config, readBench(benchId), { subId: rival.subId, benchId, author: RB, candidateRef: rivalRef, keyCommitment: null }))
    const rivalScore = recordZkScore(hub, config, { ...rival, payoutRecipient: RB, statement: signZkScoreStatement(ledger.ref, { subId: rival.subId, benchId, fuelUsed: 1_000_000n, scorePpm: 950_000n, suiteRoot, candidateRef: rivalRef, evaluatorRef, keyCommitment: null }, [verifier]) })
    expect(ledger.outcome(rivalScore)).toBe(LOCKED)

    // Premature forfeit before reveal window expires is refused
    expect(ledger.outcome(forfeitUnrevealed(hub, { benchId, caller: X }))).toBe(NOT_EXPIRED)

    // Valid key reveal atomically publishes secretKey on-log and transfers lockedBounty (833n) to RA
    ledger.now += REVEAL_WINDOW_MS - 1n
    // The prize is the winner's, and no price of anything they sell
    expect(asAPrice(ledger, revealBenchmarkKey(hub, config, { benchId, secretKey, winner: RA, caller: RA }), researcherA, usdc.resourceId)).toEqual(['accepted', 'deal:underpaid'])
    ledger.apply(revealBenchmarkKey(hub, config, { benchId, secretKey, winner: RA, caller: RA }))

    const revealed = readBench(benchId)
    expect(revealed.lockedBounty).toBe(0n)
    expect(revealed.pendingWinner).toBe(null)
    expect(revealed.pendingKeyCommitment).toBe(null)
    expect(revealed.bestScorePpm).toBe(833_333n)
    expect(equalBytes(revealed.bestWinner!, RA)).toBe(true)
    expect(equalBytes(revealed.revealedKey!, secretKey)).toBe(true)
    expect(ledger.balance(RA, usdc)).toBe(raAfterFee + 833n)
    expect(ledger.balance(hub.at, usdc)).toBe(167n)

    // Then the rival has their turn, with what is left of the prize
    const rbBefore = ledger.balance(RB, usdc)
    ledger.apply(rivalScore)
    expect(ledger.balance(RB, usdc)).toBe(rbBefore + 158n) // 95 % of the 167 that are left
  })

  it('forfeits unrevealed Mode B lock after revealWindowMs and allows unconditional sponsor reclaim after deadlineMs', () => {
    const { ledger, usdc, config, hub, readBench } = setupWorld()
    const benchId = idOf('bench-forfeit-reclaim')
    const suiteRoot = idOf('suite-forfeit')
    const evaluatorRef = idOf('eval-forfeit')
    const deadlineMs = ledger.now + 5_000_000n

    // Sponsor can also be a multi-party account (`account` contract)
    const [daoId] = ledger.apply({ asks: [newAccount(accountProgram.id, rules(group(1, S)))], signers: [S] })
    const dao: Contract = { at: daoId!, program: accountProgram.id }
    ledger.apply({ gives: [{ from: { owner: S, resourceId: usdc.resourceId }, amount: 1_000n, to: dao.at }] })

    ledger.apply(
      createBenchmark(hub, config, {
        benchId, sponsor: acting(dao, { signers: [S] }), bounty: 1_000n, queryFee: 0n, suiteRoot, evaluatorRef,
        maxFuel: 3_000_000n, maxQueries: 4, thresholdPpm: 700_000n, targetPpm: 1_000_000n,
        minImprovementPpm: 50_000n, deadlineMs,
      }),
    )

    const secretKey = sha256(utf8('unrevealed-key'))
    const subId = idOf('sub-mode-b-ghost')
    const candidateRef = idOf('encrypted-ghost')
    ledger.apply(submitEval(hub, config, readBench(benchId), { subId, benchId, author: RA, candidateRef, keyCommitment: keyCommitmentOf(secretKey) }))

    const stmt = signZkScoreStatement(
      ledger.ref,
      { subId, benchId, fuelUsed: 1_000_000n, scorePpm: 900_000n, suiteRoot, candidateRef, evaluatorRef, keyCommitment: keyCommitmentOf(secretKey) },
      [verifier],
    )
    ledger.apply(recordZkScore(hub, config, { subId, benchId, scorePpm: 900_000n, fuelUsed: 1_000_000n, statement: stmt, caller: X }))
    expect(readBench(benchId).lockedBounty).toBe(900n)
    expect(readBench(benchId).bountyRemaining).toBe(100n)

    // Reclaim before deadline is refused
    expect(ledger.outcome(reclaimExpiredBenchmark(hub, config, { benchId, sponsor: dao.at, caller: X }))).toBe(NOT_EXPIRED)

    // Advance past BOTH reveal deadline and benchmark deadline
    ledger.now = deadlineMs
    // Late key reveal is refused
    expect(ledger.outcome(revealBenchmarkKey(hub, config, { benchId, secretKey, winner: RA, caller: RA }))).toBe(EXPIRED)
    // New eval submission after deadline is refused
    expect(
      ledger.outcome(submitEval(hub, config, readBench(benchId), { subId: idOf('sub-late'), benchId, author: RB, candidateRef: idOf('late'), keyCommitment: null })),
    ).toBe(EXPIRED)
    // Reclaim while Mode B lock is still present is refused until forfeited
    expect(ledger.outcome(reclaimExpiredBenchmark(hub, config, { benchId, sponsor: dao.at, caller: X }))).toBe(LOCKED)

    // Forfeit restores the 900n lock back into bountyRemaining (= 1_000n) without polluting bestScorePpm
    ledger.apply(forfeitUnrevealed(hub, { benchId, caller: X }))
    const afterForfeit = readBench(benchId)
    expect(afterForfeit.lockedBounty).toBe(0n)
    expect(afterForfeit.bountyRemaining).toBe(1_000n)
    expect(afterForfeit.bestScorePpm).toBe(0n)
    expect(afterForfeit.pendingWinner).toBe(null)

    // Unconditional sponsor reclaim (callable even by stranger X) returns all 1_000n exclusively to sponsor (dao)
    ledger.apply(reclaimExpiredBenchmark(hub, config, { benchId, sponsor: dao.at, caller: X }))
    expect(ledger.balance(dao.at, usdc)).toBe(1_000n)
    expect(ledger.balance(hub.at, usdc)).toBe(0n)
    expect(readBench(benchId).bountyRemaining).toBe(0n)

    // Second reclaim with 0 remaining is refused
    expect(ledger.outcome(reclaimExpiredBenchmark(hub, config, { benchId, sponsor: dao.at, caller: X }))).toBe(NOTHING_TO_RECLAIM)

    // Unknown benchmark is refused with NOT_FOUND
    expect(ledger.outcome(forfeitUnrevealed(hub, { benchId: idOf('missing'), caller: X }))).toBe(NOT_FOUND)

    // Spoofed submitEval without author's signature is refused with NOT_AUTHORIZED
    const spoofSubId = idOf('sub-spoof')
    expect(
      ledger.outcome({
        asks: [{
          ...hub,
          input: BenchmarkWish.encode({
            kind: 'submitEval',
            subId: spoofSubId,
            author: RA,
            benchId,
            candidateRef: idOf('spoof-cand'),
            keyCommitment: null,
          }),
        }],
        signers: [X],
      }),
    ).toBe(NOT_AUTHORIZED)
  })
})
