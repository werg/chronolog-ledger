import { describe, expect, it } from 'vitest'
import { equalBytes, sha256, utf8 } from '@chronolog-ledger/core'
import { acting, group, newAccount, rules, type Thing } from '@chronolog-ledger/kit'
import { program, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import {
  benchKey, BenchmarkHubConfig, BenchmarkRecord, BenchmarkWish, buildSaltedWasiJournal, createBenchmark, EvalSubmission,
  forfeitUnrevealed, HUB_KEY, keyCommitmentOf, newBenchmarkHub, QueryCount, queryKey, reclaimExpiredBenchmark,
  recordZkScore, ResearchLineageNode, revealBenchmarkKey, saltedWasiJournalToZkScoreStatement, signZkScoreStatement,
  subKey, submitEval, type SaltedWasiJournalBridge,
} from './benchmark.js'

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
] = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map(n => `ask:no(${n})`) as [
  string, string, string, string, string, string, string, string, string, string, string,
]

function setupWorld() {
  const everyone = [sponsor, researcherA, researcherB, verifier, stranger]
  const l0 = new TestLedger(everyone)
  const usdc = l0.asset(sponsor, 'usdc')
  const ledger = new TestLedger(everyone, {
    programs: [benchmarkProgram.bytes, accountProgram.bytes],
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
  const hub: Thing = { thing: hubId!, program: benchmarkProgram.id }

  const readBench = (benchId: Uint8Array): BenchmarkRecord => BenchmarkRecord.decode(ledger.state.said(hub.thing, benchKey(benchId))!)
  const readSub = (subId: Uint8Array): EvalSubmission => EvalSubmission.decode(ledger.state.said(hub.thing, subKey(subId))!)
  const readQueries = (benchId: Uint8Array, who: Uint8Array): number => {
    const raw = ledger.state.said(hub.thing, queryKey(benchId, who))
    return raw ? QueryCount.decode(raw).used : 0
  }

  return { ledger, usdc, config, hub, readBench, readSub, readQueries }
}

describe('Spec 25: ZK-Verified Auto-Research & Private-Task Benchmark Markets', () => {
  it('bridges salted chronolog-wasi-process-run/v3 journals into canonical ZkScoreStatements and rejects tampering', () => {
    const bridge: SaltedWasiJournalBridge = {
      subId: idOf('sub-bridge'),
      benchId: idOf('bench-bridge'),
      maxFuel: 5_000_000n,
      suiteRoot: idOf('private-suite-v1'),
      candidateRef: idOf('candidate-alpha'),
      evaluatorRef: idOf('evaluator-wasm-v1'),
      keyCommitment: idOf('hash of a key'),
      maxMemoryBytes: 64n * 1024n * 1024n,
    }
    const salt = sha256(utf8('curator-private-salt-32b'))
    const readsCanonicalJson = '{"dirs":[],"entries":[["/mnt/holdout/task01.json","deadbeef"]],"log":[],"pure":true}'
    const { journal, outputCanonicalJson } = buildSaltedWasiJournal({
      evaluatorRef: bridge.evaluatorRef,
      suiteRoot: bridge.suiteRoot,
      candidateRef: bridge.candidateRef,
      keyCommitment: bridge.keyCommitment,
      scorePpm: 842_500,
      fuelLimit: 5_000_000,
      fuelUsed: 1_234_567,
      maxMemoryBytes: 32 * 1024 * 1024,
      salt,
      readsCanonicalJson,
    })

    const stmt = saltedWasiJournalToZkScoreStatement(bridge, journal, outputCanonicalJson, { salt, readsCanonicalJson })
    expect(stmt.scorePpm).toBe(842_500n)
    expect(stmt.fuelUsed).toBe(1_234_567n)
    expect(equalBytes(stmt.suiteRoot, bridge.suiteRoot)).toBe(true)
    expect(equalBytes(stmt.candidateRef, bridge.candidateRef)).toBe(true)

    // Wrong salt for private holdout reads must fail
    const wrongSalt = sha256(utf8('wrong-salt'))
    expect(() => saltedWasiJournalToZkScoreStatement(bridge, journal, outputCanonicalJson, { salt: wrongSalt, readsCanonicalJson })).toThrow()

    // Tampered stdout digest must fail
    expect(() => saltedWasiJournalToZkScoreStatement(bridge, journal, '{"exitCode":0,"stderr":"","stdout":"{}"}')).toThrow()

    // The key that opened the candidate is the one that was submitted, and none is named where there was one
    expect(stmt.keyCommitment).toEqual(bridge.keyCommitment)
    for (const keyCommitment of [null, idOf('another key')]) expect(() => saltedWasiJournalToZkScoreStatement({ ...bridge, keyCommitment }, journal, outputCanonicalJson)).toThrow('another key')

    // Excess fuel or wrong evaluator module must fail
    expect(() => saltedWasiJournalToZkScoreStatement(bridge, { ...journal, fuel: { limit: 5_000_000, used: 5_000_001 } }, outputCanonicalJson)).toThrow()
    expect(() => saltedWasiJournalToZkScoreStatement(bridge, { ...journal, module: `cas:sha256-${'00'.repeat(32)}` }, outputCanonicalJson)).toThrow()

    // Non-exit outcome must fail
    expect(() => saltedWasiJournalToZkScoreStatement(bridge, { ...journal, outcome: 'fuel_exhausted', exitCode: null }, outputCanonicalJson)).toThrow()

    // Scientific lineage DAG node round-trips cleanly through canonical CBOR
    const node: ResearchLineageNode = {
      subId: bridge.subId,
      benchId: bridge.benchId,
      fuelUsed: stmt.fuelUsed,
      scorePpm: stmt.scorePpm,
      suiteRoot: bridge.suiteRoot,
      parentRefs: [idOf('baseline-candidate')],
      notesDigest: idOf('experiment-diff-001'),
      candidateRef: bridge.candidateRef,
      evaluatorRef: bridge.evaluatorRef,
    }
    expect(ResearchLineageNode.decode(ResearchLineageNode.encode(node))).toEqual(node)
  })

  it('enforces benchmark funding, query fees, and anti-overfitting per-principal query budget caps', () => {
    const { ledger, usdc, config, hub, readBench, readQueries } = setupWorld()
    expect(BenchmarkHubConfig.decode(ledger.state.said(hub.thing, HUB_KEY)!)).toEqual(config)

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
    expect(ledger.balance(hub.thing, usdc)).toBe(1_000n)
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
    ).toBe(MALFORMED)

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
      const salt = sha256(utf8(`salt-${label}`))
      const { journal, outputCanonicalJson } = buildSaltedWasiJournal({
        evaluatorRef, suiteRoot, candidateRef, keyCommitment: null, scorePpm,
        fuelLimit: Number(b0.maxFuel), fuelUsed: Math.min(fuelUsed, Number(b0.maxFuel)),
        maxMemoryBytes: 32 * 1024 * 1024, salt, readsCanonicalJson: '{"entries":[]}',
      })
      const stmt = fuelUsed <= Number(b0.maxFuel)
        ? saltedWasiJournalToZkScoreStatement(
            { subId, benchId, maxFuel: b0.maxFuel, suiteRoot, candidateRef, evaluatorRef, keyCommitment: null, maxMemoryBytes: 64n * 1024n * 1024n },
            journal,
            outputCanonicalJson,
          )
        : { subId, benchId, fuelUsed: BigInt(fuelUsed), scorePpm: BigInt(scorePpm), suiteRoot, candidateRef, evaluatorRef, keyCommitment: null }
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
    expect(ledger.balance(hub.thing, usdc)).toBe(0n)
  })

  it('executes Mode B private-IP atomic ZK fair exchange (wrong key refused, valid key swaps key for bounty)', () => {
    const { ledger, usdc, config, hub, readBench } = setupWorld()
    const benchId = idOf('bench-mode-b')
    const suiteRoot = idOf('suite-mode-b')
    const evaluatorRef = idOf('eval-mode-b')
    const deadlineMs = ledger.now + DEADLINE_OFFSET_MS

    ledger.apply(
      createBenchmark(hub, config, {
        benchId, sponsor: S, bounty: 1_000n, queryFee: 20n, suiteRoot, evaluatorRef,
        maxFuel: 3_000_000n, maxQueries: 4, thresholdPpm: 700_000n, targetPpm: 1_000_000n,
        minImprovementPpm: 50_000n, deadlineMs,
      }),
    )

    const secretKey = sha256(utf8('researcher-a-aes256-private-model-key'))
    const keyCommitment = keyCommitmentOf(secretKey)
    const subId = idOf('sub-mode-b-1')
    const candidateRef = idOf('encrypted-artifact-1')

    ledger.apply(submitEval(hub, config, readBench(benchId), { subId, benchId, author: RA, candidateRef, keyCommitment }))

    // Verified ZK score of 800_000 ppm locks 800n without paying out yet
    const score = { subId, benchId, fuelUsed: 1_000_000n, scorePpm: 800_000n, suiteRoot, candidateRef, evaluatorRef }
    const stmt = signZkScoreStatement(ledger.ref, { ...score, keyCommitment }, [verifier])
    const raAfterFee = ledger.balance(RA, usdc)
    // A score that was reached with another key, or that says of none, isn't one of what was submitted: its key would be worth nothing to whoever pays
    for (const openedWith of [null, keyCommitmentOf(utf8('another key'))]) {
      expect(ledger.outcome(recordZkScore(hub, config, { ...score, statement: signZkScoreStatement(ledger.ref, { ...score, keyCommitment: openedWith }, [verifier]), caller: X }))).toBe(BAD_PROOF)
    }
    ledger.apply(recordZkScore(hub, config, { subId, benchId, scorePpm: 800_000n, fuelUsed: 1_000_000n, statement: stmt, caller: X }))

    const locked = readBench(benchId)
    expect(locked.bountyRemaining).toBe(200n)
    expect(locked.lockedBounty).toBe(800n)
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

    // Valid key reveal atomically publishes secretKey on-log and transfers lockedBounty (800n) to RA
    ledger.now += REVEAL_WINDOW_MS - 1n
    ledger.apply(revealBenchmarkKey(hub, config, { benchId, secretKey, winner: RA, caller: RA }))

    const revealed = readBench(benchId)
    expect(revealed.lockedBounty).toBe(0n)
    expect(revealed.pendingWinner).toBe(null)
    expect(revealed.pendingKeyCommitment).toBe(null)
    expect(revealed.bestScorePpm).toBe(800_000n)
    expect(equalBytes(revealed.bestWinner!, RA)).toBe(true)
    expect(equalBytes(revealed.revealedKey!, secretKey)).toBe(true)
    expect(ledger.balance(RA, usdc)).toBe(raAfterFee + 800n)
    expect(ledger.balance(hub.thing, usdc)).toBe(200n)

    // Then the rival has their turn, with what is left of the prize
    const rbBefore = ledger.balance(RB, usdc)
    ledger.apply(rivalScore)
    expect(ledger.balance(RB, usdc)).toBe(rbBefore + 190n)
  })

  it('forfeits unrevealed Mode B lock after revealWindowMs and allows unconditional sponsor reclaim after deadlineMs', () => {
    const { ledger, usdc, config, hub, readBench } = setupWorld()
    const benchId = idOf('bench-forfeit-reclaim')
    const suiteRoot = idOf('suite-forfeit')
    const evaluatorRef = idOf('eval-forfeit')
    const deadlineMs = ledger.now + 5_000_000n

    // Sponsor can also be a multi-party account thing (`account` contract)
    const [daoId] = ledger.apply({ asks: [newAccount(accountProgram.id, rules(group(1, S)))], signers: [S] })
    const dao: Thing = { thing: daoId!, program: accountProgram.id }
    ledger.apply({ takes: [{ from: { owner: S, resourceId: usdc.resourceId }, amount: 1_000n, to: dao.thing, by: S }] })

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
    expect(ledger.outcome(reclaimExpiredBenchmark(hub, config, { benchId, sponsor: dao.thing, caller: X }))).toBe(NOT_EXPIRED)

    // Advance past BOTH reveal deadline and benchmark deadline
    ledger.now = deadlineMs
    // Late key reveal is refused
    expect(ledger.outcome(revealBenchmarkKey(hub, config, { benchId, secretKey, winner: RA, caller: RA }))).toBe(EXPIRED)
    // New eval submission after deadline is refused
    expect(
      ledger.outcome(submitEval(hub, config, readBench(benchId), { subId: idOf('sub-late'), benchId, author: RB, candidateRef: idOf('late'), keyCommitment: null })),
    ).toBe(EXPIRED)
    // Reclaim while Mode B lock is still present is refused until forfeited
    expect(ledger.outcome(reclaimExpiredBenchmark(hub, config, { benchId, sponsor: dao.thing, caller: X }))).toBe(LOCKED)

    // Forfeit restores the 900n lock back into bountyRemaining (= 1_000n) without polluting bestScorePpm
    ledger.apply(forfeitUnrevealed(hub, { benchId, caller: X }))
    const afterForfeit = readBench(benchId)
    expect(afterForfeit.lockedBounty).toBe(0n)
    expect(afterForfeit.bountyRemaining).toBe(1_000n)
    expect(afterForfeit.bestScorePpm).toBe(0n)
    expect(afterForfeit.pendingWinner).toBe(null)

    // Unconditional sponsor reclaim (callable even by stranger X) returns all 1_000n exclusively to sponsor (dao)
    ledger.apply(reclaimExpiredBenchmark(hub, config, { benchId, sponsor: dao.thing, caller: X }))
    expect(ledger.balance(dao.thing, usdc)).toBe(1_000n)
    expect(ledger.balance(hub.thing, usdc)).toBe(0n)
    expect(readBench(benchId).bountyRemaining).toBe(0n)

    // Second reclaim with 0 remaining is refused
    expect(ledger.outcome(reclaimExpiredBenchmark(hub, config, { benchId, sponsor: dao.thing, caller: X }))).toBe(NOTHING_TO_RECLAIM)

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
          reads: [HUB_KEY, benchKey(benchId), queryKey(benchId, RA), subKey(spoofSubId)],
        }],
        signers: [X],
      }),
    ).toBe(NOT_AUTHORIZED)
  })
})
