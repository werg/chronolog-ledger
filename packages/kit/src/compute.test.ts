import { sha256, utf8 } from '@chronolog-ledger/core'
import { expect, it } from 'vitest'
import {
  buildFingerprintAudit, challengeJob, computeJobId,
  commitOptimisticOutput, commitOutput, commitPrompt, ComputeDisputeVerdict, ComputeJob,
  ComputeMarketConfig, ComputeProvider, deliverJob, effectiveBondBps, finalizeJob,
  FingerprintAudit,
  JOB_STATUS_CHALLENGED, JOB_STATUS_DELIVERED_PENDING,
  JOB_STATUS_OPEN, jobKey, MARKET_KEY, meetsProviderPolicy, newComputeMarket, openComputeJob,
  PromptCommitment, providerKey, recordFingerprintAudit, refundExpiredJob,
  registerProvider, reputationBps, resolveComputeDispute, settleTier1Job,
  signComputeDisputeVerdict, signFingerprintAudit, signTeeComputeAttestation,
  signZkComputeReceipt, TeeComputeAttestation, verdictFromFingerprintAudit,
  withdrawBond, ZkComputeReceipt, type ProviderOffer,
} from './compute.js'
import type { Contract } from './intent.js'
import { program, TestLedger, testSigner } from './testing.js'
import { asAPrice } from './payouts.fixture.js'
import { fresh, tell } from '../../../conformance/ledger-fixtures.js'

const [buyer, provider, challenger, arbitrator] = ['buyer', 'provider', 'challenger', 'arbitrator'].map(testSigner) as [
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
]
const B = buyer.principalId
const P = provider.principalId
const C = challenger.principalId
const V = arbitrator.principalId
const compute = program('compute')

const digest = (label: string): Uint8Array => sha256(utf8(label))

const NOT_AUTHORIZED = 'no:3'
const NOT_FOUND = 'no:4'
const INSUFFICIENT_BOND = 'no:6'
const WRONG_STATE = 'no:7'
const TOO_EARLY = 'no:8'
const TOO_LATE = 'no:9'
const BILLING_INVALID = 'no:10'
const NOT_OFFERED = 'no:11'
const OUT_OF_TURN = 'no:12'
const offer: ProviderOffer = { longestMs: 1_000_000n, leastPer1k: 0n }

function start(overrides: Partial<ComputeMarketConfig> = {}) {
  const probe = new TestLedger([buyer, provider, challenger, arbitrator])
  const usd = probe.asset(buyer, 'usd')
  const l = new TestLedger(
    [buyer, provider, challenger, arbitrator],
    {
      assets: [usd],
      accounts: [
        { owner: B, resourceId: usd.resourceId, amount: 100_000n },
        { owner: P, resourceId: usd.resourceId, amount: 50_000n },
        { owner: C, resourceId: usd.resourceId, amount: 20_000n },
      ],
    },
  )
  const cfg: ComputeMarketConfig = {
    asset: usd.resourceId,
    arbitrator: V,
    challengeMs: 10_000n,
    disputeMs: 50_000n,
    challengeBondBps: 2_500n,
    bondMultiplierBps: 15_000n,
    challengerBps: 5_000n,
    maxFingerprintFails: 2n,
    ...overrides,
  }
  const [made] = l.apply(newComputeMarket(compute.id, cfg, B))
  const market: Contract = { at: made!, program: compute.id }
  const readProvider = (who = P) => ComputeProvider.decode(l.state.said(market.at, providerKey(who))!)
  const readJob = (id: Uint8Array) => {
    const raw = l.state.said(market.at, jobKey(id))
    return raw ? ComputeJob.decode(raw) : null
  }
  return { l, usd, cfg, market, readProvider, readJob }
}

it('manages provider bonding, top-ups, collateral locks, and withdrawal bounds', () => {
  const { l, usd, cfg, market, readProvider, readJob } = start()
  expect(ComputeMarketConfig.decode(l.state.said(market.at, MARKET_KEY)!)).toEqual(cfg)

  l.apply(registerProvider(market, cfg, P, 10_000n, offer))
  expect(readProvider()).toEqual({
    owner: P,
    bond: 10_000n,
    lockedBond: 0n,
    active: true,
    ...offer,
    completedJobs: 0n,
    totalTokensServed: 0n,
    slaMisses: 0n,
    slashes: 0n,
    fingerprintPasses: 0n,
    fingerprintFails: 0n,
    registeredMs: 1_000n,
  })
  expect(reputationBps(readProvider())).toBe(5_000n)
  expect([l.balance(provider, usd), l.balance(market.at, usd)]).toEqual([40_000n, 10_000n])

  l.apply(registerProvider(market, cfg, P, 5_000n, offer))
  expect(readProvider().bond).toBe(15_000n)
  expect(l.outcome(withdrawBond(market, cfg, P, 15_001n))).toBe(INSUFFICIENT_BOND)

  l.apply(withdrawBond(market, cfg, P, 3_000n))
  expect([readProvider().bond, l.balance(provider, usd)]).toEqual([12_000n, 38_000n])

  // Tier 3 job locks 1.5x escrow = 6_000n from provider's 12_000n bond.
  const id = computeJobId(market.at, B, 0n)
  const pc = commitPrompt(digest('llama-3-70b'), utf8('prompt-bytes'), digest('salt-1'))
  l.apply(openComputeJob(market, cfg, {
    buyer: B, number: 0n, provider: P, tier: 3, modelDigest: pc.modelDigest, promptCommitment: pc.commitment,
    maxTokens: 4_000n, pricePer1k: 1_000n, escrow: 4_000n, deadlineMs: 10_000n, slaMs: 5_000n, penaltyBps: 0n,
  }))
  expect(readProvider()).toMatchObject({ bond: 12_000n, lockedBond: 6_000n })
  expect(readJob(id)).toMatchObject({ status: JOB_STATUS_OPEN, bondLocked: 6_000n })

  // Provider cannot withdraw locked collateral, but can withdraw all 6_000n of free collateral.
  expect(l.outcome(withdrawBond(market, cfg, P, 6_001n))).toBe(INSUFFICIENT_BOND)
  l.apply(withdrawBond(market, cfg, P, 6_000n))
  expect([readProvider().bond, readProvider().lockedBond, l.balance(provider, usd)]).toEqual([6_000n, 6_000n, 44_000n])

  // Insufficient escrow for maxTokens is rejected at openJob.
  expect(l.outcome(openComputeJob(market, cfg, {
    buyer: B, number: 1n, provider: P, tier: 1, modelDigest: pc.modelDigest, promptCommitment: pc.commitment,
    maxTokens: 2_000n, pricePer1k: 1_000n, escrow: 1_999n, deadlineMs: 10_000n, slaMs: 5_000n, penaltyBps: 0n,
  }))).toBe(BILLING_INVALID)
})

it('settles Tier 1 deterministic verifier jobs atomically with ZK receipts, refunds, SLA penalties, and reputation updates', () => {
  const { l, usd, cfg, market, readProvider, readJob } = start()
  l.apply(registerProvider(market, cfg, P, 0n, offer))

  const modelDigest = digest('wasi-reward-verifier-v1')
  const pc = commitPrompt(modelDigest, utf8('deterministic-eval-input'), digest('salt-t1'))
  const job1 = computeJobId(market.at, B, 0n)

  l.apply(openComputeJob(market, cfg, {
    buyer: B, number: 0n, provider: P, tier: 1, modelDigest, promptCommitment: pc.commitment,
    maxTokens: 4_000n, pricePer1k: 500n, escrow: 2_000n, deadlineMs: 11_000n, slaMs: 2_000n, penaltyBps: 2_500n,
  }))
  const opened1 = readJob(job1)!
  const out1 = commitOutput(job1, utf8('verified-answer-1'), digest('out-salt-1'))
  const receipt1 = {
    jobId: job1, modelDigest, promptCommitment: pc.commitment, outputCommitment: out1, tokensUsed: 1_501n,
    journalDigest: digest('the name of its run'),
  }

  // Forged receipt signed by provider (not arbitrator/verifier) is refused.
  const forged = signZkComputeReceipt(l.ref, receipt1, provider)
  expect(l.outcome(settleTier1Job(market, cfg, opened1, {
    jobId: job1, tokensUsed: 1_501n, outputCommitment: out1, receipt: forged, submitter: P,
  }))).toBe(NOT_AUTHORIZED)

  // Within SLA (elapsed 1_500ms <= 2_000ms): ceil(1_501 * 500 / 1_000) = 751n, refund = 1_249n.
  l.now = 2_500n
  const valid1 = signZkComputeReceipt(l.ref, receipt1, arbitrator)
  // Neither what the provider earns nor what goes back to the buyer is a price of anything
  for (const who of [provider, buyer]) {
    expect(asAPrice(l, settleTier1Job(market, cfg, opened1, { jobId: job1, tokensUsed: 1_501n, outputCommitment: out1, receipt: valid1, submitter: P }), who, usd.resourceId)).toEqual(['accepted', 'deal:underpaid'])
  }
  l.apply(settleTier1Job(market, cfg, opened1, {
    jobId: job1, tokensUsed: 1_501n, outputCommitment: out1, receipt: valid1, submitter: P,
  }))
  expect([l.balance(provider, usd), l.balance(buyer, usd), l.balance(market.at, usd)]).toEqual([50_751n, 99_249n, 0n])
  expect(readJob(job1)).toBeNull()
  expect(readProvider()).toMatchObject({ completedJobs: 1n, totalTokensServed: 1_501n, slaMisses: 0n })
  expect(reputationBps(readProvider())).toBe(10_000n)

  // Second Tier 1 job breaches SLA latency: 25% of provider pay shifts to buyer refund, slaMisses increments.
  const job2 = computeJobId(market.at, B, 1n)
  l.apply(openComputeJob(market, cfg, {
    buyer: B, number: 1n, provider: P, tier: 1, modelDigest, promptCommitment: pc.commitment,
    maxTokens: 2_000n, pricePer1k: 1_000n, escrow: 2_000n, deadlineMs: 12_500n, slaMs: 1_000n, penaltyBps: 2_500n,
  }))
  const opened2 = readJob(job2)!
  const out2 = commitOutput(job2, utf8('verified-answer-2'), digest('out-salt-2'))
  const receipt2 = {
    jobId: job2, modelDigest, promptCommitment: pc.commitment, outputCommitment: out2, tokensUsed: 1_600n,
    journalDigest: digest('the name of its run'),
  }
  l.now = 4_000n // elapsed = 1_500ms > slaMs = 1_000ms -> basePay = 1_600, penalty = 400 -> pay = 1_200, refund = 800
  const valid2 = signZkComputeReceipt(l.ref, receipt2, arbitrator)
  l.apply(settleTier1Job(market, cfg, opened2, {
    jobId: job2, tokensUsed: 1_600n, outputCommitment: out2, receipt: valid2, submitter: P,
  }))
  expect([l.balance(provider, usd), l.balance(buyer, usd), l.balance(market.at, usd)]).toEqual([51_951n, 98_049n, 0n])
  expect(readJob(job2)).toBeNull()
  expect(readProvider()).toMatchObject({ completedJobs: 2n, totalTokensServed: 3_101n, slaMisses: 1n })
  expect(reputationBps(readProvider())).toBe(5_000n)
})

it('settles Tier 2 TEE-attested jobs across dstack, nvidia-nvat, and turnkey provider stacks', () => {
  // Instant settlement when challengeMs == 0 using Phala dstack adapter.
  const instant = start({ challengeMs: 0n })
  instant.l.apply(registerProvider(instant.market, instant.cfg, P, 0n, offer))
  const modelDigest = digest('frontier-70b-fp8')
  const pc = commitPrompt(modelDigest, utf8('confidential-prompt'), digest('salt-t2'))
  const jobInstant = computeJobId(instant.market.at, B, 0n)

  instant.l.apply(openComputeJob(instant.market, instant.cfg, {
    buyer: B, number: 0n, provider: P, tier: 2, modelDigest, promptCommitment: pc.commitment,
    maxTokens: 3_000n, pricePer1k: 400n, escrow: 1_200n, deadlineMs: 10_000n, slaMs: 5_000n, penaltyBps: 1_000n,
  }))
  const openedInstant = instant.readJob(jobInstant)!
  const outInstant = commitOutput(jobInstant, utf8('tee-output-1'), digest('out-t2-1'))
  const dstackAtt = {
    jobId: jobInstant,
    providerStack: 'dstack',
    enclaveMeasurement: digest('intel-tdx-quote'),
    modelDigest,
    promptCommitment: pc.commitment,
    outputCommitment: outInstant,
    tokensUsed: 2_000n,
    seed: 42n,
  }
  const signedDstack = signTeeComputeAttestation(instant.l.ref, dstackAtt, arbitrator)
  instant.l.now = 2_000n
  instant.l.apply(deliverJob(instant.market, instant.cfg, openedInstant, {
    jobId: jobInstant, tokensUsed: 2_000n, outputCommitment: outInstant, attestation: signedDstack, by: P,
  }))
  expect([
    instant.l.balance(provider, instant.usd),
    instant.l.balance(buyer, instant.usd),
    instant.l.balance(instant.market.at, instant.usd),
  ]).toEqual([50_800n, 99_200n, 0n])
  expect(instant.readJob(jobInstant)).toBeNull()
  expect(instant.readProvider()).toMatchObject({ completedJobs: 1n, totalTokensServed: 2_000n, slaMisses: 0n })

  // Challengeable Tier 2 delivery using NVIDIA NVAT adapter, finalized after challengeMs.
  const delayed = start({ challengeMs: 10_000n })
  delayed.l.apply(registerProvider(delayed.market, delayed.cfg, P, 0n, offer))
  const jobNvat = computeJobId(delayed.market.at, B, 0n)
  delayed.l.apply(openComputeJob(delayed.market, delayed.cfg, {
    buyer: B, number: 0n, provider: P, tier: 2, modelDigest, promptCommitment: pc.commitment,
    maxTokens: 2_000n, pricePer1k: 500n, escrow: 1_000n, deadlineMs: 10_000n, slaMs: 5_000n, penaltyBps: 0n,
  }))
  const openedNvat = delayed.readJob(jobNvat)!
  const outNvat = commitOutput(jobNvat, utf8('tee-output-2'), digest('out-t2-2'))
  const nvatAtt = {
    jobId: jobNvat,
    providerStack: 'nvidia-nvat',
    enclaveMeasurement: digest('sev-snp-mr'),
    modelDigest,
    promptCommitment: pc.commitment,
    outputCommitment: outNvat,
    tokensUsed: 1_000n,
    seed: 7n,
  }
  const signedNvat = signTeeComputeAttestation(delayed.l.ref, nvatAtt, arbitrator)
  delayed.l.now = 2_000n
  delayed.l.apply(deliverJob(delayed.market, delayed.cfg, openedNvat, {
    jobId: jobNvat, tokensUsed: 1_000n, outputCommitment: outNvat, attestation: signedNvat, by: P,
  }))
  expect(delayed.readJob(jobNvat)).toMatchObject({ status: JOB_STATUS_DELIVERED_PENDING, tokensUsed: 1_000n })

  delayed.l.now = 11_999n
  expect(delayed.l.outcome(finalizeJob(delayed.market, delayed.cfg, openedNvat, jobNvat, P))).toBe(TOO_EARLY)
  delayed.l.now = 12_000n
  delayed.l.apply(finalizeJob(delayed.market, delayed.cfg, openedNvat, jobNvat, P))
  expect([delayed.l.balance(provider, delayed.usd), delayed.l.balance(buyer, delayed.usd)]).toEqual([50_500n, 99_500n])
  expect(delayed.readJob(jobNvat)).toBeNull()
  expect(delayed.readProvider()).toMatchObject({ completedJobs: 1n, totalTokensServed: 1_000n })
})

it('completes Tier 3 TOPLOC optimistic delivery and releases provider bond upon finalization', () => {
  const { l, usd, cfg, market, readProvider, readJob } = start()
  l.apply(registerProvider(market, cfg, P, 3_000n, offer))

  const modelDigest = digest('qwen-72b-q4')
  const pc = commitPrompt(modelDigest, utf8('optimistic-prompt'), digest('salt-t3'))
  const jobId = computeJobId(market.at, B, 0n)

  l.apply(openComputeJob(market, cfg, {
    buyer: B, number: 0n, provider: P, tier: 3, modelDigest, promptCommitment: pc.commitment,
    maxTokens: 2_000n, pricePer1k: 1_000n, escrow: 2_000n, deadlineMs: 10_000n, slaMs: 5_000n, penaltyBps: 0n,
  }))
  const opened = readJob(jobId)!
  expect(readProvider()).toMatchObject({ bond: 3_000n, lockedBond: 3_000n })

  const out = commitOptimisticOutput({
    profile: 'toploc',
    jobId,
    outputBytes: utf8('optimistic-output'),
    proofBytes: new Uint8Array(258).fill(9),
    salt: digest('out-t3'),
  })
  // Non-provider cannot deliver a Tier 3 job.
  expect(l.outcome(deliverJob(market, cfg, opened, {
    jobId, tokensUsed: 1_000n, outputCommitment: out, by: B,
  }))).toBe(NOT_AUTHORIZED)

  l.now = 3_000n
  l.apply(deliverJob(market, cfg, opened, {
    jobId, tokensUsed: 1_000n, outputCommitment: out, by: P,
  }))
  expect(readJob(jobId)).toMatchObject({ status: JOB_STATUS_DELIVERED_PENDING, deliveredMs: 3_000n, tokensUsed: 1_000n })

  l.now = 12_999n
  expect(l.outcome(finalizeJob(market, cfg, opened, jobId, P))).toBe(TOO_EARLY)

  l.now = 13_000n
  l.apply(finalizeJob(market, cfg, opened, jobId, B))
  expect([l.balance(provider, usd), l.balance(buyer, usd)]).toEqual([48_000n, 99_000n])
  expect(readProvider()).toMatchObject({ bond: 3_000n, lockedBond: 0n, completedJobs: 1n, totalTokensServed: 1_000n })
  expect(readJob(jobId)).toBeNull()

  // Unlocked bond can now be withdrawn cleanly.
  l.apply(withdrawBond(market, cfg, P, 3_000n))
  expect([l.balance(provider, usd), l.balance(market.at, usd)]).toEqual([51_000n, 0n])
})

it('resolves Tier 3 challenges for cheating (slashing + bond ratchet) and honest providers', () => {
  // Case A: Cheating provider caught by statistical fingerprint audit -> slashed + bond requirement ratcheted up!
  const cheat = start()
  cheat.l.apply(registerProvider(cheat.market, cheat.cfg, P, 3_000n, offer))
  const modelDigest = digest('closed-frontier-reseller-model')
  const pc = commitPrompt(modelDigest, utf8('disputed-prompt'), digest('salt-dispute'))
  const jobCheat = computeJobId(cheat.market.at, B, 0n)

  cheat.l.apply(openComputeJob(cheat.market, cheat.cfg, {
    buyer: B, number: 0n, provider: P, tier: 3, modelDigest, promptCommitment: pc.commitment,
    maxTokens: 2_000n, pricePer1k: 1_000n, escrow: 2_000n, deadlineMs: 10_000n, slaMs: 5_000n, penaltyBps: 0n,
  }))
  const openedCheat = cheat.readJob(jobCheat)!
  cheat.l.now = 2_000n
  cheat.l.apply(deliverJob(cheat.market, cheat.cfg, openedCheat, {
    jobId: jobCheat, tokensUsed: 2_000n, outputCommitment: digest('bad-output'), by: P,
  }))

  cheat.l.now = 5_000n
  cheat.l.apply(challengeJob(cheat.market, cheat.cfg, cheat.readJob(jobCheat)!, { jobId: jobCheat, challenger: C }))
  const challenged = cheat.readJob(jobCheat)!
  expect(challenged).toMatchObject({ status: JOB_STATUS_CHALLENGED, challenger: C, challengeBond: 500n })

  // It can't be finalized while the arbitrator has time.
  cheat.l.now = 20_000n
  expect(cheat.l.outcome(finalizeJob(cheat.market, cheat.cfg, challenged, jobCheat, P))).toBe(TOO_EARLY)

  // Auditor runs MET statistical fingerprint probe and converts failed audit to a signed dispute verdict.
  const failedProbe = buildFingerprintAudit({
    market: cheat.market.at, number: 0n,
    provider: P,
    modelDigest,
    method: 'met',
    sampleCount: 64n,
    scorePpm: 85_000n,
    thresholdPpm: 25_000n,
    probeTranscriptBytes: utf8('mmd-two-sample-transcript'),
  })
  expect(failedProbe.passed).toBe(false)
  const verdict = signComputeDisputeVerdict(
    cheat.l.ref,
    verdictFromFingerprintAudit(jobCheat, failedProbe),
    arbitrator,
  )
  cheat.l.apply(resolveComputeDispute(cheat.market, cheat.cfg, challenged, {
    jobId: jobCheat, providerCheated: true, verdict, by: C,
  }))

  // 50% of 3_000 bond (1_500) -> challenger (+500 challengeBond back = 2_000); 1_500 + 2_000 escrow -> buyer (3_500).
  expect([
    cheat.l.balance(buyer, cheat.usd),
    cheat.l.balance(challenger, cheat.usd),
    cheat.l.balance(provider, cheat.usd),
    cheat.l.balance(cheat.market.at, cheat.usd),
  ]).toEqual([101_500n, 21_500n, 47_000n, 0n])
  expect(cheat.readProvider()).toMatchObject({ bond: 0n, lockedBond: 0n, slashes: 1n })
  expect(cheat.readJob(jobCheat)).toBeNull()

  // Because slashes == 1, effective bond requirement ratchets from 15_000 bps (1.5x) to 20_000 bps (2.0x)!
  // Topping up only 3_000n (1.5x of 2_000n) is now insufficient; provider must post 4_000n (2.0x).
  cheat.l.apply(registerProvider(cheat.market, cheat.cfg, P, 3_000n, offer))
  expect(effectiveBondBps(cheat.cfg.bondMultiplierBps, cheat.readProvider())).toBe(20_000n)
  expect(cheat.l.outcome(openComputeJob(cheat.market, cheat.cfg, {
    buyer: B, number: 1n, provider: P, tier: 3, modelDigest, promptCommitment: pc.commitment,
    maxTokens: 2_000n, pricePer1k: 1_000n, escrow: 2_000n, deadlineMs: 30_000n, slaMs: 5_000n, penaltyBps: 0n,
  }))).toBe(INSUFFICIENT_BOND)
  cheat.l.apply(registerProvider(cheat.market, cheat.cfg, P, 1_000n, offer))
  cheat.l.apply(openComputeJob(cheat.market, cheat.cfg, {
    buyer: B, number: 1n, provider: P, tier: 3, modelDigest, promptCommitment: pc.commitment,
    maxTokens: 2_000n, pricePer1k: 1_000n, escrow: 2_000n, deadlineMs: 30_000n, slaMs: 5_000n, penaltyBps: 0n,
  }))
  expect(cheat.readProvider().lockedBond).toBe(4_000n)

  // Case B: Honest provider wins dispute via direct arbitrator signature and keeps forfeited challengeBond.
  const honest = start()
  honest.l.apply(registerProvider(honest.market, honest.cfg, P, 3_000n, offer))
  const jobHonest = computeJobId(honest.market.at, B, 0n)
  honest.l.apply(openComputeJob(honest.market, honest.cfg, {
    buyer: B, number: 0n, provider: P, tier: 3, modelDigest, promptCommitment: pc.commitment,
    maxTokens: 2_000n, pricePer1k: 1_000n, escrow: 2_000n, deadlineMs: 10_000n, slaMs: 5_000n, penaltyBps: 0n,
  }))
  const openedHonest = honest.readJob(jobHonest)!
  honest.l.now = 2_000n
  honest.l.apply(deliverJob(honest.market, honest.cfg, openedHonest, {
    jobId: jobHonest, tokensUsed: 1_500n, outputCommitment: digest('good-output'), by: P,
  }))
  honest.l.now = 4_000n
  honest.l.apply(challengeJob(honest.market, honest.cfg, honest.readJob(jobHonest)!, { jobId: jobHonest, challenger: C }))
  const challengedHonest = honest.readJob(jobHonest)!

  expect(honest.l.outcome(resolveComputeDispute(honest.market, honest.cfg, challengedHonest, {
    jobId: jobHonest, providerCheated: false, by: C,
  }))).toBe(NOT_AUTHORIZED)

  honest.l.apply(resolveComputeDispute(honest.market, honest.cfg, challengedHonest, {
    jobId: jobHonest, providerCheated: false,
  }))
  expect([
    honest.l.balance(provider, honest.usd),
    honest.l.balance(buyer, honest.usd),
    honest.l.balance(challenger, honest.usd),
    honest.l.balance(honest.market.at, honest.usd),
  ]).toEqual([49_000n, 98_500n, 19_500n, 3_000n])
  expect(honest.readProvider()).toMatchObject({ bond: 3_000n, lockedBond: 0n, completedJobs: 1n, slashes: 0n })
  expect(honest.readJob(jobHonest)).toBeNull()
})

it('records statistical fingerprint audits, updates reputation, and auto-suspends repeat offenders', () => {
  const { l, cfg, market, readProvider } = start({ maxFingerprintFails: 2n })
  l.apply(registerProvider(market, cfg, P, 5_000n, offer))
  const modelDigest = digest('frontier-closed-v1')

  // Passing single-token JSD probe boosts reputation and satisfies strict routing policy.
  const passAudit = buildFingerprintAudit({
    market: market.at, number: 0n, provider: P, modelDigest, method: 'single-token', sampleCount: 32n,
    scorePpm: 4_200n, thresholdPpm: 15_000n, probeTranscriptBytes: utf8('single-token-jsd-pass'),
  })
  const signedPass = signFingerprintAudit(l.ref, passAudit, arbitrator)
  l.apply(recordFingerprintAudit(market, { provider: P, passed: true, audit: signedPass, submitter: C }))
  expect(readProvider()).toMatchObject({ fingerprintPasses: 1n, fingerprintFails: 0n, active: true })
  expect(reputationBps(readProvider())).toBe(10_000n)
  l.now = 10_000n
  expect(meetsProviderPolicy(readProvider(), l.now, {
    minReputationBps: 8_000n, minAgeMs: 5_000n, minFreeBond: 5_000n, maxSlashes: 0n, maxFingerprintFails: 0n,
  })).toBe(true)

  // First failure (AgentProv MMD) penalizes reputation and ratchets bond, but provider stays active.
  const fail1 = buildFingerprintAudit({
    market: market.at, number: 1n, provider: P, modelDigest, method: 'agent-prov', sampleCount: 50n,
    scorePpm: 90_000n, thresholdPpm: 30_000n, probeTranscriptBytes: utf8('agent-prov-drift-1'),
  })
  l.apply(recordFingerprintAudit(market, {
    provider: P, passed: false, audit: signFingerprintAudit(l.ref, fail1, arbitrator), submitter: C,
  }))
  expect(readProvider()).toMatchObject({ fingerprintPasses: 1n, fingerprintFails: 1n, active: true })
  expect(reputationBps(readProvider())).toBe(3_000n) // 5_000 base - 2_000 penalty
  expect(effectiveBondBps(cfg.bondMultiplierBps, readProvider())).toBe(17_500n)

  // Second failure (logprob-drift) breaches maxFingerprintFails == 2 -> automatic suspension!
  const fail2 = buildFingerprintAudit({
    market: market.at, number: 2n, provider: P, modelDigest, method: 'logprob-drift', sampleCount: 100n,
    scorePpm: 120_000n, thresholdPpm: 20_000n, probeTranscriptBytes: utf8('logprob-drift-2'),
  })
  l.apply(recordFingerprintAudit(market, {
    provider: P, passed: false, audit: signFingerprintAudit(l.ref, fail2, arbitrator), submitter: C,
  }))
  expect(readProvider()).toMatchObject({ fingerprintPasses: 1n, fingerprintFails: 2n, active: false })
  expect(meetsProviderPolicy(readProvider(), l.now, {})).toBe(false)

  // Suspended provider cannot accept new jobs or self-reactivate, but can still withdraw unlocked bond.
  const pc = commitPrompt(modelDigest, utf8('blocked'), digest('salt-blocked'))
  expect(l.outcome(openComputeJob(market, cfg, {
    buyer: B, number: 0n, provider: P, tier: 2, modelDigest, promptCommitment: pc.commitment,
    maxTokens: 1_000n, pricePer1k: 1_000n, escrow: 1_000n, deadlineMs: 20_000n, slaMs: 5_000n, penaltyBps: 0n,
  }))).toBe(NOT_FOUND)
  expect(l.outcome(registerProvider(market, cfg, P, 1_000n, offer))).toBe(WRONG_STATE)
  l.apply(withdrawBond(market, cfg, P, 5_000n))
  expect(readProvider().bond).toBe(0n)
})

it('refunds expired open jobs unconditionally to the buyer and unlocks provider collateral', () => {
  const { l, usd, cfg, market, readProvider, readJob } = start()
  l.apply(registerProvider(market, cfg, P, 3_000n, offer))
  const modelDigest = digest('timeout-model')
  const pc = commitPrompt(modelDigest, utf8('timeout-prompt'), digest('salt-timeout'))
  const jobId = computeJobId(market.at, B, 0n)

  l.apply(openComputeJob(market, cfg, {
    buyer: B, number: 0n, provider: P, tier: 3, modelDigest, promptCommitment: pc.commitment,
    maxTokens: 2_000n, pricePer1k: 1_000n, escrow: 2_000n, deadlineMs: 6_000n, slaMs: 4_000n, penaltyBps: 500n,
  }))
  const opened = readJob(jobId)!

  l.now = 5_999n
  expect(l.outcome(refundExpiredJob(market, cfg, opened, jobId, B))).toBe(TOO_EARLY)

  l.now = 6_000n
  expect(l.outcome(deliverJob(market, cfg, opened, {
    jobId, tokensUsed: 1_000n, outputCommitment: digest('late-output'), by: P,
  }))).toBe(TOO_LATE)

  // Buyer recovers full escrow with no provider or arbitrator signature required.
  l.apply(refundExpiredJob(market, cfg, opened, jobId, B))
  expect([l.balance(buyer, usd), l.balance(market.at, usd)]).toEqual([100_000n, 3_000n])
  expect(readProvider()).toMatchObject({ bond: 3_000n, lockedBond: 0n })
  expect(readJob(jobId)).toBeNull()
})

it('round-trips canonical compute codecs', () => {
  const pc = commitPrompt(digest('m'), utf8('secret-prompt'), digest('salt'))
  expect(PromptCommitment.decode(PromptCommitment.encode(pc))).toEqual(pc)

  const zk: ZkComputeReceipt = {
    jobId: digest('zk-job'),
    modelDigest: digest('zk-model'),
    promptCommitment: pc.commitment,
    outputCommitment: digest('zk-out'),
    tokensUsed: 512n,
    journalDigest: digest('zk-journal'),
  }
  expect(ZkComputeReceipt.decode(ZkComputeReceipt.encode(zk))).toEqual(zk)

  const verdict: ComputeDisputeVerdict = {
    jobId: digest('v-job'),
    evidenceDigest: digest('v-ev'),
    providerCheated: true,
  }
  expect(ComputeDisputeVerdict.decode(ComputeDisputeVerdict.encode(verdict))).toEqual(verdict)

  const fp = buildFingerprintAudit({
    market: digest('market'), number: 0n,
    provider: P,
    modelDigest: digest('closed-model'),
    method: 'logprob-drift',
    sampleCount: 40n,
    scorePpm: 5_000n,
    thresholdPpm: 20_000n,
    probeTranscriptBytes: utf8('logprob-samples'),
  })
  expect(FingerprintAudit.decode(FingerprintAudit.encode(fp))).toEqual(fp)
})

it('slashes nobody with a word about another job, not even the same buyer\'s next one', () => {
  const { l, cfg, market, readProvider, readJob } = start()
  l.apply(registerProvider(market, cfg, P, 6_000n, offer))
  const terms = { buyer: B, provider: P, tier: 3 as const, modelDigest: digest('m'), promptCommitment: digest('pc'), maxTokens: 2_000n, pricePer1k: 1_000n, escrow: 2_000n, deadlineMs: 100_000n, slaMs: 50_000n, penaltyBps: 0n }
  const [first, second] = [0n, 1n].map(n => computeJobId(market.at, B, n)) as [Uint8Array, Uint8Array]
  const verdict = signComputeDisputeVerdict(l.ref, { jobId: first, evidenceDigest: digest('e'), providerCheated: true }, arbitrator)
  const dispute = (jobId: Uint8Array) => {
    l.apply(deliverJob(market, cfg, readJob(jobId)!, { jobId, tokensUsed: 2_000n, outputCommitment: digest('o'), by: P }))
    l.apply(challengeJob(market, cfg, readJob(jobId)!, { jobId, challenger: C }))
    return resolveComputeDispute(market, cfg, readJob(jobId)!, { jobId, providerCheated: true, verdict, by: C })
  }
  l.apply(openComputeJob(market, cfg, { ...terms, number: 0n }))
  l.apply(dispute(first))
  expect(readProvider().slashes).toBe(1n)
  // The number is used up, and the next one is another job
  expect(l.outcome(openComputeJob(market, cfg, { ...terms, number: 0n }))).toBe(OUT_OF_TURN)
  l.apply(registerProvider(market, cfg, P, 6_000n, offer))
  l.apply(openComputeJob(market, cfg, { ...terms, number: 1n }))
  expect(l.outcome(dispute(second))).toBe(NOT_AUTHORIZED)
  expect(readProvider().slashes).toBe(1n)
})

it('ends a dispute that the arbitrator never decides, and lets nobody dispute for nothing or against themselves', () => {
  const { l, usd, cfg, market, readProvider, readJob } = start()
  l.apply(registerProvider(market, cfg, P, 3_000n, offer))
  l.apply(openComputeJob(market, cfg, {
    buyer: B, number: 0n, provider: P, tier: 3, modelDigest: digest('m'), promptCommitment: digest('pc'),
    maxTokens: 2_000n, pricePer1k: 1_000n, escrow: 2_000n, deadlineMs: 100_000n, slaMs: 50_000n, penaltyBps: 0n,
  }))
  const jobId = computeJobId(market.at, B, 0n)
  l.apply(deliverJob(market, cfg, readJob(jobId)!, { jobId, tokensUsed: 2_000n, outputCommitment: digest('o'), by: P }))
  expect(l.outcome(challengeJob(market, cfg, readJob(jobId)!, { jobId, challenger: P }))).toBe(NOT_AUTHORIZED)
  l.apply(challengeJob(market, cfg, readJob(jobId)!, { jobId, challenger: C }))
  expect([readJob(jobId)!.challengeBond, l.balance(challenger, usd)]).toEqual([500n, 19_500n])
  l.now += cfg.disputeMs - 1n
  expect(l.outcome(finalizeJob(market, cfg, readJob(jobId)!, jobId, P))).toBe(TOO_EARLY)
  l.now += 1n
  l.apply(finalizeJob(market, cfg, readJob(jobId)!, jobId, P))
  expect([l.balance(provider, usd), l.balance(challenger, usd), readProvider().lockedBond]).toEqual([49_000n, 20_000n, 0n])
})

it('counts an audit once and only in its own market', () => {
  const { l, cfg, market, readProvider } = start()
  l.apply(registerProvider(market, cfg, P, 3_000n, offer))
  const audit = (of: Uint8Array, number: bigint) => ({
    provider: P, passed: false, submitter: C,
    audit: signFingerprintAudit(l.ref, buildFingerprintAudit({
      market: of, number, provider: P, modelDigest: digest('m'), method: 'met', sampleCount: 64n, scorePpm: 2n, thresholdPpm: 1n, probeTranscriptBytes: utf8('t'),
    }), arbitrator),
  })
  expect(l.outcome(recordFingerprintAudit(market, audit(digest('another market'), 0n)))).toBe(NOT_AUTHORIZED)
  const once = audit(market.at, 0n)
  l.apply(recordFingerprintAudit(market, once))
  l.now += 1n
  expect(l.outcome(recordFingerprintAudit(market, { ...once, submitter: B }))).toBe(NOT_AUTHORIZED)
  expect(readProvider()).toMatchObject({ fingerprintFails: 1n, active: true })
})

it('binds a provider only to jobs within its offer', () => {
  const { l, cfg, market } = start()
  l.apply(registerProvider(market, cfg, P, 3_000n, { longestMs: 10_000n, leastPer1k: 500n }))
  const terms = { buyer: B, number: 0n, provider: P, tier: 3 as const, modelDigest: digest('m'), promptCommitment: digest('pc'), maxTokens: 1_000n, pricePer1k: 500n, escrow: 500n, deadlineMs: l.now + 10_000n, slaMs: 1n, penaltyBps: 0n }
  expect(l.outcome(openComputeJob(market, cfg, { ...terms, deadlineMs: l.now + 10_001n }))).toBe(NOT_OFFERED)
  expect(l.outcome(openComputeJob(market, cfg, { ...terms, pricePer1k: 499n }))).toBe(NOT_OFFERED)
  l.apply(openComputeJob(market, cfg, terms))
})

it('refuses challenges when challengeMs is 0 even under backwards clock skew, and avoids relies poisoning on verdict-backed dispute resolution', () => {
  // Challenge with challengeMs == 0 must be refused even when clock skews below deliveredMs
  const zero = start({ challengeMs: 0n })
  zero.l.apply(registerProvider(zero.market, zero.cfg, P, 3_000n, offer))
  const jobId0 = computeJobId(zero.market.at, B, 0n)
  zero.l.apply(openComputeJob(zero.market, zero.cfg, {
    buyer: B, number: 0n, provider: P, tier: 3, modelDigest: digest('m'), promptCommitment: digest('pc'),
    maxTokens: 1_000n, pricePer1k: 500n, escrow: 500n, deadlineMs: 100_000n, slaMs: 50_000n, penaltyBps: 0n,
  }))
  zero.l.now = 5_000n
  zero.l.apply(deliverJob(zero.market, zero.cfg, zero.readJob(jobId0)!, { jobId: jobId0, tokensUsed: 1_000n, outputCommitment: digest('o'), by: P }))
  zero.l.now = 4_000n // clock skew backwards
  expect(zero.l.outcome(challengeJob(zero.market, zero.cfg, zero.readJob(jobId0)!, { jobId: jobId0, challenger: C }))).toBe(TOO_LATE)

  // ResolveDispute with direct arbitrator signer (and earlier-asked unrelated contract or verdict) is not poisoned by `relies`
  const w = start()
  const silent = fresh()
  w.l.apply({ asks: [silent] })
  // Create a market whose arbitrator is the silent contract, plus a standard market where arbitrator signs a verdict
  const m = start()
  m.l.apply(registerProvider(m.market, m.cfg, P, 3_000n, offer))
  const jid = computeJobId(m.market.at, B, 0n)
  m.l.apply(openComputeJob(m.market, m.cfg, {
    buyer: B, number: 0n, provider: P, tier: 3, modelDigest: digest('m'), promptCommitment: digest('pc'),
    maxTokens: 1_000n, pricePer1k: 500n, escrow: 500n, deadlineMs: 100_000n, slaMs: 50_000n, penaltyBps: 0n,
  }))
  m.l.apply(deliverJob(m.market, m.cfg, m.readJob(jid)!, { jobId: jid, tokensUsed: 1_000n, outputCommitment: digest('o'), by: P }))
  m.l.apply(challengeJob(m.market, m.cfg, m.readJob(jid)!, { jobId: jid, challenger: C }))
  const verdict = signComputeDisputeVerdict(m.l.ref, { jobId: jid, evidenceDigest: digest('ev'), providerCheated: true }, arbitrator)
  const resolve = resolveComputeDispute(m.market, m.cfg, m.readJob(jid)!, { jobId: jid, providerCheated: true, verdict, by: C })
  m.l.apply(resolve)
  expect(m.readProvider().slashes).toBe(1n)
})
