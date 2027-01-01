import { equalBytes, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import {
  acting,
  AGENT_KEY,
  agentSpend,
  AgentState,
  AuctionRound,
  auctionRoundKey,
  buildFingerprintAudit,
  challengeJob,
  clearAuctionRound,
  commitAuctionBid,
  commitOptimisticOutput,
  commitOutput,
  commitPrompt,
  computeJobId,
  ComputeJob,
  ComputeMarketConfig,
  ComputeProvider,
  deliverJob,
  distributeSurplus,
  effectiveBondBps,
  enactAmendment,
  finalizeJob,
  fundAgent,
  GOVERNANCE_KEY,
  GovernanceState,
  graduateAgent,
  group,
  guardianPause,
  jobKey,
  killAgent,
  meetsProviderPolicy,
  newAccount,
  newAgent,
  newComputeMarket,
  newSolverAuction,
  openAuctionRound,
  openComputeJob,
  proposeAmendment,
  providerKey,
  recordFingerprintAudit,
  refillCompute,
  registerProvider,
  reputationBps,
  resolveComputeDispute,
  revealAuctionBid,
  rules,
  signComputeDisputeVerdict,
  signFingerprintAudit,
  signTeeComputeAttestation,
  verdictFromFingerprintAudit,
  type ProviderOffer,
  type Contract,
} from '@chronolog-ledger/kit'
import { program, TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import {
  benchKey,
  BenchmarkHubConfig,
  BenchmarkRecord,
  createBenchmark,
  keyCommitmentOf,
  newBenchmarkHub,
  recordZkScore,
  revealBenchmarkKey,
  signZkScoreStatement,
  submitEval,
} from '../benchmark-demo/benchmark.js'

/**
 * Five contracts of this repository in one story, run by the ledger's rules on a `TestLedger`:
 * - `account.wasm`: a person's account that two devices decide about together
 * - `agent.wasm`: an agent's treasury with a reserve, a list of compute providers and a stop for its owner
 * - `compute.wasm`: a market for compute with bonds, disputes, audits and suspension
 * - `benchmark.wasm`: a benchmark on private tasks, whose prize is paid against the key
 * - `solver_auction.wasm`: an auction with sealed bids and one price for all
 *
 * What the providers, the auditor and the prover say is made up here and signed with test keys: no model runs, no
 * confidential machine attests and no zero-knowledge proof is checked. The story shows who is paid and who is refused.
 */

export interface AutonomousEconomyReport {
  readonly initialTotalUsd: bigint
  readonly initialTotalTok: bigint
  readonly finalTotalUsd: bigint
  readonly finalTotalTok: bigint
  readonly humanVaultFinalUsd: bigint
  readonly agentTreasuryFinalUsd: bigint
  readonly agentFinalUsd: bigint
  readonly agentFinalTok: bigint
  readonly rivalBidderFinalTok: bigint
  readonly providerA: ComputeProvider
  readonly providerB: ComputeProvider
  readonly providerAReputationBps: bigint
  readonly providerBEffectiveBondBps: bigint
  readonly providerAMeetsPolicy: boolean
  readonly providerBMeetsPolicy: boolean
  readonly benchmarkRevealedKeyMatches: boolean
  readonly benchmarkBestScorePpm: bigint
  readonly auctionClearingPriceMicroUsd: bigint
  readonly agentFrozenAfterKill: boolean
  readonly guards: {
    readonly singleDeviceCreateRefused: string
    readonly ratchetedBondRefused: string
    readonly suspendedProviderRefused: string
    readonly rogueComputeRefillRefused: string
    readonly wrongBenchmarkKeyRefused: string
    readonly agentSelfKillRefused: string
    readonly singleDeviceKillRefused: string
    readonly postKillSpendRefused: string
    readonly postKillRefillRefused: string
  }
}

const digest = (label: string): Uint8Array => sha256(utf8(`autonomous-economy/${label}`))

type Person = ReturnType<typeof testSigner>

/** Executes the full 5-stage autonomous economy scenario on a live `TestLedger`. */
export function runAutonomousEconomyScenario(): AutonomousEconomyReport {
  const [
    devicePhone,
    deviceHardware,
    agentKey,
    providerA,
    providerB,
    auditor,
    challenger,
    curator,
    auctionSeller,
    rivalBidder,
  ] = [
    'civ-device-phone',
    'civ-device-hardware',
    'civ-agent-key',
    'civ-provider-a',
    'civ-provider-b',
    'civ-auditor',
    'civ-challenger',
    'civ-curator',
    'civ-auction-seller',
    'civ-rival-bidder',
  ].map(testSigner) as [
    Person, Person, Person, Person, Person, Person, Person, Person, Person, Person,
  ]

  const D1 = devicePhone.principalId
  const D2 = deviceHardware.principalId
  const AG = agentKey.principalId
  const PA = providerA.principalId
  const PB = providerB.principalId
  const AUD = auditor.principalId
  const CH = challenger.principalId
  const CUR = curator.principalId
  const SEL = auctionSeller.principalId
  const RB = rivalBidder.principalId

  const everyone: Person[] = [
    devicePhone, deviceHardware, agentKey, providerA, providerB,
    auditor, challenger, curator, auctionSeller, rivalBidder,
  ]

  const accountProg = program('account')
  const agentProg = program('agent')
  const computeProg = program('compute')
  const auctionProg = program('solver_auction')
  const benchmarkProg = program('benchmark')

  const probe = new TestLedger(everyone)
  const usd = probe.asset(devicePhone, 'usd')
  const tok = probe.asset(auctionSeller, 'gpu-credit')

  const INITIAL_USD = 50_000n
  const INITIAL_TOK = 1_000n

  const ledger = new TestLedger(everyone, {
    assets: [usd, tok],
    accounts: [
      { owner: D1, resourceId: usd.resourceId, amount: 20_000n },
      { owner: PA, resourceId: usd.resourceId, amount: 10_000n },
      { owner: PB, resourceId: usd.resourceId, amount: 10_000n },
      { owner: CH, resourceId: usd.resourceId, amount: 3_000n },
      { owner: CUR, resourceId: usd.resourceId, amount: 5_000n },
      { owner: RB, resourceId: usd.resourceId, amount: 2_000n },
      { owner: SEL, resourceId: tok.resourceId, amount: INITIAL_TOK },
    ],
  })
  ledger.now = 10_000n

  // -------------------------------------------------------------------------
  // Stage 1: 2-of-2 Multi-Device Human Vault (`account.wasm`) + Agent Treasury (`agent.wasm`)
  // -------------------------------------------------------------------------
  const vaultAsk = newAccount(accountProg.id, rules(group(2, D1, D2)))
  const [vaultId] = ledger.apply({
    asks: [vaultAsk],
    gives: [{ from: { owner: D1, resourceId: usd.resourceId }, amount: 20_000n, to: vaultAsk }],
  })
  const humanVault: Contract = { at: vaultId!, program: accountProg.id }

  const agentConstitution = {
    owner: humanVault.at,
    agent: AG,
    asset: usd.resourceId,
    computeProviders: [PA],
    verifiers: [AUD],
    longestTaskMs: 10_000n,
    minRunwayReserve: 1_500n,
    maxPerTx: 2_000n,
    maxEpochDrawdown: 3_500n,
    maxComputePerEpoch: 1_500n,
    epochMs: 10_000n,
  } as const

  // 1-of-2 device cannot authorize creating the agent treasury
  const singleDeviceCreateRefused = ledger.outcome(newAgent(agentProg.id, {
    ...agentConstitution,
    by: { accounts: [acting(humanVault, { signers: [D1] })] },
  }))

  // 2-of-2 human devices create agentTreasury and capitalize it with 5_000n USD from humanVault
  const [agentId] = ledger.apply(newAgent(agentProg.id, {
    ...agentConstitution,
    by: { accounts: [acting(humanVault, { signers: [D1, D2] })] },
  }))
  const agentTreasury: Contract = { at: agentId!, program: agentProg.id }
  ledger.apply(fundAgent(agentTreasury, usd.resourceId, acting(humanVault, { signers: [D1, D2] }), 5_000n))

  // -------------------------------------------------------------------------
  // Stage 2: Compute Market (`compute.wasm`) — Register Honest Provider A & Dishonest Provider B
  // -------------------------------------------------------------------------
  const computeCfg: ComputeMarketConfig = {
    asset: usd.resourceId,
    arbitrator: AUD,
    challengeMs: 10_000n,
    disputeMs: 50_000n,
    challengeBondBps: 2_500n,
    bondMultiplierBps: 15_000n,
    challengerBps: 5_000n,
    maxFingerprintFails: 2n,
  }
  const [marketId] = ledger.apply(newComputeMarket(computeProg.id, computeCfg, AUD))
  const computeMarket: Contract = { at: marketId!, program: computeProg.id }

  const readProvider = (who: Uint8Array): ComputeProvider =>
    ComputeProvider.decode(ledger.state.said(computeMarket.at, providerKey(who))!)
  const readJob = (jobId: Uint8Array): ComputeJob =>
    ComputeJob.decode(ledger.state.said(computeMarket.at, jobKey(jobId))!)

  const standardOffer: ProviderOffer = { longestMs: 1_000_000n, leastPer1k: 0n }

  // Provider A (honest dstack/TOPLOC) posts 4_000n bond; Provider B (quantized reseller) posts 3_000n bond
  ledger.apply(registerProvider(computeMarket, computeCfg, PA, 4_000n, standardOffer))
  ledger.apply(registerProvider(computeMarket, computeCfg, PB, 3_000n, standardOffer))

  // -------------------------------------------------------------------------
  // Stage 3: Statistical Fingerprint Audit Catching Provider B (Slash + Ratchet + Auto-Suspend)
  //          & Honest Provider A Delivery Building Sticky On-Log Reputation
  // -------------------------------------------------------------------------
  const modelB = digest('frontier-closed-api-v2')
  const promptB = commitPrompt(modelB, utf8('quantization-audit-probe-prompt'), digest('salt-b'))
  const jobB = computeJobId(computeMarket.at, CUR, 0n)

  ledger.apply(openComputeJob(computeMarket, computeCfg, {
    buyer: CUR,
    number: 0n,
    provider: PB,
    tier: 3,
    modelDigest: modelB,
    promptCommitment: promptB.commitment,
    maxTokens: 2_000n,
    pricePer1k: 1_000n,
    escrow: 2_000n,
    deadlineMs: ledger.now + 10_000n,
    slaMs: 5_000n,
    penaltyBps: 0n,
  }))
  const openedJobB = readJob(jobB)

  ledger.now += 2_000n
  ledger.apply(deliverJob(computeMarket, computeCfg, openedJobB, {
    jobId: jobB,
    tokensUsed: 2_000n,
    outputCommitment: commitOutput(jobB, utf8('silently-quantized-4bit-output'), digest('out-b')),
    by: PB,
  }))

  ledger.now += 1_000n
  ledger.apply(challengeJob(computeMarket, computeCfg, readJob(jobB), {
    jobId: jobB,
    challenger: CH,
  }))
  const challengedJobB = readJob(jobB)

  // Auditor runs MET statistical fingerprint probe -> fails -> slashes Provider B's 3_000n bond
  const auditFail1 = buildFingerprintAudit({
    market: computeMarket.at,
    number: 0n,
    provider: PB,
    modelDigest: modelB,
    method: 'met',
    sampleCount: 64n,
    scorePpm: 92_000n,
    thresholdPpm: 25_000n,
    probeTranscriptBytes: utf8('met-two-sample-quantization-transcript-1'),
  })
  const verdictB = signComputeDisputeVerdict(
    ledger.ref,
    verdictFromFingerprintAudit(jobB, auditFail1),
    auditor,
  )
  ledger.apply(resolveComputeDispute(computeMarket, computeCfg, challengedJobB, {
    jobId: jobB,
    providerCheated: true,
    verdict: verdictB,
    by: CH,
  }))

  // Collateral ratchet: 1 slash raised PB's multiplier from 15_000 bps (1.5x) to 20_000 bps (2.0x)
  ledger.apply(registerProvider(computeMarket, computeCfg, PB, 3_000n, standardOffer))
  const ratchetedBondRefused = ledger.outcome(openComputeJob(computeMarket, computeCfg, {
    buyer: CUR,
    number: 1n,
    provider: PB,
    tier: 3,
    modelDigest: modelB,
    promptCommitment: promptB.commitment,
    maxTokens: 2_000n,
    pricePer1k: 1_000n,
    escrow: 2_000n,
    deadlineMs: ledger.now + 10_000n,
    slaMs: 5_000n,
    penaltyBps: 0n,
  }))

  // Record 2 failed statistical fingerprint audits -> auto-suspends Provider B (maxFingerprintFails = 2)
  ledger.apply(recordFingerprintAudit(computeMarket, {
    provider: PB,
    passed: false,
    audit: signFingerprintAudit(ledger.ref, auditFail1, auditor),
    submitter: CH,
  }))
  const auditFail2 = buildFingerprintAudit({
    market: computeMarket.at,
    number: 1n,
    provider: PB,
    modelDigest: modelB,
    method: 'logprob-drift',
    sampleCount: 100n,
    scorePpm: 115_000n,
    thresholdPpm: 20_000n,
    probeTranscriptBytes: utf8('logprob-drift-quantization-transcript-2'),
  })
  ledger.apply(recordFingerprintAudit(computeMarket, {
    provider: PB,
    passed: false,
    audit: signFingerprintAudit(ledger.ref, auditFail2, auditor),
    submitter: CH,
  }))

  // Suspended Provider B cannot accept new jobs
  const suspendedProviderRefused = ledger.outcome(openComputeJob(computeMarket, computeCfg, {
    buyer: CUR,
    number: 1n,
    provider: PB,
    tier: 2,
    modelDigest: modelB,
    promptCommitment: promptB.commitment,
    maxTokens: 1_000n,
    pricePer1k: 1_000n,
    escrow: 1_000n,
    deadlineMs: ledger.now + 10_000n,
    slaMs: 5_000n,
    penaltyBps: 0n,
  }))

  // Honest Provider A passes statistical audit and completes a Tier 3 TOPLOC job on time
  const modelA = digest('open-frontier-72b-fp8')
  const auditPassA = buildFingerprintAudit({
    market: computeMarket.at,
    number: 0n,
    provider: PA,
    modelDigest: modelA,
    method: 'single-token',
    sampleCount: 32n,
    scorePpm: 3_800n,
    thresholdPpm: 15_000n,
    probeTranscriptBytes: utf8('single-token-jsd-honest-provider-a'),
  })
  ledger.apply(recordFingerprintAudit(computeMarket, {
    provider: PA,
    passed: true,
    audit: signFingerprintAudit(ledger.ref, auditPassA, auditor),
    submitter: CH,
  }))

  const jobAToploc = computeJobId(computeMarket.at, CUR, 1n)
  const promptAToploc = commitPrompt(modelA, utf8('toploc-training-eval-prompt'), digest('salt-a-toploc'))
  ledger.apply(openComputeJob(computeMarket, computeCfg, {
    buyer: CUR,
    number: 1n,
    provider: PA,
    tier: 3,
    modelDigest: modelA,
    promptCommitment: promptAToploc.commitment,
    maxTokens: 1_000n,
    pricePer1k: 1_000n,
    escrow: 1_000n,
    deadlineMs: ledger.now + 10_000n,
    slaMs: 5_000n,
    penaltyBps: 500n,
  }))
  const openedAToploc = readJob(jobAToploc)
  ledger.now += 2_000n
  ledger.apply(deliverJob(computeMarket, computeCfg, openedAToploc, {
    jobId: jobAToploc,
    tokensUsed: 1_000n,
    outputCommitment: commitOptimisticOutput({
      profile: 'toploc',
      jobId: jobAToploc,
      outputBytes: utf8('verified-toploc-output'),
      proofBytes: new Uint8Array(258).fill(7),
      salt: digest('salt-a-toploc-out'),
    }),
    by: PA,
  }))
  ledger.now += computeCfg.challengeMs
  ledger.apply(finalizeJob(computeMarket, computeCfg, openedAToploc, jobAToploc, PA))

  // -------------------------------------------------------------------------
  // Stage 4: Autonomous Agent Operations
  //   4a. Reputation-Gated Compute Runway & Tier 2 `dstack` Job
  //   4b. Mode B Atomic Key-Reveal Private-Task Benchmark (`benchmark.wasm`)
  //   4c. Anti-MEV Uniform-Clearing Batch Auction (`solver_auction.wasm`)
  // -------------------------------------------------------------------------
  const providerPolicy = {
    minReputationBps: 9_000n,
    minAgeMs: 5_000n,
    minFreeBond: 4_000n,
    maxSlashes: 0n,
    maxFingerprintFails: 0n,
  } as const
  const providerAMeetsPolicy = meetsProviderPolicy(readProvider(PA), ledger.now, providerPolicy)
  const providerBMeetsPolicy = meetsProviderPolicy(readProvider(PB), ledger.now, providerPolicy)

  // Agent treasury rejects compute refills to unallowlisted rogue Provider B
  const rogueComputeRefillRefused = ledger.outcome(refillCompute(agentTreasury, usd.resourceId, AG, PB, 200n))

  // Agent draws 300n from its dedicated compute runway to allowlisted Provider A,
  // and 1_200n operational working capital (preserving minRunwayReserve = 1_500n)
  ledger.apply(refillCompute(agentTreasury, usd.resourceId, AG, PA, 300n))
  ledger.apply(agentSpend(agentTreasury, usd.resourceId, AG, AG, 1_200n))

  // Agent opens & settles a verified Tier 2 `dstack` confidential inference job with Provider A
  const jobADstack = computeJobId(computeMarket.at, AG, 0n)
  const promptADstack = commitPrompt(modelA, utf8('agent-research-synthesis-prompt'), digest('salt-a-dstack'))
  ledger.apply(openComputeJob(computeMarket, computeCfg, {
    buyer: AG,
    number: 0n,
    provider: PA,
    tier: 2,
    modelDigest: modelA,
    promptCommitment: promptADstack.commitment,
    maxTokens: 2_000n,
    pricePer1k: 500n,
    escrow: 1_000n,
    deadlineMs: ledger.now + 10_000n,
    slaMs: 5_000n,
    penaltyBps: 1_000n,
  }))
  const openedADstack = readJob(jobADstack)
  ledger.now += 1_500n
  const dstackOutputCommit = commitOutput(jobADstack, utf8('dstack-attested-research-weights'), digest('out-dstack'))
  const dstackAtt = {
    jobId: jobADstack,
    providerStack: 'dstack',
    enclaveMeasurement: digest('dstack-tdx-h100-measurement-a'),
    modelDigest: modelA,
    promptCommitment: promptADstack.commitment,
    outputCommitment: dstackOutputCommit,
    tokensUsed: 1_600n,
    seed: 2026n,
  }
  ledger.apply(deliverJob(computeMarket, computeCfg, openedADstack, {
    jobId: jobADstack,
    tokensUsed: 1_600n,
    outputCommitment: dstackOutputCommit,
    attestation: signTeeComputeAttestation(ledger.ref, dstackAtt, auditor),
    by: PA,
  }))
  ledger.now += computeCfg.challengeMs
  ledger.apply(finalizeJob(computeMarket, computeCfg, openedADstack, jobADstack, AG))

  // 4b. Curator's Private-Task Benchmark (`benchmark.wasm`) — Mode B Atomic Key-Reveal Fair Exchange
  const benchCfg: BenchmarkHubConfig = {
    asset: usd.resourceId,
    proofVerifier: AUD,
    revealWindowMs: 3_600_000n,
  }
  const [hubId] = ledger.apply(newBenchmarkHub(benchmarkProg.id, benchCfg, CUR))
  const benchmarkHub: Contract = { at: hubId!, program: benchmarkProg.id }
  const readBench = (id: Uint8Array): BenchmarkRecord =>
    BenchmarkRecord.decode(ledger.state.said(benchmarkHub.at, benchKey(id))!)

  const benchId = digest('bench-autonomous-research-v1')
  const suiteRoot = digest('private-holdout-suite-v1')
  const evaluatorRef = digest('deterministic-wasi-eval-v1')
  ledger.apply(createBenchmark(benchmarkHub, benchCfg, {
    benchId,
    sponsor: CUR,
    bounty: 2_000n,
    queryFee: 50n,
    suiteRoot,
    evaluatorRef,
    maxFuel: 5_000_000n,
    maxQueries: 3,
    thresholdPpm: 700_000n,
    targetPpm: 1_000_000n,
    minImprovementPpm: 50_000n,
    deadlineMs: ledger.now + 86_400_000n,
  }))

  const secretKey = sha256(utf8('agent-private-model-aes256-key'))
  const subId = digest('sub-agent-mode-b-1')
  const candidateRef = digest('agent-encrypted-model-artifact-1')
  ledger.apply(submitEval(benchmarkHub, benchCfg, readBench(benchId), {
    subId,
    benchId,
    author: AG,
    candidateRef,
    keyCommitment: keyCommitmentOf(secretKey),
  }))

  // What the auditor signs once it has checked a proof of the run (`provedScore` in ../benchmark-demo/run.ts, where a real one is checked)
  const zkScore = { subId, benchId, fuelUsed: 1_450_000n, scorePpm: 900_000n, suiteRoot, candidateRef, evaluatorRef, keyCommitment: keyCommitmentOf(secretKey) }
  ledger.apply(recordZkScore(benchmarkHub, benchCfg, {
    subId,
    benchId,
    scorePpm: zkScore.scorePpm,
    fuelUsed: zkScore.fuelUsed,
    statement: signZkScoreStatement(ledger.ref, zkScore, [auditor]),
    caller: CUR,
  }))

  // Wrong decryption key is refused before atomic fair exchange
  const wrongBenchmarkKeyRefused = ledger.outcome(revealBenchmarkKey(benchmarkHub, benchCfg, {
    benchId,
    secretKey: utf8('forged-key'),
    winner: AG,
    caller: AG,
  }))

  // Valid key reveal atomically publishes secretKey on-log and transfers 1_800n bounty to AG
  ledger.apply(revealBenchmarkKey(benchmarkHub, benchCfg, {
    benchId,
    secretKey,
    winner: AG,
    caller: AG,
  }))
  const benchFinal = readBench(benchId)
  const benchmarkRevealedKeyMatches = benchFinal.revealedKey !== null && equalBytes(benchFinal.revealedKey, secretKey)

  // Agent recycles 1_000n of earned benchmark revenue back into its sovereign treasury
  ledger.apply(fundAgent(agentTreasury, usd.resourceId, AG, 1_000n))

  // 4c. Anti-MEV Commit-Reveal Uniform Batch Auction (`solver_auction.wasm`)
  const [auctionId] = ledger.apply(newSolverAuction(auctionProg.id, SEL))
  const solverAuction: Contract = { at: auctionId!, program: auctionProg.id }
  const roundId = digest('gpu-credit-batch-round-1')
  const commitEndMs = ledger.now + 5_000n
  const revealEndMs = ledger.now + 10_000n
  const readRound = (): AuctionRound =>
    AuctionRound.decode(ledger.state.said(solverAuction.at, auctionRoundKey(roundId))!)

  ledger.apply(openAuctionRound(solverAuction, {
    roundId,
    seller: SEL,
    sellAsset: tok.resourceId,
    payAsset: usd.resourceId,
    supply: 100n,
    commitEndMs,
    revealEndMs,
    reservePrice: 2_000_000n,
    forfeit: 10n,
  }))

  // Agent bids 3.00 USD/TOK for 60 TOK; rival bids 2.50 USD/TOK for 50 TOK
  const referencePriceMicroUsd = 2_500_000n
  const agentBidPrice = referencePriceMicroUsd + 500_000n
  const rivalBidPrice = referencePriceMicroUsd
  const agentBidSalt = digest('salt-bid-agent')
  const rivalBidSalt = digest('salt-bid-rival')

  ledger.apply(commitAuctionBid(solverAuction, {
    roundId,
    round: readRound(),
    bidder: AG,
    bid: { maxPriceNum: agentBidPrice, quantity: 60n, salt: agentBidSalt },
    deposit: 200n,
  }))
  ledger.apply(commitAuctionBid(solverAuction, {
    roundId,
    round: readRound(),
    bidder: RB,
    bid: { maxPriceNum: rivalBidPrice, quantity: 50n, salt: rivalBidSalt },
    deposit: 150n,
  }))

  ledger.now = commitEndMs + 1_000n
  ledger.apply(revealAuctionBid(solverAuction, {
    roundId,
    bidder: AG,
    maxPriceNum: agentBidPrice,
    quantity: 60n,
    salt: agentBidSalt,
  }))
  ledger.apply(revealAuctionBid(solverAuction, {
    roundId,
    bidder: RB,
    maxPriceNum: rivalBidPrice,
    quantity: 50n,
    salt: rivalBidSalt,
  }))

  ledger.now = revealEndMs
  const roundBefore = readRound()
  ledger.apply(clearAuctionRound(solverAuction, roundId, roundBefore, AUD))
  const roundAfter = readRound()

  // -------------------------------------------------------------------------
  // Stage 5: Unconditional Owner KillSwitch (`killAgent`) & Exact Global Conservation
  // -------------------------------------------------------------------------
  const agentSelfKillRefused = ledger.outcome(killAgent(agentTreasury, usd.resourceId, AG, AG))
  const singleDeviceKillRefused = ledger.outcome(
    killAgent(agentTreasury, usd.resourceId, { accounts: [acting(humanVault, { signers: [D1] })] }, humanVault.at),
  )

  // 2-of-2 human owner triggers KillSwitch -> immediately freezes agent and recovers all 4_500n back to humanVault
  ledger.apply(
    killAgent(agentTreasury, usd.resourceId, { accounts: [acting(humanVault, { signers: [D1, D2] })] }, humanVault.at),
  )

  const postKillSpendRefused = ledger.outcome(agentSpend(agentTreasury, usd.resourceId, AG, AG, 1n))
  const postKillRefillRefused = ledger.outcome(refillCompute(agentTreasury, usd.resourceId, AG, PA, 1n))
  const finalAgentState = AgentState.decode(ledger.state.said(agentTreasury.at, AGENT_KEY)!)

  // Exact global conservation across every single principal and contract on the ledger
  const allHolders: readonly Uint8Array[] = [
    D1, D2, AG, PA, PB, AUD, CH, CUR, SEL, RB,
    humanVault.at,
    agentTreasury.at,
    computeMarket.at,
    benchmarkHub.at,
    solverAuction.at,
  ]
  const finalTotalUsd = allHolders.reduce((sum, who) => sum + ledger.balance(who, usd), 0n)
  const finalTotalTok = allHolders.reduce((sum, who) => sum + ledger.balance(who, tok), 0n)

  const finalPA = readProvider(PA)
  const finalPB = readProvider(PB)

  return {
    initialTotalUsd: INITIAL_USD,
    initialTotalTok: INITIAL_TOK,
    finalTotalUsd,
    finalTotalTok,
    humanVaultFinalUsd: ledger.balance(humanVault.at, usd),
    agentTreasuryFinalUsd: ledger.balance(agentTreasury.at, usd),
    agentFinalUsd: ledger.balance(AG, usd),
    agentFinalTok: ledger.balance(AG, tok),
    rivalBidderFinalTok: ledger.balance(RB, tok),
    providerA: finalPA,
    providerB: finalPB,
    providerAReputationBps: reputationBps(finalPA),
    providerBEffectiveBondBps: effectiveBondBps(computeCfg.bondMultiplierBps, finalPB),
    providerAMeetsPolicy,
    providerBMeetsPolicy,
    benchmarkRevealedKeyMatches,
    benchmarkBestScorePpm: benchFinal.bestScorePpm,
    auctionClearingPriceMicroUsd: roundAfter.clearingPrice,
    agentFrozenAfterKill: finalAgentState.frozen,
    guards: {
      singleDeviceCreateRefused,
      ratchetedBondRefused,
      suspendedProviderRefused,
      rogueComputeRefillRefused,
      wrongBenchmarkKeyRefused,
      agentSelfKillRefused,
      singleDeviceKillRefused,
      postKillSpendRefused,
      postKillRefillRefused,
    },
  }
}

export interface SovereignGraduationReport {
  readonly sovereignAfterGraduation: boolean
  readonly postGraduateKillRefused: string
  readonly creatorClaimSurplusRefused: string
  readonly guardianPauseBlockedSpend: string
  readonly guardianWithdrawRefused: string
  readonly humanVaultSurplusReceived: bigint
  readonly agentTreasuryRetainedUsd: bigint
  readonly providerAReceivedAfterAutoExpiry: bigint
  readonly initialTotalUsd: bigint
  readonly finalTotalUsd: bigint
}

/**
 * Alternative Stage 5 (Issue #2): instead of pulling the kill switch and reclaiming 4,500 credits, the 2-of-2
 * human vault irrevocably graduates the agent treasury into sovereign mode. From that point on:
 * - Neither the human vault nor the guardian can seize funds or pull a kill switch.
 * - The guardian can impose a time-bounded pause that auto-expires cleanly.
 * - The agent keeps and reinvests its earnings, declines external beneficiary claims, and later, with its reviewer,
 *   appoints the human vault for a 20% share of a surplus distribution above its runway reserve.
 */
export function runSovereignGraduationScenario(): SovereignGraduationReport {
  const [devicePhone, deviceHardware, agentKey, guardianKey, reviewerKey, providerA, auditor] = [
    'sov-demo-phone',
    'sov-demo-hw',
    'sov-demo-agent',
    'sov-demo-guardian',
    'sov-demo-reviewer',
    'sov-demo-provider-a',
    'sov-demo-auditor',
  ].map(testSigner) as [Person, Person, Person, Person, Person, Person, Person]

  const D1 = devicePhone.principalId
  const D2 = deviceHardware.principalId
  const AG = agentKey.principalId
  const GU = guardianKey.principalId
  const REV = reviewerKey.principalId
  const PA = providerA.principalId
  const AUD = auditor.principalId
  const everyone = [devicePhone, deviceHardware, agentKey, guardianKey, reviewerKey, providerA, auditor]

  const accountProg = program('account')
  const agentProg = program('agent')
  const probe = new TestLedger(everyone)
  const usd = probe.asset(devicePhone, 'usd')
  const INITIAL_USD = 20_000n

  const ledger = new TestLedger(everyone, {
    assets: [usd],
    accounts: [{ owner: D1, resourceId: usd.resourceId, amount: INITIAL_USD }],
  })
  ledger.now = 10_000n

  const vaultAsk = newAccount(accountProg.id, rules(group(2, D1, D2)))
  const [vaultId] = ledger.apply({
    asks: [vaultAsk],
    gives: [{ from: { owner: D1, resourceId: usd.resourceId }, amount: INITIAL_USD, to: vaultAsk }],
  })
  const humanVault: Contract = { at: vaultId!, program: accountProg.id }

  const [agentId] = ledger.apply(newAgent(agentProg.id, {
    owner: humanVault.at,
    agent: AG,
    asset: usd.resourceId,
    computeProviders: [PA],
    verifiers: [AUD],
    longestTaskMs: 10_000n,
    minRunwayReserve: 1_500n,
    maxPerTx: 2_000n,
    maxEpochDrawdown: 3_500n,
    maxComputePerEpoch: 1_500n,
    epochMs: 10_000n,
    by: { accounts: [acting(humanVault, { signers: [D1, D2] })] },
  }))
  const agentTreasury: Contract = { at: agentId!, program: agentProg.id }
  ledger.apply(fundAgent(agentTreasury, usd.resourceId, acting(humanVault, { signers: [D1, D2] }), 4_500n))

  // Stage 5B: 2-of-2 human owner irrevocably graduates the treasury to sovereign mode
  ledger.apply(graduateAgent(agentTreasury, { accounts: [acting(humanVault, { signers: [D1, D2] })] }, {
    guardian: GU,
    maxPauseMs: 5_000n,
    reviewer: REV,
    amendmentDelayMs: 10_000n,
    windDownTo: humanVault.at,
  }))

  const gov = GovernanceState.decode(ledger.state.said(agentTreasury.at, GOVERNANCE_KEY)!)

  // Owner kill-switch is permanently disabled; creator cannot unilaterally claim 20% of surplus
  const postGraduateKillRefused = ledger.outcome(
    killAgent(agentTreasury, usd.resourceId, { accounts: [acting(humanVault, { signers: [D1, D2] })] }, humanVault.at),
  )
  const creatorClaimSurplusRefused = ledger.outcome(
    proposeAmendment(agentTreasury, { accounts: [acting(humanVault, { signers: [D1, D2] })] }, 0n, {
      beneficiaries: [{ who: humanVault.at, shareBps: 2_000n }],
    }),
  )

  // Guardian can pause briefly (5s) without taking funds; pause auto-expires and agent buys compute
  ledger.apply(guardianPause(agentTreasury, GU, 5_000n))
  const guardianPauseBlockedSpend = ledger.outcome(refillCompute(agentTreasury, usd.resourceId, AG, PA, 500n))
  const guardianWithdrawRefused = ledger.outcome(agentSpend(agentTreasury, usd.resourceId, GU, GU, 100n))
  ledger.now += 5_000n
  ledger.apply(refillCompute(agentTreasury, usd.resourceId, AG, PA, 500n))

  // Later, the sovereign agent appoints the human vault as a 20% surplus beneficiary, with its reviewer and after the delay, and distributes 2_000n
  const vaultBeforeSurplus = ledger.balance(humanVault.at, usd)
  ledger.apply(proposeAmendment(agentTreasury, { signers: [AG, REV] }, 0n, { beneficiaries: [{ who: humanVault.at, shareBps: 2_000n }] }))
  ledger.now += 10_000n
  ledger.apply(enactAmendment(agentTreasury, 0n, AG))
  ledger.apply(distributeSurplus(agentTreasury, usd.resourceId, AG, 2_000n, [humanVault.at]))

  const allHolders = [D1, D2, AG, GU, REV, PA, AUD, humanVault.at, agentTreasury.at]
  const finalTotalUsd = allHolders.reduce((sum, who) => sum + ledger.balance(who, usd), 0n)

  return {
    sovereignAfterGraduation: gov.sovereign,
    postGraduateKillRefused,
    creatorClaimSurplusRefused,
    guardianPauseBlockedSpend,
    guardianWithdrawRefused,
    humanVaultSurplusReceived: ledger.balance(humanVault.at, usd) - vaultBeforeSurplus,
    agentTreasuryRetainedUsd: ledger.balance(agentTreasury.at, usd),
    providerAReceivedAfterAutoExpiry: ledger.balance(PA, usd),
    initialTotalUsd: INITIAL_USD,
    finalTotalUsd,
  }
}
