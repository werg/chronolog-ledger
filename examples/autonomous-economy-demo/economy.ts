import { equalBytes, sha256, toHex, utf8 } from '@chronolog-ledger/core'
import {
  acting,
  AGENT_KEY,
  agentSpend,
  AgentState,
  AuctionRound,
  auctionRoundKey,
  clearAuctionRound,
  commitAuctionBid,
  claimOf,
  ComputeExecutor,
  computeJobId,
  computeMarket,
  ComputeJob,
  distributeSurplus,
  effectiveBondBps,
  enactAmendment,
  executorKey,
  fundAgent,
  GOVERNANCE_KEY,
  GovernanceState,
  graduateAgent,
  group,
  guardianPause,
  jobKey,
  killAgent,
  marketTerms,
  meetsExecutorPolicy,
  newAccount,
  newAgent,
  newComputeMarket,
  newJudges,
  newSolverAuction,
  openAuctionRound,
  proposeAmendment,
  recordResult,
  refillCompute,
  reputationBps,
  revealAuctionBid,
  rules,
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
 * - `compute.wasm`: a market for computation, where others run a claim again by chance and judges decide where they differ
 * - `benchmark.wasm`: a benchmark on private tasks, whose prize is paid against the key
 * - `solver_auction.wasm`: an auction with sealed bids and one price for all
 *
 * What the executors, the judges and the prover say is made up here and signed with test keys: no program runs and no
 * zero-knowledge proof is checked. The story shows who is paid and who is refused.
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
  readonly providerA: ComputeExecutor
  readonly providerB: ComputeExecutor
  readonly judgesFinalUsd: bigint
  readonly challengerFinalUsd: bigint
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
    readonly settleWithoutJudgesRefused: string
    readonly barredProviderRefused: string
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

  // Whoever judges for the compute market: the auditor and two more, and two of them have to find the same
  const judges: Person[] = [auditor, testSigner('civ-judge-two'), testSigner('civ-judge-three')]
  everyone.push(...judges.slice(1))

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
  // Stage 2: Compute Market (`compute.wasm`): honest Provider A, dishonest Provider B, and a challenger who checks for pay
  // -------------------------------------------------------------------------
  const [judgesId] = ledger.apply({ asks: [newJudges(accountProg.id, judges.map(j => j.principalId))] })
  const judgesAccount: Contract = { at: judgesId!, program: accountProg.id }
  const marketRules = marketTerms({ asset: usd.resourceId, checkers: judgesAccount.at, judgeFee: 100n, windowMs: 10_000n, bondBps: 15_000n, maxSlashes: 2n })
  const [marketId] = ledger.apply(newComputeMarket(computeProg.id, marketRules))
  const marketAccount: Contract = { at: marketId!, program: computeProg.id }
  const market = computeMarket(marketAccount, marketRules)

  const readProvider = (who: Uint8Array): ComputeExecutor =>
    ComputeExecutor.decode(ledger.state.said(marketAccount.at, executorKey(who))!)
  const readJob = (jobId: Uint8Array): ComputeJob =>
    ComputeJob.decode(ledger.state.said(marketAccount.at, jobKey(jobId))!)

  const offer = (who: Uint8Array, deposit: bigint, checks = false) =>
    market.offer(who, { kemKey: new Uint8Array(1_184).fill(1), deposit, longestMs: 1_000_000n, leastPrice: 1n, checks })
  ledger.apply(offer(PA, 4_000n))
  ledger.apply(offer(PB, 3_000n))
  ledger.apply(offer(CH, 1_500n, true))

  // -------------------------------------------------------------------------
  // Stage 3: Provider B makes its answers up and is found out twice (bond lost, next bond larger, then barred)
  //          & honest Provider A builds a reputation that everybody reads from the log
  // -------------------------------------------------------------------------
  const UNITS = 1_000_000_000n
  const coinOf = (jobId: Uint8Array) => sha256(jobId)
  /** What somebody will show of a job, and hides until then. */
  const showing = (jobId: Uint8Array, by: string, claim: Uint8Array) => ({ claim, nonce: digest(`nonce/${by}/${toHex(jobId)}`) })
  const askOf = (buyer: Uint8Array, number: bigint, executor: Uint8Array, work: string) => {
    const jobId = computeJobId(marketAccount.at, buyer, number)
    // Everything is checked here (`chanceBps`), so that the story is the same each time
    return {
      jobId,
      plan: market.ask({
        buyer, number, request: digest(`request/${work}`), work: digest(`work/${work}`), executor, maxUnits: UNITS, price: 1_000n,
        deadlineMs: ledger.now + 10_000n, lateMs: 5_000n, lateBps: 500n, chanceBps: 10_000n, coin: coinOf(jobId), sealed: false, peers: 1n,
      }),
    }
  }
  /** A job from its ask until all that was claimed and found is shown. */
  const runChecked = (number: bigint, executor: Uint8Array, work: string, claimed: Uint8Array, found: Uint8Array): Uint8Array => {
    const { jobId, plan } = askOf(CUR, number, executor, work)
    const output = digest(`output/${work}`), mine = showing(jobId, 'executor', claimed), theirs = showing(jobId, 'peer', found)
    ledger.apply(plan)
    ledger.now += 2_000n
    ledger.apply(market.claim(jobId, executor, mine, output))
    // Only now does anybody learn who checks it
    ledger.apply(market.toss(jobId, coinOf(jobId)))
    ledger.apply(market.report(jobId, CH, theirs))
    ledger.apply(market.show(jobId, executor, mine, { output }))
    ledger.apply(market.show(jobId, CH, theirs, { delivered: true }))
    return jobId
  }
  const resultOf = (work: string) => claimOf(digest(`result/${work}`), UNITS)
  const madeUp = (work: string) => claimOf(digest(`made-up/${work}`), UNITS)
  const judge = (jobId: Uint8Array, found: Uint8Array) =>
    ledger.apply(recordResult(judgesAccount, { signers: judges.slice(0, 2).map(j => j.principalId) }, jobId, found))

  // The challenger is drawn, runs it again and finds something else, so the judges run it too
  const firstLie = runChecked(0n, PB, 'evaluation-1', madeUp('evaluation-1'), resultOf('evaluation-1'))
  const settleWithoutJudgesRefused = ledger.outcome(market.settle(firstLie, readJob(firstLie)))
  judge(firstLie, resultOf('evaluation-1'))
  ledger.apply(market.settle(firstLie, readJob(firstLie)))

  // What is left of B's bond would have done for such a job before, but the bond lost makes the next one larger
  const ratchetedBondRefused = ledger.outcome(askOf(CUR, 1n, PB, 'evaluation-2').plan)
  ledger.apply(offer(PB, 1_000n))
  const secondLie = runChecked(1n, PB, 'evaluation-2', madeUp('evaluation-2'), resultOf('evaluation-2'))
  judge(secondLie, resultOf('evaluation-2'))
  ledger.apply(market.settle(secondLie, readJob(secondLie)))
  // Two lost bonds, and nobody can give B a job here any more
  const barredProviderRefused = ledger.outcome(askOf(CUR, 2n, PB, 'evaluation-3').plan)

  // Provider A runs the same kind of job as it was asked, and nobody has to judge
  const honest = runChecked(2n, PA, 'evaluation-3', resultOf('evaluation-3'), resultOf('evaluation-3'))
  ledger.apply(market.settle(honest, readJob(honest)))

  // -------------------------------------------------------------------------
  // Stage 4: Autonomous Agent Operations
  //   4a. Compute runway, and a sealed job for an executor whose reputation will do
  //   4b. Mode B Atomic Key-Reveal Private-Task Benchmark (`benchmark.wasm`)
  //   4c. Anti-MEV Uniform-Clearing Batch Auction (`solver_auction.wasm`)
  // -------------------------------------------------------------------------
  const providerPolicy = {
    minReputationBps: 9_000n,
    minAgeMs: 5_000n,
    minFreeBond: 4_000n,
    maxSlashes: 0n,
  } as const
  const providerAMeetsPolicy = meetsExecutorPolicy(readProvider(PA), ledger.now, providerPolicy)
  const providerBMeetsPolicy = meetsExecutorPolicy(readProvider(PB), ledger.now, providerPolicy)

  // Agent treasury rejects compute refills to unallowlisted rogue Provider B
  const rogueComputeRefillRefused = ledger.outcome(refillCompute(agentTreasury, usd.resourceId, AG, PB, 200n))

  // Agent draws 300n from its dedicated compute runway to allowlisted Provider A,
  // and 1_200n operational working capital (preserving minRunwayReserve = 1_500n)
  ledger.apply(refillCompute(agentTreasury, usd.resourceId, AG, PA, 300n))
  ledger.apply(agentSpend(agentTreasury, usd.resourceId, AG, AG, 1_200n))

  // The agent asks for a sealed run that only Provider A may read (`peers: 0`), and pays for the units that it took: 800 of the 1,000 put aside
  const agentJob = computeJobId(marketAccount.at, AG, 0n)
  const agentResult = showing(agentJob, 'executor', claimOf(digest('result/research-synthesis'), 1_600_000_000n))
  const agentOutput = digest('output/research-synthesis')
  ledger.apply(market.ask({
    buyer: AG,
    number: 0n,
    request: digest('request/research-synthesis'),
    work: digest('box/research-synthesis'),
    executor: PA,
    maxUnits: 2_000_000_000n,
    price: 500n,
    deadlineMs: ledger.now + 10_000n,
    lateMs: 5_000n,
    lateBps: 1_000n,
    coin: coinOf(agentJob),
    sealed: true,
    peers: 0n,
  }))
  ledger.now += 1_500n
  ledger.apply(market.claim(agentJob, PA, agentResult, agentOutput))
  ledger.apply(market.show(agentJob, PA, agentResult, { output: agentOutput }))
  ledger.now += marketRules.windowMs
  ledger.apply(market.settle(agentJob, readJob(agentJob)))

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
    judgesAccount.at,
    marketAccount.at,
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
    judgesFinalUsd: ledger.balance(judgesAccount.at, usd),
    challengerFinalUsd: ledger.balance(CH, usd),
    providerAReputationBps: reputationBps(finalPA),
    providerBEffectiveBondBps: effectiveBondBps(marketRules.bondBps, finalPB),
    providerAMeetsPolicy,
    providerBMeetsPolicy,
    benchmarkRevealedKeyMatches,
    benchmarkBestScorePpm: benchFinal.bestScorePpm,
    auctionClearingPriceMicroUsd: roundAfter.clearingPrice,
    agentFrozenAfterKill: finalAgentState.frozen,
    guards: {
      singleDeviceCreateRefused,
      ratchetedBondRefused,
      settleWithoutJudgesRefused,
      barredProviderRefused,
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
