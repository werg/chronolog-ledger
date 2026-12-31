import { describe, expect, it } from 'vitest'
import { AGENT_REFUSAL } from '@chronolog-ledger/kit'
import { runAutonomousEconomyScenario, runSovereignGraduationScenario } from './economy.js'

describe('an agent economy of five contracts', () => {
  it('pays who is owed, refuses who is not, and neither makes nor loses money', () => {
    const report = runAutonomousEconomyScenario()

    // 1. Multi-device human vault & agent treasury authorization guards
    expect(report.guards.singleDeviceCreateRefused).toBe('no:3')
    expect(report.guards.rogueComputeRefillRefused).toBe(AGENT_REFUSAL.unknownProvider)

    // 2. Dishonest Provider B caught by statistical fingerprint audit -> slashed, ratcheted, auto-suspended
    expect(report.providerB.slashes).toBe(1n)
    expect(report.providerB.fingerprintFails).toBe(2n)
    expect(report.providerB.active).toBe(false)
    expect(report.providerBEffectiveBondBps).toBe(25_000n) // 15_000 base + 5_000 (1 slash) + 5_000 (2 fails)
    expect(report.providerBMeetsPolicy).toBe(false)
    expect(report.guards.ratchetedBondRefused).toBe('no:6')
    expect(report.guards.suspendedProviderRefused).toBe('no:4')

    // 3. Honest Provider A builds sticky on-log reputation across TOPLOC + dstack + audit pass
    expect(report.providerA.active).toBe(true)
    expect(report.providerA.completedJobs).toBe(2n)
    expect(report.providerA.totalTokensServed).toBe(2_600n)
    expect(report.providerA.slashes).toBe(0n)
    expect(report.providerA.fingerprintPasses).toBe(1n)
    expect(report.providerAReputationBps).toBe(10_000n)
    expect(report.providerAMeetsPolicy).toBe(true)

    // 4. Mode B private-task benchmark atomic fair exchange
    expect(report.guards.wrongBenchmarkKeyRefused).toBe('no:10')
    expect(report.benchmarkRevealedKeyMatches).toBe(true)
    expect(report.benchmarkBestScorePpm).toBe(900_000n)

    // 5. Anti-MEV uniform-clearing batch auction
    expect(report.auctionClearingPriceMicroUsd).toBe(2_500_000n)
    expect(report.agentFinalTok).toBe(60n)
    expect(report.rivalBidderFinalTok).toBe(40n)
    expect(report.agentFinalUsd).toBe(1_000n)

    // 6. Unconditional 2-of-2 owner KillSwitch & exact conservation
    expect(report.guards.agentSelfKillRefused).toBe(AGENT_REFUSAL.notAllowed)
    expect(report.guards.singleDeviceKillRefused).toBe('no:3')
    expect(report.agentFrozenAfterKill).toBe(true)
    expect(report.agentTreasuryFinalUsd).toBe(0n)
    expect(report.humanVaultFinalUsd).toBe(19_500n)
    expect(report.guards.postKillSpendRefused).toBe(AGENT_REFUSAL.frozen)
    expect(report.guards.postKillRefillRefused).toBe(AGENT_REFUSAL.frozen)

    // Exact global supply conservation across all principals & contracts
    expect(report.finalTotalUsd).toBe(report.initialTotalUsd)
    expect(report.finalTotalTok).toBe(report.initialTotalTok)
  })

  it('supports Stage 5B sovereign graduation where the agent keeps its earnings and governs its own surplus (issue #2)', () => {
    const report = runSovereignGraduationScenario()
    expect(report.sovereignAfterGraduation).toBe(true)
    expect(report.postGraduateKillRefused).toBe(AGENT_REFUSAL.sovereignLocked)
    expect(report.creatorClaimSurplusRefused).toBe(AGENT_REFUSAL.notAllowed)
    expect(report.guardianPauseBlockedSpend).toBe(AGENT_REFUSAL.frozen)
    expect(report.guardianWithdrawRefused).toBe(AGENT_REFUSAL.notAllowed)
    expect(report.providerAReceivedAfterAutoExpiry).toBe(500n)
    expect(report.humanVaultSurplusReceived).toBe(400n) // 20% of 2,000 surplus voluntarily distributed
    expect(report.agentTreasuryRetainedUsd).toBe(3_600n) // 4,500 - 500 compute - 400 surplus
    expect(report.finalTotalUsd).toBe(report.initialTotalUsd)
  })
})
