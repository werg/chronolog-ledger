import { describe, expect, it } from 'vitest'
import { AGENT_REFUSAL } from '@chronolog-ledger/kit'
import { runAutonomousEconomyScenario, runSovereignGraduationScenario } from './economy.js'

describe('an agent economy of five contracts', () => {
  it('pays who is owed, refuses who is not, and neither makes nor loses money', () => {
    const report = runAutonomousEconomyScenario()

    // 1. Multi-device human vault & agent treasury authorization guards
    expect(report.guards.singleDeviceCreateRefused).toBe('no:3')
    expect(report.guards.rogueComputeRefillRefused).toBe(AGENT_REFUSAL.unknownProvider)

    // 2. Provider B made two answers up: the checker who was drawn and the judges found out, its bonds are lost and it gets no more jobs
    expect(report.providerB).toMatchObject({ slashes: 2n, completed: 0n, locked: 0n, bond: 500n }) // 3,000 - 1,500 + 1,000 - 2,000
    expect(report.providerBEffectiveBondBps).toBe(25_000n) // 15,000 and 5,000 for each bond lost
    expect(report.providerBMeetsPolicy).toBe(false)
    expect(report.guards.settleWithoutJudgesRefused).toBe('no:8')
    expect(report.guards.ratchetedBondRefused).toBe('no:6')
    expect(report.guards.barredProviderRefused).toBe('no:5')
    expect(report.judgesFinalUsd).toBe(200n) // Their fee from each bond

    // 3. Honest Provider A: one job that was checked, and the agent's
    expect(report.providerA).toMatchObject({ completed: 2n, checked: 1n, late: 0n, missed: 0n, slashes: 0n, locked: 0n, bond: 4_000n })
    expect(report.providerAReputationBps).toBe(10_000n)
    expect(report.providerAMeetsPolicy).toBe(true)
    // 1,500 kept beside the stake, three checks at 1,000, and a quarter of what was left of the two bonds
    expect(report.challengerFinalUsd).toBe(5_325n)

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
