import { sha256, utf8 } from '@chronolog-ledger/core'
import { describe, expect, it } from 'vitest'
import { acting, group, newAccount, rules } from './account.js'
import {
  AGENT_KEY, AGENT_REFUSAL, AgentState, AgentSubtask, agentSpend, amendAgent, fundAgent, killAgent, newAgent,
  postSubtask, reclaimSubtask, refillCompute, setAgentFrozen, settleSubtask, signSubtaskVerdict, taskKey,
  type SubtaskSpec,
} from './agent.js'
import type { Thing } from './intent.js'
import { program, TestLedger, testSigner } from './testing.js'
import { pay } from './accounts.js'
import { asAPrice } from './payouts.fixture.js'

const [owner, agentKey, provider, rogueProvider, worker, verifier, merchant, stranger] = [
  'owner', 'agent', 'provider', 'rogue-provider', 'worker', 'verifier', 'merchant', 'stranger',
].map(testSigner) as [
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
  ReturnType<typeof testSigner>,
]

const O = owner.principalId
const AG = agentKey.principalId
const P = provider.principalId
const RP = rogueProvider.principalId
const W = worker.principalId
const V = verifier.principalId
const M = merchant.principalId
const S = stranger.principalId
const idOf = (label: string) => sha256(utf8(label))

const agentProg = program('agent')
const accountProg = program('account')
const EPOCH_MS = 10_000n

function setup(initial = 1_000n) {
  const signers = [owner, agentKey, provider, rogueProvider, worker, verifier, merchant, stranger]
  const tmp = new TestLedger(signers)
  const usd = tmp.asset(owner, 'usd')
  const l = new TestLedger(signers, {
    assets: [usd],
    accounts: [
      { owner: O, resourceId: usd.resourceId, amount: 5_000n },
      { owner: S, resourceId: usd.resourceId, amount: 1_000n },
    ],
  })
  l.now = 10_000n
  const [thing] = l.apply(newAgent(agentProg.id, {
    owner: O,
    agent: AG,
    asset: usd.resourceId,
    computeProviders: [P],
    minRunwayReserve: 200n,
    maxPerTx: 150n,
    maxEpochDrawdown: 300n,
    maxComputePerEpoch: 250n,
    epochMs: EPOCH_MS,
    verifiers: [V],
    longestTaskMs: 5_000n,
    initialFunding: initial > 0n ? { from: O, amount: initial } : undefined,
  }))
  const at: Thing = { thing: thing!, program: agentProg.id }
  const state = () => AgentState.decode(l.state.said(at.thing, AGENT_KEY)!)
  return { l, usd, at, state }
}

describe('agent treasury contract (Spec 22)', () => {
  it('creates, capitalizes, and enforces owner-only initialization', () => {
    const { l, usd, at, state } = setup(0n)
    expect(l.balance(at.thing, usd)).toBe(0n)
    expect(state()).toMatchObject({
      owner: O,
      agent: AG,
      asset: usd.resourceId,
      frozen: false,
      encumbered: 0n,
      epoch: 1n,
      economicSpent: 0n,
      computeSpent: 0n,
    })

    // Stranger cannot initialize an agent claiming owner = O
    expect(l.outcome(newAgent(agentProg.id, {
      owner: O,
      agent: AG,
      asset: usd.resourceId,
      computeProviders: [P],
      minRunwayReserve: 200n,
      maxPerTx: 150n,
      maxEpochDrawdown: 300n,
      maxComputePerEpoch: 250n,
      epochMs: EPOCH_MS,
      verifiers: [V],
      longestTaskMs: 5_000n,
      by: S,
    }))).toBe(AGENT_REFUSAL.notAllowed)

    // Anyone can fund an existing treasury via fundAgent
    l.apply(fundAgent(at, usd.resourceId, S, 400n))
    expect(l.balance(at.thing, usd)).toBe(400n)
    expect(l.balance(stranger, usd)).toBe(600n)

    // What somebody simply pays it, for its work say, is its to spend once that is counted, and no more than lies there
    l.apply(pay({ from: S, to: at.thing, resourceId: usd.resourceId, amount: 30n }))
    expect(l.outcome(fundAgent(at, usd.resourceId, null, 31n))).toBe('deal:not_kept')
    l.apply(fundAgent(at, usd.resourceId, null, 30n))
    expect(AgentState.decode(l.state.said(at.thing, AGENT_KEY)!).held).toBe(430n)
  })

  it('enforces maxPerTx, maxEpochDrawdown, runway reserve conservation, and monotonic epoch rollover', () => {
    const { l, usd, at, state } = setup(500n)

    // Non-agent cannot spend
    expect(l.outcome(agentSpend(at, usd.resourceId, S, M, 10n))).toBe(AGENT_REFUSAL.notAllowed)
    // Exceeds maxPerTx (150)
    expect(l.outcome(agentSpend(at, usd.resourceId, AG, M, 151n))).toBe(AGENT_REFUSAL.overLimit)

    // Spend 150 twice in epoch 1 (balance 500 -> 200, hits both drawdown 300 and reserve 200)
    l.apply(agentSpend(at, usd.resourceId, AG, M, 150n))
    l.apply(agentSpend(at, usd.resourceId, AG, M, 150n))
    expect(l.balance(merchant, usd)).toBe(300n)
    expect(l.balance(at.thing, usd)).toBe(200n)
    expect(state().economicSpent).toBe(300n)

    // Fund 500 more so runway reserve is not the blocker -> still blocked by maxEpochDrawdown in epoch 1
    l.apply(fundAgent(at, usd.resourceId, O, 500n))
    expect(l.balance(at.thing, usd)).toBe(700n)
    expect(l.outcome(agentSpend(at, usd.resourceId, AG, M, 1n))).toBe(AGENT_REFUSAL.overLimit)

    // Advance to epoch 2 -> drawdown resets
    l.now += EPOCH_MS
    l.apply(agentSpend(at, usd.resourceId, AG, M, 150n))
    expect(state()).toMatchObject({ epoch: 2n, economicSpent: 150n })

    // Spend down close to runway reserve (balance now 550; spend 150 -> 400; next epoch spend 150 -> 250)
    l.apply(agentSpend(at, usd.resourceId, AG, M, 150n))
    l.now += EPOCH_MS
    l.apply(agentSpend(at, usd.resourceId, AG, M, 150n))
    expect(l.balance(at.thing, usd)).toBe(250n)

    // Attempting to spend 51 would leave 199 < minRunwayReserve (200) -> refused!
    expect(l.outcome(agentSpend(at, usd.resourceId, AG, M, 51n))).toBe(AGENT_REFUSAL.overLimit)
    // Spending exactly 50 leaves 200 == minRunwayReserve -> accepted!
    l.apply(agentSpend(at, usd.resourceId, AG, M, 50n))
    expect(l.balance(at.thing, usd)).toBe(200n)
    expect(l.outcome(agentSpend(at, usd.resourceId, AG, M, 1n))).toBe(AGENT_REFUSAL.overLimit)
  })

  it('allows allowlisted compute providers to draw from runway reserve while refusing unlisted providers and over-cap refills', () => {
    const { l, usd, at, state } = setup(200n)

    // Treasury is at exact runway reserve (200): economic spend is blocked
    expect(l.outcome(agentSpend(at, usd.resourceId, AG, M, 1n))).toBe(AGENT_REFUSAL.overLimit)
    // Unlisted provider is refused
    expect(l.outcome(refillCompute(at, usd.resourceId, AG, RP, 50n))).toBe(AGENT_REFUSAL.unknownProvider)
    // Allowlisted provider CAN draw into the runway reserve
    l.apply(refillCompute(at, usd.resourceId, AG, P, 120n))
    expect(l.balance(provider, usd)).toBe(120n)
    expect(l.balance(at.thing, usd)).toBe(80n)
    expect(state().computeSpent).toBe(120n)

    // Top up treasury and verify maxComputePerEpoch (250) cap
    l.apply(fundAgent(at, usd.resourceId, O, 500n))
    expect(l.outcome(refillCompute(at, usd.resourceId, AG, P, 131n))).toBe(AGENT_REFUSAL.overLimit)
    l.apply(refillCompute(at, usd.resourceId, AG, P, 130n))
    expect(state().computeSpent).toBe(250n)
    expect(l.outcome(refillCompute(at, usd.resourceId, AG, P, 1n))).toBe(AGENT_REFUSAL.overLimit)

    // Epoch rollover resets compute budget too
    l.now += EPOCH_MS
    l.apply(refillCompute(at, usd.resourceId, AG, P, 250n))
    expect(state()).toMatchObject({ epoch: 2n, computeSpent: 250n })
  })

  it('supports proof-gated subtask posting, verifier-statement settlement, direct verifier settlement, and timeout reclaim', () => {
    const { l, usd, at, state } = setup(600n)
    const [task1, task2] = [0n, 1n]
    const artifact1 = idOf('artifact-1')
    const artifact2 = idOf('artifact-2')
    const wrongArtifact = idOf('wrong-artifact')

    // Posting subtask 1 encumbers 150 (counted against economic drawdown & runway)
    l.apply(postSubtask(at, usd.resourceId, AG, {
      number: task1,
      worker: W,
      verifier: V,
      budget: 150n,
      deadlineMs: l.now + 5_000n,
    }))
    expect(state()).toMatchObject({ encumbered: 150n, economicSpent: 150n })
    expect(AgentSubtask.decode(l.state.said(at.thing, taskKey(task1))!)).toMatchObject({
      budget: 150n,
      worker: W,
      verifier: V,
    })

    // A number that was there before is refused
    expect(l.outcome(postSubtask(at, usd.resourceId, AG, {
      number: task1,
      worker: W,
      verifier: V,
      budget: 50n,
      deadlineMs: l.now + 5_000n,
    }))).toBe(AGENT_REFUSAL.outOfTurn)

    // Settlement without verifier signature or verdict refused
    expect(l.outcome(settleSubtask(at, usd.resourceId, { number: task1, worker: W, artifactHash: artifact1 }, { by: W })))
      .toBe(AGENT_REFUSAL.notAllowed)

    // Verdict for wrong artifactHash is refused
    const wrongVerdict = signSubtaskVerdict(l.ref, at.thing, task1, wrongArtifact, verifier)
    expect(l.outcome(settleSubtask(
      at,
      usd.resourceId,
      { number: task1, worker: W, artifactHash: artifact1 },
      { verdict: wrongVerdict, submitter: W },
    ))).toBe(AGENT_REFUSAL.notAllowed)

    // Valid verifier statement lets worker claim bounty without verifier co-signing the tx
    const verdict1 = signSubtaskVerdict(l.ref, at.thing, task1, artifact1, verifier)
    // The worker's pay goes to them on anybody's word, and is no price of anything
    expect(asAPrice(l, settleSubtask(at, usd.resourceId, { number: task1, worker: W, artifactHash: artifact1 }, { verdict: verdict1, submitter: stranger.principalId }), worker, usd.resourceId)).toEqual(['accepted', 'row:underpaid'])
    l.apply(settleSubtask(
      at,
      usd.resourceId,
      { number: task1, worker: W, artifactHash: artifact1 },
      { verdict: verdict1, submitter: W },
    ))
    expect(l.balance(worker, usd)).toBe(150n)
    expect(l.balance(at.thing, usd)).toBe(450n)
    expect(state().encumbered).toBe(0n)
    expect(l.state.said(at.thing, taskKey(task1))).toBeNull()

    // Re-settling already settled subtask is refused
    expect(l.outcome(settleSubtask(
      at,
      usd.resourceId,
      { number: task1, worker: W, artifactHash: artifact1 },
      { by: V },
    ))).toBe(AGENT_REFUSAL.noTask)

    // Post subtask 2 and test timeout reclaim + direct verifier settlement protection
    const deadline2 = l.now + 3_000n
    l.apply(postSubtask(at, usd.resourceId, AG, {
      number: task2,
      worker: W,
      verifier: V,
      budget: 100n,
      deadlineMs: deadline2,
    }))
    expect(state().encumbered).toBe(100n)

    // Cannot reclaim before deadline
    expect(l.outcome(reclaimSubtask(at, AG, task2))).toBe(AGENT_REFUSAL.notExpired)
    // Stranger cannot reclaim even after deadline
    l.now = deadline2
    expect(l.outcome(reclaimSubtask(at, S, task2))).toBe(AGENT_REFUSAL.notAllowed)
    // Agent reclaims after deadline -> encumbrance released, subtask row dropped
    l.apply(reclaimSubtask(at, AG, task2))
    expect(state().encumbered).toBe(0n)
    expect(l.state.said(at.thing, taskKey(task2))).toBeNull()

    // Direct verifier signature settlement works too
    l.now += EPOCH_MS
    const task3 = 2n
    l.apply(postSubtask(at, usd.resourceId, AG, {
      number: task3,
      worker: W,
      verifier: V,
      budget: 100n,
      deadlineMs: l.now + 5_000n,
    }))
    l.apply(settleSubtask(at, usd.resourceId, { number: task3, worker: W, artifactHash: artifact2 }, { by: V }))
    expect(l.balance(worker, usd)).toBe(250n)
    expect(state().encumbered).toBe(0n)
  })

  it('enforces unconditional owner freeze and kill-switch while protecting encumbered subtasks and supporting multi-sig owners', () => {
    const { l, usd, at, state } = setup(600n)
    const activeTask = 0n
    const deadline = l.now + 4_000n

    // Encumber 150 for an in-flight subtask
    l.apply(postSubtask(at, usd.resourceId, AG, {
      number: activeTask,
      worker: W,
      verifier: V,
      budget: 150n,
      deadlineMs: deadline,
    }))

    // Agent cannot freeze or kill itself
    expect(l.outcome(setAgentFrozen(at, AG, true))).toBe(AGENT_REFUSAL.notAllowed)
    expect(l.outcome(killAgent(at, usd.resourceId, AG, AG))).toBe(AGENT_REFUSAL.notAllowed)

    // Owner freezes agent -> economic spends, compute refills, and new subtasks are all blocked
    l.apply(setAgentFrozen(at, O, true))
    expect(state().frozen).toBe(true)
    expect(l.outcome(agentSpend(at, usd.resourceId, AG, M, 10n))).toBe(AGENT_REFUSAL.frozen)
    expect(l.outcome(refillCompute(at, usd.resourceId, AG, P, 10n))).toBe(AGENT_REFUSAL.frozen)
    expect(l.outcome(postSubtask(at, usd.resourceId, AG, {
      number: 1n,
      worker: W,
      verifier: V,
      budget: 10n,
      deadlineMs: l.now + 1_000n,
    }))).toBe(AGENT_REFUSAL.frozen)

    // Owner triggers unconditional kill-switch: drains balance - encumbered (600 - 150 = 450) to owner,
    // bypassing minRunwayReserve and leaving 150 intact for the in-flight subtask!
    const ownerBefore = l.balance(owner, usd)
    l.apply(killAgent(at, usd.resourceId, O, O))
    expect(l.balance(owner, usd)).toBe(ownerBefore + 450n)
    expect(l.balance(at.thing, usd)).toBe(150n)
    expect(state()).toMatchObject({ frozen: true, encumbered: 150n })

    // Owner can reclaim expired subtask after deadline and sweep the remaining 150 via kill-switch again
    l.now = deadline
    l.apply(reclaimSubtask(at, O, activeTask))
    expect(state().encumbered).toBe(0n)
    l.apply(killAgent(at, usd.resourceId, O, O))
    expect(l.balance(owner, usd)).toBe(ownerBefore + 600n)
    expect(l.balance(at.thing, usd)).toBe(0n)

    // Multi-sig `account.wasm` as owner can also unconditionally kill an agent treasury
    const [board] = l.apply({ asks: [newAccount(accountProg.id, rules(group(2, O, V)))], signers: [O] })
    const boardAt: Thing = { thing: board!, program: accountProg.id }
    const [boardAgent] = l.apply(newAgent(agentProg.id, {
      owner: board!,
      agent: AG,
      asset: usd.resourceId,
      computeProviders: [P],
      minRunwayReserve: 200n,
      maxPerTx: 100n,
      maxEpochDrawdown: 200n,
      maxComputePerEpoch: 100n,
      epochMs: EPOCH_MS,
      verifiers: [V],
      longestTaskMs: 5_000n,
      by: { accounts: [acting(boardAt, { signers: [O, V] })] },
      initialFunding: { from: O, amount: 300n },
    }))
    const boardAgentAt: Thing = { thing: boardAgent!, program: agentProg.id }
    // Single board member cannot kill-switch
    expect(l.outcome(killAgent(boardAgentAt, usd.resourceId, { accounts: [acting(boardAt, { signers: [O] })] }, board!)))
      .toBe('no:3')
    // 2-of-2 board kills and drains all 300 back to the board account
    l.apply(killAgent(boardAgentAt, usd.resourceId, { accounts: [acting(boardAt, { signers: [O, V] })] }, board!))
    expect(l.balance(board!, usd)).toBe(300n)
    expect(l.balance(boardAgent!, usd)).toBe(0n)
  })
  it('lets the owner set other limits, which forget nothing that was spent', () => {
    const { l, usd, at, state } = setup(), spend = (much: bigint) => agentSpend(at, usd.resourceId, AG, M, much), was = state().constitution
    l.apply(spend(150n))
    const more = { ...was, maxPerTx: 400n, maxEpochDrawdown: 500n }
    expect(l.outcome(amendAgent(at, AG, more))).toBe(AGENT_REFUSAL.notAllowed)
    expect(l.outcome(amendAgent(at, O, { ...more, maxPerTx: 2n ** 128n }))).toBe(AGENT_REFUSAL.malformed)
    l.apply(amendAgent(at, O, more))
    expect(state()).toMatchObject({ constitution: more, economicSpent: 150n, epoch: 1n })
    // 150 of the 500 are gone
    expect(l.outcome(spend(351n))).toBe(AGENT_REFUSAL.overLimit)
    l.apply(spend(350n))
    // Another length of the period gives nothing back either, and less than was spent is no debt: the next period begins at nothing
    l.apply(amendAgent(at, O, { ...more, maxEpochDrawdown: 100n, epochMs: 5_000n }))
    expect(state()).toMatchObject({ economicSpent: 500n, epoch: 2n })
    expect(l.outcome(spend(1n))).toBe(AGENT_REFUSAL.overLimit)
    l.now = 15_000n
    expect(l.outcome(spend(101n))).toBe(AGENT_REFUSAL.overLimit)
    l.apply(spend(100n))
    expect([state().epoch, state().economicSpent, l.balance(at.thing, usd)]).toEqual([3n, 100n, 400n])
  })

  it('pays for one task with a verdict, and holds nothing longer or for others than the owner said', () => {
    const { l, usd, at, state } = setup(1_000n)
    const [first, second] = [0n, 1n].map(number => ({ number, worker: W, verifier: V, budget: 100n, deadlineMs: l.now + 5_000n })) as [SubtaskSpec, SubtaskSpec]
    const artifactHash = idOf('artifact')

    // Whoever may only spend can't name their own judge, or a deadline that never comes
    expect(l.outcome(postSubtask(at, usd.resourceId, AG, { ...first, verifier: S }))).toBe(AGENT_REFUSAL.unknownVerifier)
    expect(l.outcome(postSubtask(at, usd.resourceId, AG, { ...first, deadlineMs: (1n << 64n) - 1n }))).toBe(AGENT_REFUSAL.overLimit)

    const verdict = signSubtaskVerdict(l.ref, at.thing, first.number, artifactHash, verifier)
    l.apply(postSubtask(at, usd.resourceId, AG, first))
    l.apply(settleSubtask(at, usd.resourceId, { ...first, artifactHash }, { verdict, submitter: W }))
    expect(l.outcome(postSubtask(at, usd.resourceId, AG, first))).toBe(AGENT_REFUSAL.outOfTurn)
    l.apply(postSubtask(at, usd.resourceId, AG, second))
    expect(l.outcome(settleSubtask(at, usd.resourceId, { ...second, artifactHash }, { verdict, submitter: W }))).toBe(AGENT_REFUSAL.notAllowed)
    expect(l.balance(worker, usd)).toBe(100n)

    // All of it is back once the longest task is over
    l.apply(killAgent(at, usd.resourceId, O, O))
    l.now += 5_000n
    l.apply(reclaimSubtask(at, O, second.number))
    l.apply(killAgent(at, usd.resourceId, O, O))
    expect([l.balance(at.thing, usd), state().encumbered]).toEqual([0n, 0n])
  })
})
