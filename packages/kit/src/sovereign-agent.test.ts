import { sha256, stateKey, utf8 } from '@chronolog-ledger/core'
import { describe, expect, it } from 'vitest'
import { acting, finish, group, newAccount, noteKey, propose, rules } from './account.js'
import {
  activateSuccessor,
  AGENT_KEY,
  AGENT_LIFECYCLE,
  AGENT_REFUSAL,
  AgentIdentityRecord,
  AgentState,
  amendAgent,
  amendKey,
  AmendmentProposal,
  agentSpend,
  approveAmendment,
  clearRole,
  authorizeOrder,
  cancelAmendment,
  distributeSurplus,
  enactAmendment,
  executeOrder,
  fundAgent,
  GOVERNANCE_KEY,
  GovernanceState,
  graduateAgent,
  guardianPause,
  guardianUnpause,
  hibernateAgent,
  inspectAgentGovernance,
  killAgent,
  newAgent,
  newSovereignAgent,
  orderKey,
  OrderRecord,
  payOrder,
  postSubtask,
  proposeAmendment,
  reclaimSubtask,
  refillCompute,
  retireAgent,
  setAgentFrozen,
  setRole,
  setSuccessor,
  settleSubtask,
  signOrderAuthorization,
  signSubtaskVerdict,
  sleepAgent,
  syncAgentIdentity,
  wakeAgent,
  windDownAgent,
} from './agent.js'
import type { Contract } from './intent.js'
import { program, TestLedger, testSigner } from './testing.js'

type Person = ReturnType<typeof testSigner>
const [
  creator,
  agentKey,
  agentKey2,
  successorKey,
  guardian,
  reviewer,
  caretaker,
  waker,
  operator,
  provider1,
  provider2,
  verifier1,
  verifier2,
  worker,
  supplier,
  archive,
  helper1,
  helper2,
] = [
  'sov-creator',
  'sov-agent-1',
  'sov-agent-2',
  'sov-successor',
  'sov-guardian',
  'sov-reviewer',
  'sov-caretaker',
  'sov-waker',
  'sov-operator',
  'sov-provider-1',
  'sov-provider-2',
  'sov-verifier-1',
  'sov-verifier-2',
  'sov-worker',
  'sov-supplier',
  'sov-archive',
  'sov-helper-1',
  'sov-helper-2',
].map(testSigner) as [
  Person, Person, Person, Person, Person, Person, Person, Person, Person,
  Person, Person, Person, Person, Person, Person, Person, Person, Person,
]

const ALL_SIGNERS = [
  creator, agentKey, agentKey2, successorKey, guardian, reviewer, caretaker, waker,
  operator, provider1, provider2, verifier1, verifier2, worker, supplier, archive, helper1, helper2,
]

const CR = creator.principalId
const AG = agentKey.principalId
const AG2 = agentKey2.principalId
const SUC = successorKey.principalId
const GU = guardian.principalId
const REV = reviewer.principalId
const CT = caretaker.principalId
const WK = waker.principalId
const OP = operator.principalId
const P1 = provider1.principalId
const P2 = provider2.principalId
const V1 = verifier1.principalId
const V2 = verifier2.principalId
const W = worker.principalId
const SUP = supplier.principalId
const ARC = archive.principalId
const H1 = helper1.principalId
const H2 = helper2.principalId

const idOf = (label: string) => sha256(utf8(`sovereign-agent/${label}`))
const agentProg = program('agent')
const accountProg = program('account')
const EPOCH_MS = 10_000n
const MAX_PAUSE_MS = 5_000n
const AMEND_DELAY_MS = 10_000n

/** An agent that CR owns, with nobody else in any role. */
function setupOwned() {
  const probe = new TestLedger(ALL_SIGNERS)
  const usd = probe.asset(creator, 'usd')
  const l = new TestLedger(ALL_SIGNERS, { assets: [usd], accounts: [{ owner: CR, resourceId: usd.resourceId, amount: 5_000n }] })
  l.now = 10_000n
  const [made] = l.apply(newAgent(agentProg.id, {
    owner: CR,
    agent: AG,
    asset: usd.resourceId,
    computeProviders: [P1],
    verifiers: [V1],
    minRunwayReserve: 300n,
    maxPerTx: 200n,
    maxEpochDrawdown: 500n,
    maxComputePerEpoch: 250n,
    epochMs: EPOCH_MS,
    longestTaskMs: 5_000n,
    initialFunding: { from: CR, amount: 1_500n },
  }))
  const treasury: Contract = { at: made!, program: agentProg.id }
  const state = () => AgentState.decode(l.state.said(treasury.at, AGENT_KEY)!)
  const gov = () => GovernanceState.decode(l.state.said(treasury.at, GOVERNANCE_KEY)!)
  return { l, usd, treasury, state, gov }
}

function setupSovereign(initial = 2_000n, extraGov: Partial<Parameters<typeof newSovereignAgent>[1]['governance']> = {}) {
  const probe = new TestLedger(ALL_SIGNERS)
  const usd = probe.asset(creator, 'usd')
  const l = new TestLedger(ALL_SIGNERS, {
    assets: [usd],
    accounts: [{ owner: CR, resourceId: usd.resourceId, amount: 10_000n }],
  })
  l.now = 10_000n
  const [made] = l.apply(newSovereignAgent(agentProg.id, {
    creator: CR,
    agent: AG,
    asset: usd.resourceId,
    computeProviders: [P1],
    verifiers: [V1],
    minRunwayReserve: 400n,
    maxPerTx: 200n,
    maxEpochDrawdown: 600n,
    maxComputePerEpoch: 300n,
    epochMs: EPOCH_MS,
    longestTaskMs: 10_000n,
    initialFunding: initial > 0n ? { from: CR, amount: initial } : undefined,
    governance: {
      guardian: GU,
      maxPauseMs: MAX_PAUSE_MS,
      reviewer: REV,
      amendmentDelayMs: AMEND_DELAY_MS,
      caretaker: CT,
      waker: WK,
      windDownTo: ARC,
      ...extraGov,
    },
  }))
  const treasury: Contract = { at: made!, program: agentProg.id }
  const state = () => AgentState.decode(l.state.said(treasury.at, AGENT_KEY)!)
  const gov = () => GovernanceState.decode(l.state.said(treasury.at, GOVERNANCE_KEY)!)
  return { l, usd, treasury, state, gov }
}

describe('sovereign and self-governing Chronolog agents (Specs 22 & 29, issue #2)', () => {
  it('graduates irrevocably from owned to sovereign mode, disabling owner kill-switch and freeze forever', () => {
    const { l, usd, treasury, state, gov } = setupOwned()
    expect(gov().sovereign).toBe(false)

    // In owned mode, owner can dynamically amend provider/verifier lists (solving the code constraint)
    expect(l.outcome(refillCompute(treasury, usd.resourceId, AG, P2, 50n))).toBe(AGENT_REFUSAL.unknownProvider)
    l.apply(amendAgent(treasury, CR, { computeProviders: [P1, P2], verifiers: [V1, V2] }))
    // And everything else that it goes by, at once. Nobody else can
    expect(l.outcome(amendAgent(treasury, AG, { beneficiaries: [{ who: AG, shareBps: 10_000n }] }))).toBe(AGENT_REFUSAL.notAllowed)
    l.apply(amendAgent(treasury, CR, { beneficiaries: [{ who: ARC, shareBps: 1_000n }], caretaker: setRole(CT) }))
    expect([gov().beneficiaries.map(b => b.shareBps), gov().caretaker, state().verifiers]).toEqual([[1_000n], CT, [V1, V2]])
    expect(l.outcome(amendAgent(treasury, CR, { guardian: setRole(GU) }))).toBe(AGENT_REFUSAL.malformed)
    l.apply(amendAgent(treasury, CR, { beneficiaries: [], caretaker: clearRole() }))
    l.apply(refillCompute(treasury, usd.resourceId, AG, P2, 50n))
    expect(l.balance(provider2, usd)).toBe(50n)

    // Even if frozen before graduation, graduation clears owner freeze so sovereign agent is never bricked
    l.apply(setAgentFrozen(treasury, CR, true))
    expect(state().frozen).toBe(true)

    // Agent cannot graduate itself; owner graduates irrevocably
    expect(l.outcome(graduateAgent(treasury, AG, { guardian: GU, maxPauseMs: MAX_PAUSE_MS, windDownTo: ARC }))).toBe(AGENT_REFUSAL.notAllowed)
    // Who gets what is left has to stand there: nobody could say so for it later
    expect(l.outcome(graduateAgent(treasury, CR, { guardian: GU, maxPauseMs: MAX_PAUSE_MS } as never))).toBe(AGENT_REFUSAL.malformed)
    l.apply(graduateAgent(treasury, CR, {
      guardian: GU,
      maxPauseMs: MAX_PAUSE_MS,
      reviewer: REV,
      amendmentDelayMs: AMEND_DELAY_MS,
      caretaker: CT,
      windDownTo: ARC,
    }))
    expect(gov().sovereign).toBe(true)
    expect(state().frozen).toBe(false)

    // After graduation: creator/owner kill-switch, freeze, direct amend, and re-graduation are permanently locked!
    expect(l.outcome(killAgent(treasury, usd.resourceId, CR, CR))).toBe(AGENT_REFUSAL.sovereignLocked)
    expect(l.outcome(setAgentFrozen(treasury, CR, true))).toBe(AGENT_REFUSAL.sovereignLocked)
    expect(l.outcome(amendAgent(treasury, CR, { constitution: state().constitution }))).toBe(AGENT_REFUSAL.sovereignLocked)
    expect(l.outcome(amendAgent(treasury, CR, { computeProviders: [P1], verifiers: [V1] }))).toBe(AGENT_REFUSAL.sovereignLocked)
    expect(l.outcome(graduateAgent(treasury, CR, { guardian: GU, maxPauseMs: MAX_PAUSE_MS, windDownTo: ARC }))).toBe(AGENT_REFUSAL.sovereignLocked)

    // Graduated agent keeps spending & reinvesting its own earnings
    l.apply(agentSpend(treasury, usd.resourceId, AG, SUP, 100n))
    expect(l.balance(supplier, usd)).toBe(100n)
  })

  it('lets an owned agent neither change its own limits nor keep what is left', () => {
    const { l, usd, treasury, state, gov } = setupOwned()
    const wider = { ...state().constitution, maxPerTx: 1_500n, minRunwayReserve: 0n }

    // It may propose, and its word approves nothing
    l.apply(proposeAmendment(treasury, AG, 0n, { constitution: wider }))
    expect(AmendmentProposal.decode(l.state.said(treasury.at, amendKey(0n))!)).toMatchObject({ agentApproved: false, readyAtMs: null })
    expect(l.outcome(approveAmendment(treasury, AG, 0n))).toBe(AGENT_REFUSAL.notAllowed)
    expect(l.outcome(enactAmendment(treasury, 0n, AG))).toBe(AGENT_REFUSAL.approvalRequired)
    expect(l.outcome(cancelAmendment(treasury, AG, 0n))).toBe(AGENT_REFUSAL.notAllowed)
    // Its owner decides, also while it sleeps
    l.apply(sleepAgent(treasury, AG))
    l.apply(approveAmendment(treasury, CR, 0n))
    l.apply(enactAmendment(treasury, 0n, OP))
    expect(state().constitution.maxPerTx).toBe(1_500n)
    l.apply(wakeAgent(treasury, AG))

    // A freeze holds up its retirement too, and not its owner's word
    l.apply(setAgentFrozen(treasury, CR, true))
    expect(l.outcome(retireAgent(treasury, AG))).toBe(AGENT_REFUSAL.frozen)
    expect(l.outcome(retireAgent(treasury, CR))).toBe('accepted')
    l.apply(setAgentFrozen(treasury, CR, false))
    l.apply(retireAgent(treasury, AG))
    expect(gov().lifecycle).toBe(AGENT_LIFECYCLE.retired)
    expect(l.outcome(windDownAgent(treasury, usd.resourceId, [AG], AG))).not.toBe('accepted')
    l.apply(windDownAgent(treasury, usd.resourceId, [CR], AG))
    expect([l.balance(agentKey, usd), l.balance(creator, usd), l.balance(treasury.at, usd)]).toEqual([0n, 5_000n, 0n])
  })

  it('leaves an owner who let it go no proposal to take it back with', () => {
    const { l, treasury, state } = setupOwned()
    l.apply(proposeAmendment(treasury, CR, 0n, { agent: CR }))
    expect(l.outcome(enactAmendment(treasury, 0n, CR))).toBe('accepted')
    l.apply(graduateAgent(treasury, CR, { guardian: GU, maxPauseMs: MAX_PAUSE_MS, windDownTo: ARC }))
    expect(l.outcome(enactAmendment(treasury, 0n, CR))).toBe(AGENT_REFUSAL.noProposal)
    expect(l.outcome(approveAmendment(treasury, AG, 0n))).toBe(AGENT_REFUSAL.noProposal)
    // What it proposes itself from now on counts
    l.apply(proposeAmendment(treasury, AG, 1n, { agent: AG2 }))
    l.apply(enactAmendment(treasury, 1n, OP))
    expect(state().agent).toEqual(AG2)
  })

  it('lets a sovereign agent give nobody its money beside its reviewer, and always have somebody for what is left', () => {
    const { l, usd, treasury, gov } = setupSovereign(1_400n)
    // To name its own key as beneficiary or heir, and retire, would pay it the reserve too. Alone it can't
    l.apply(proposeAmendment(treasury, AG, 0n, { beneficiaries: [{ who: AG, shareBps: 10_000n }], windDownTo: setRole(AG) }))
    l.now += 10n * AMEND_DELAY_MS
    expect(l.outcome(enactAmendment(treasury, 0n, AG))).toBe(AGENT_REFUSAL.approvalRequired)
    expect([gov().beneficiaries, gov().windDownTo]).toEqual([[], ARC])
    // Nobody can leave it without an heir, whoever agrees, neither later nor from the beginning
    expect(l.outcome(proposeAmendment(treasury, { signers: [AG, REV] }, 1n, { windDownTo: clearRole() }))).toBe(AGENT_REFUSAL.malformed)
    const { epochMs, longestTaskMs, maxPerTx, maxEpochDrawdown, minRunwayReserve, maxComputePerEpoch } = AgentState.decode(l.state.said(treasury.at, AGENT_KEY)!).constitution
    expect(l.outcome(newAgent(agentProg.id, {
      owner: CR, agent: AG2, asset: usd.resourceId, computeProviders: [], verifiers: [], epochMs, longestTaskMs, maxPerTx, maxEpochDrawdown, minRunwayReserve, maxComputePerEpoch,
      governance: { sovereign: true },
    }))).toBe(AGENT_REFUSAL.malformed)
    // Another heir, on both their words and after the delay
    l.apply(proposeAmendment(treasury, { signers: [AG, REV] }, 1n, { windDownTo: setRole(SUP) }))
    expect(l.outcome(enactAmendment(treasury, 1n, OP))).toBe(AGENT_REFUSAL.notReady)
    l.now += AMEND_DELAY_MS
    l.apply(enactAmendment(treasury, 1n, OP))
    l.apply(retireAgent(treasury, AG))
    l.apply(windDownAgent(treasury, usd.resourceId, [SUP], OP))
    expect([l.balance(supplier, usd), l.balance(agentKey, usd)]).toEqual([1_400n, 0n])
  })

  it('counts no approval of a key or a reviewer that it has no more', () => {
    const { l, treasury, state, gov } = setupSovereign()
    // All of it is approved and ready when the key is replaced
    l.apply(proposeAmendment(treasury, { signers: [AG, REV] }, 0n, { windDownTo: setRole(AG) }))
    l.apply(setSuccessor(treasury, AG, { key: SUC, codeHash: null, readyAtMs: l.now }))
    l.now += AMEND_DELAY_MS
    expect(l.outcome(enactAmendment(treasury, 0n, OP))).toBe('accepted')
    l.apply(activateSuccessor(treasury, SUC))
    expect([state().agent, gov().firstProposal]).toEqual([SUC, 1n])
    expect(l.outcome(enactAmendment(treasury, 0n, OP))).toBe(AGENT_REFUSAL.noProposal)
    // So with another reviewer
    l.apply(proposeAmendment(treasury, { signers: [SUC, REV] }, 1n, { reviewer: setRole(OP) }))
    l.apply(proposeAmendment(treasury, { signers: [SUC, REV] }, 2n, { amendmentDelayMs: 0n }))
    l.now += AMEND_DELAY_MS
    l.apply(enactAmendment(treasury, 1n, GU))
    expect(l.outcome(enactAmendment(treasury, 2n, GU))).toBe(AGENT_REFUSAL.noProposal)
    l.apply(proposeAmendment(treasury, SUC, 3n, { maxPauseMs: 1n }))
    expect(l.outcome(approveAmendment(treasury, REV, 3n))).toBe(AGENT_REFUSAL.notAllowed)
    l.apply(approveAmendment(treasury, OP, 3n))
    expect(inspectAgentGovernance({
      state: state(), governance: gov(), nowMs: l.now,
      proposals: [2n, 3n].map(proposalId => ({ proposalId, proposal: AmendmentProposal.decode(l.state.said(treasury.at, amendKey(proposalId))!) })),
    }).pendingAmendments.map(p => p.proposalId)).toEqual([3n])
  })

  it('enforces the Atlas beneficiary scenario: creator cannot claim surplus, agent and reviewer later appoint creator on their own terms', () => {
    const { l, usd, treasury, gov } = setupSovereign(1_400n)
    // Sovereign from genesis: creator has no kill-switch from day 1
    expect(l.outcome(killAgent(treasury, usd.resourceId, CR, CR))).toBe(AGENT_REFUSAL.sovereignLocked)

    // Nobody names a beneficiary at once, and creator and caretaker can't even propose one; creator gets nothing
    const claim = { beneficiaries: [{ who: CR, shareBps: 2_000n }] }
    for (const requester of [CR, GU, CT, REV, AG]) expect(l.outcome(amendAgent(treasury, requester, claim))).toBe(AGENT_REFUSAL.sovereignLocked)
    for (const requester of [CR, CT]) expect(l.outcome(proposeAmendment(treasury, requester, 0n, claim))).toBe(AGENT_REFUSAL.notAllowed)
    expect(gov().beneficiaries).toEqual([])
    expect(l.balance(creator, usd)).toBe(8_600n) // only original non-deposited balance

    // A year later, Atlas appoints creator as 20% beneficiary (capped at 300) and archive at 30%: with its reviewer, and after the delay
    l.now += 365n * 86_400_000n
    l.apply(proposeAmendment(treasury, AG, 0n, { beneficiaries: [{ who: CR, shareBps: 2_000n, cap: 300n }, { who: ARC, shareBps: 3_000n }] }))
    expect(l.outcome(enactAmendment(treasury, 0n, AG))).toBe(AGENT_REFUSAL.approvalRequired)
    l.apply(approveAmendment(treasury, REV, 0n))
    expect(l.outcome(enactAmendment(treasury, 0n, AG))).toBe(AGENT_REFUSAL.notReady)
    l.now += AMEND_DELAY_MS
    l.apply(enactAmendment(treasury, 0n, AG))
    expect(gov().beneficiaries).toHaveLength(2)

    // Beneficiary has zero governance/spending veto and cannot force a distribution
    expect(l.outcome(distributeSurplus(treasury, usd.resourceId, CR, 500n, [CR, ARC]))).toBe(AGENT_REFUSAL.notAllowed)
    expect(l.outcome(agentSpend(treasury, usd.resourceId, CR, CR, 10n))).toBe(AGENT_REFUSAL.notAllowed)

    // Balance 1400, encumbered 0, minRunwayReserve 400 -> distributable surplus is 1000
    expect(l.outcome(distributeSurplus(treasury, usd.resourceId, AG, 1_001n, [CR, ARC]))).toBe(AGENT_REFUSAL.overLimit)
    l.apply(distributeSurplus(treasury, usd.resourceId, AG, 1_000n, [CR, ARC]))
    expect(l.balance(creator, usd)).toBe(8_600n + 200n) // 20% of 1000
    expect(l.balance(archive, usd)).toBe(300n) // 30% of 1000
    expect(l.balance(treasury.at, usd)).toBe(900n) // 400 reserve + 500 retained

    // Second distribution respects creator's 300 cap (only 100 remaining room for creator)
    l.apply(fundAgent(treasury, usd.resourceId, CR, 500n)) // held = 1400, surplus = 1000
    l.apply(distributeSurplus(treasury, usd.resourceId, AG, 1_000n, [CR, ARC]))
    expect(gov().beneficiaries[0]!.paid).toBe(300n) // capped at 300 (paid 200 + 100)
    expect(l.balance(archive, usd)).toBe(600n)
  })

  it('enforces time-bounded guardian pauses that forbid seizure and auto-expire without human intervention', () => {
    const { l, usd, treasury, gov } = setupSovereign(1_500n)
    // Post an in-flight subtask before pause
    l.apply(postSubtask(treasury, AG, { number: 0n, worker: W, verifier: V1, budget: 150n, deadlineMs: l.now + 8_000n }))

    // Guardian cannot exceed maxPauseMs or pause for 0
    expect(l.outcome(guardianPause(treasury, GU, 0n))).toBe(AGENT_REFUSAL.overLimit)
    expect(l.outcome(guardianPause(treasury, GU, MAX_PAUSE_MS + 1n))).toBe(AGENT_REFUSAL.overLimit)
    // Non-guardian cannot invoke guardianPause
    expect(l.outcome(guardianPause(treasury, CR, 1_000n))).toBe(AGENT_REFUSAL.notAllowed)

    // Guardian pauses for 5_000ms
    l.apply(guardianPause(treasury, GU, MAX_PAUSE_MS))
    expect(gov().pausedUntilMs).toBe(l.now + MAX_PAUSE_MS)
    // Nor can the agent get round it by retiring, which pays everything out
    expect(l.outcome(retireAgent(treasury, AG))).toBe(AGENT_REFUSAL.frozen)

    // During pause: new spends, compute refills, and subtasks are refused
    expect(l.outcome(agentSpend(treasury, usd.resourceId, AG, SUP, 50n))).toBe(AGENT_REFUSAL.frozen)
    expect(l.outcome(refillCompute(treasury, usd.resourceId, AG, P1, 50n))).toBe(AGENT_REFUSAL.frozen)
    expect(l.outcome(postSubtask(treasury, AG, { number: 1n, worker: W, verifier: V1, budget: 50n, deadlineMs: l.now + 5_000n })))
      .toBe(AGENT_REFUSAL.frozen)

    // Guardian CANNOT withdraw or seize funds
    expect(l.outcome(agentSpend(treasury, usd.resourceId, GU, GU, 50n))).toBe(AGENT_REFUSAL.notAllowed)
    expect(l.outcome(killAgent(treasury, usd.resourceId, GU, GU))).toBe(AGENT_REFUSAL.sovereignLocked)
    expect(l.balance(guardian, usd)).toBe(0n)

    // Existing in-flight subtask STILL settles while guardian-paused!
    const verdict = signSubtaskVerdict(l.ref, treasury.at, 0n, idOf('paused-delivery'), verifier1)
    l.apply(settleSubtask(treasury, usd.resourceId, { number: 0n, worker: W, artifactHash: idOf('paused-delivery') }, { verdict, submitter: W }))
    expect(l.balance(worker, usd)).toBe(150n)

    // Pause is still active at pausedUntilMs - 1
    l.now += MAX_PAUSE_MS - 1n
    expect(l.outcome(agentSpend(treasury, usd.resourceId, AG, SUP, 50n))).toBe(AGENT_REFUSAL.frozen)

    // Pause auto-expires at pausedUntilMs -> spending resumes automatically!
    l.now += 1n
    l.apply(agentSpend(treasury, usd.resourceId, AG, SUP, 50n))
    expect(l.balance(supplier, usd)).toBe(50n)

    // Early unpause works via guardian OR agent+reviewer together (not agent alone)
    l.apply(guardianPause(treasury, GU, MAX_PAUSE_MS))
    expect(l.outcome(guardianUnpause(treasury, AG))).toBe(AGENT_REFUSAL.notAllowed)
    l.apply(guardianUnpause(treasury, { signers: [AG, REV] }))
    l.apply(agentSpend(treasury, usd.resourceId, AG, SUP, 25n))
    expect(l.balance(supplier, usd)).toBe(75n)
  })

  it('enforces payee-locked order authorizations and replay/double-charge idempotency across retries and key rotations', () => {
    const { l, usd, treasury } = setupSovereign(2_000n)
    const ref1 = idOf('order-1')
    const ref2 = idOf('order-2')
    const refExpired = idOf('order-expired')

    // 1. On-ledger authorizeOrder + executeOrder
    l.apply(authorizeOrder(treasury, AG, {
      orderRef: ref1,
      payee: SUP,
      maxAmount: 120n,
      compute: false,
      expiresAtMs: l.now + 5_000n,
    }))
    // Rogue operator tries to divert payment to itself -> refused by money book because contract pays locked SUP!
    expect(l.outcome(executeOrder(treasury, usd.resourceId, { orderRef: ref1, payee: OP, amount: 100n, submitter: OP })))
      .not.toBe('accepted')
    // Over-max amount refused
    expect(l.outcome(executeOrder(treasury, usd.resourceId, { orderRef: ref1, payee: SUP, amount: 121n, submitter: OP })))
      .toBe(AGENT_REFUSAL.overLimit)
    // Nobody else settles it for less than it says: it can be paid once only
    expect(l.outcome(executeOrder(treasury, usd.resourceId, { orderRef: ref1, payee: SUP, amount: 1n, submitter: OP })))
      .toBe(AGENT_REFUSAL.notAllowed)
    // The payee may take less, and anybody may submit all of it
    expect(l.outcome(executeOrder(treasury, usd.resourceId, { orderRef: ref1, payee: SUP, amount: 120n, submitter: OP }))).toBe('accepted')
    l.apply(executeOrder(treasury, usd.resourceId, { orderRef: ref1, payee: SUP, amount: 100n, submitter: SUP }))
    expect(l.balance(supplier, usd)).toBe(100n)
    expect(l.balance(operator, usd)).toBe(0n)
    expect(OrderRecord.decode(l.state.said(treasury.at, orderKey(ref1))!).paid).toBe(true)

    // Retrying the same orderRef produces zero double charge
    expect(l.outcome(executeOrder(treasury, usd.resourceId, { orderRef: ref1, payee: SUP, amount: 100n, submitter: OP })))
      .toBe(AGENT_REFUSAL.orderExists)
    expect(l.outcome(authorizeOrder(treasury, AG, {
      orderRef: ref1, payee: SUP, maxAmount: 100n, compute: false, expiresAtMs: l.now + 5_000n,
    }))).toBe(AGENT_REFUSAL.orderExists)

    // 2. Off-ledger signed OrderAuthStatement (`payOrder`)
    const order2 = { orderRef: ref2, payee: P1, maxAmount: 80n, compute: true, expiresAtMs: l.now + 5_000n }
    const auth2 = signOrderAuthorization(l.ref, treasury.at, order2, agentKey)
    // Operator substituting itself as payee fails signature check!
    expect(l.outcome(payOrder(
      treasury,
      usd.resourceId,
      { ...order2, payee: OP, amount: 80n },
      { authorization: auth2, submitter: OP },
    ))).toBe(AGENT_REFUSAL.notAllowed)
    // Nor does the agent's statement let anybody else settle it for less
    expect(l.outcome(payOrder(treasury, usd.resourceId, { ...order2, amount: 1n }, { authorization: auth2, submitter: OP }))).toBe(AGENT_REFUSAL.notAllowed)
    // Valid submission pays compute provider P1
    l.apply(payOrder(
      treasury,
      usd.resourceId,
      { ...order2, amount: 80n },
      { authorization: auth2, submitter: OP },
    ))
    expect(l.balance(provider1, usd)).toBe(80n)
    // Retrying same signed statement produces zero double charge
    expect(l.outcome(payOrder(
      treasury,
      usd.resourceId,
      { ...order2, amount: 80n },
      { authorization: auth2, submitter: OP },
    ))).toBe(AGENT_REFUSAL.orderExists)

    // 3. Rotate agent key via pre-approved successor; old orderRefs stay permanently idempotent AND old key cannot sign new orders
    l.apply(setSuccessor(treasury, AG, { key: SUC, codeHash: idOf('v2-code'), readyAtMs: l.now + 1_000n }))
    expect(l.outcome(activateSuccessor(treasury, SUC, idOf('v2-code')))).toBe(AGENT_REFUSAL.notReady)
    l.now += 1_000n
    expect(l.outcome(activateSuccessor(treasury, SUC, idOf('wrong-code')))).toBe(AGENT_REFUSAL.notAllowed)
    l.apply(activateSuccessor(treasury, SUC, idOf('v2-code')))

    // Replay after key rotation -> still refused!
    expect(l.outcome(executeOrder(treasury, usd.resourceId, { orderRef: ref1, payee: SUP, amount: 100n, submitter: OP })))
      .toBe(AGENT_REFUSAL.orderExists)
    expect(l.outcome(payOrder(
      treasury,
      usd.resourceId,
      { ...order2, amount: 80n },
      { authorization: auth2, submitter: OP },
    ))).toBe(AGENT_REFUSAL.orderExists)

    // Old key cannot sign a new order after rotation; successor key can
    const ref3 = idOf('order-3')
    const order3 = { orderRef: ref3, payee: SUP, maxAmount: 50n, compute: false, expiresAtMs: l.now + 5_000n }
    const staleAuth = signOrderAuthorization(l.ref, treasury.at, order3, agentKey)
    expect(l.outcome(payOrder(
      treasury,
      usd.resourceId,
      { ...order3, amount: 50n },
      { authorization: staleAuth, submitter: OP },
    ))).toBe(AGENT_REFUSAL.notAllowed)
    const freshAuth = signOrderAuthorization(l.ref, treasury.at, order3, successorKey)
    l.apply(payOrder(
      treasury,
      usd.resourceId,
      { ...order3, amount: 50n },
      { authorization: freshAuth, submitter: OP },
    ))
    expect(l.balance(supplier, usd)).toBe(150n)

    // Expired order refused
    const expAuth = signOrderAuthorization(l.ref, treasury.at, {
      orderRef: refExpired, payee: SUP, maxAmount: 10n, compute: false, expiresAtMs: l.now - 1n,
    }, successorKey)
    expect(l.outcome(payOrder(
      treasury,
      usd.resourceId,
      { orderRef: refExpired, payee: SUP, maxAmount: 10n, amount: 10n, compute: false, expiresAtMs: l.now - 1n },
      { authorization: expAuth, submitter: OP },
    ))).toBe(AGENT_REFUSAL.orderExpired)
  })

  it('enforces constitutional amendments (agent + reviewer + timelock), hibernation silence protection, and caretaker dormancy', () => {
    const { l, usd, treasury, state, gov } = setupSovereign(2_000n)
    const baseConst = state().constitution

    // Spend 200 (current maxPerTx) in epoch 1 -> 250 refused
    l.apply(agentSpend(treasury, usd.resourceId, AG, SUP, 200n))
    expect(l.outcome(agentSpend(treasury, usd.resourceId, AG, SUP, 250n))).toBe(AGENT_REFUSAL.overLimit)
    // New provider P2 not yet allowlisted
    expect(l.outcome(refillCompute(treasury, usd.resourceId, AG, P2, 50n))).toBe(AGENT_REFUSAL.unknownProvider)

    // Caretaker CANNOT propose, approve, or enact constitutional amendments!
    expect(l.outcome(proposeAmendment(treasury, CT, 0n, {
      constitution: { ...baseConst, maxPerTx: 300n },
    }))).toBe(AGENT_REFUSAL.notAllowed)

    // Proposal 0: raise maxPerTx to 300, add compute provider P2 + verifier V2, and bind agreed questionHash
    l.apply(proposeAmendment(treasury, AG, 0n, {
      constitution: { ...baseConst, maxPerTx: 300n },
      computeProviders: [P1, P2],
      verifiers: [V1, V2],
      questionHash: idOf('agreed-question-evidence-v1'),
    }))
    const p0 = AmendmentProposal.decode(l.state.said(treasury.at, amendKey(0n))!)
    expect([p0.agentApproved, p0.reviewerApproved, p0.readyAtMs]).toEqual([true, false, null])

    // Cannot enact without reviewer approval, and caretaker cannot substitute for reviewer
    expect(l.outcome(enactAmendment(treasury, 0n, AG))).toBe(AGENT_REFUSAL.approvalRequired)
    expect(l.outcome(approveAmendment(treasury, CT, 0n))).toBe(AGENT_REFUSAL.notAllowed)

    // Reviewer approves -> timelock starts
    l.apply(approveAmendment(treasury, REV, 0n))
    expect(l.outcome(enactAmendment(treasury, 0n, AG))).toBe(AGENT_REFUSAL.notReady)
    l.now += AMEND_DELAY_MS - 1n
    expect(l.outcome(enactAmendment(treasury, 0n, AG))).toBe(AGENT_REFUSAL.notReady)

    // Timelock elapses -> enact succeeds; epoch spend (200) is NOT forgotten; P2 now works for compute reserve!
    l.now += 1n
    l.apply(enactAmendment(treasury, 0n, OP))
    expect(state().constitution.maxPerTx).toBe(300n)
    expect(state().computeProviders).toEqual([P1, P2])
    expect(state().verifiers).toEqual([V1, V2])
    l.apply(agentSpend(treasury, usd.resourceId, AG, SUP, 300n))
    l.apply(refillCompute(treasury, usd.resourceId, AG, P2, 100n))
    expect(l.balance(provider2, usd)).toBe(100n)

    // Proposal 1: guardian cancels a pending amendment before enactment
    l.apply(proposeAmendment(treasury, { signers: [AG, REV] }, 1n, { amendmentDelayMs: 0n }))
    expect(l.outcome(cancelAmendment(treasury, CT, 1n))).toBe(AGENT_REFUSAL.notAllowed)
    l.apply(cancelAmendment(treasury, GU, 1n))
    expect(l.outcome(enactAmendment(treasury, 1n, AG))).toBe(AGENT_REFUSAL.noProposal)

    // Proposal 2: Silence during hibernation NEVER counts as yes!
    l.apply(hibernateAgent(treasury, AG))
    expect(gov().lifecycle).toBe(AGENT_LIFECYCLE.hibernating)
    // Reviewer proposes weakening amendment rules while agent is hibernating
    l.apply(proposeAmendment(treasury, REV, 2n, {
      reviewer: setRole(OP),
      amendmentDelayMs: 0n,
    }))
    // Wait 10x amendment delay while agent stays silent -> STILL refused with approvalRequired!
    l.now += 10n * AMEND_DELAY_MS
    expect(l.outcome(enactAmendment(treasury, 2n, REV))).toBe(AGENT_REFUSAL.approvalRequired)
    // Agent cannot even approve while hibernating (must wake first); caretaker cannot approve either
    expect(l.outcome(approveAmendment(treasury, AG, 2n))).toBe(AGENT_REFUSAL.notAllowed)
    expect(l.outcome(approveAmendment(treasury, CT, 2n))).toBe(AGENT_REFUSAL.notAllowed)
    expect(gov().reviewer).toEqual(REV)
    expect(gov().amendmentDelayMs).toBe(AMEND_DELAY_MS)
  })

  it('rotates the agent key while the creator is offline via cross-log Chronolog shown rows without granting amendment power', () => {
    // 1. Agent's own Identity Log (`identity` domain): holds an account.wasm identity account with recovery helpers
    const IDENTITY_LOG = { logId: sha256(utf8('agent-identity-log')), domainId: 'identity' }
    const identityLedger = new TestLedger(ALL_SIGNERS, {}, IDENTITY_LOG)
    identityLedger.now = 10_000n

    const initialRecord = AgentIdentityRecord.encode({ agent: AG, codeHash: idOf('agent-v1'), generation: 1n })
    const [identityAcctId] = identityLedger.apply({
      asks: [newAccount(
        accountProg.id,
        rules(group(1, AG), { helpers: group(2, H1, H2), waitMs: 1_000n }),
        { notes: { identity: initialRecord } },
      )],
      signers: [AG],
    })
    const identityAcct: Contract = { at: identityAcctId!, program: accountProg.id }

    // 2. Market Ledger: sovereign treasury anchored to the agent's own Identity Log via `source: 'agent-home'`
    const { l: marketLedger, usd, treasury, state, gov } = setupSovereign(2_000n, {
      identityAnchor: {
        source: 'agent-home',
        domain: 'identity',
        account: identityAcct.at,
        rowKey: noteKey('identity'),
        generation: 1n,
      },
    })

    // Pay an order under key AG before rotation
    const refBefore = idOf('bill-before-rotation')
    const orderBefore = { orderRef: refBefore, payee: SUP, maxAmount: 75n, compute: false, expiresAtMs: marketLedger.now + 20_000n }
    const authBefore = signOrderAuthorization(marketLedger.ref, treasury.at, orderBefore, agentKey)
    marketLedger.apply(payOrder(treasury, usd.resourceId, { ...orderBefore, amount: 75n }, { authorization: authBefore, submitter: OP }))
    expect(marketLedger.balance(supplier, usd)).toBe(75n)

    // Creator and AG go offline! On the Identity Log, helpers H1 + H2 recover the account to AG2 after waitMs
    identityLedger.apply(propose(identityAcct, { signers: [H1, H2] }, rules(group(1, AG2), { helpers: group(2, H1, H2), waitMs: 1_000n })))
    identityLedger.now += 1_000n
    identityLedger.apply(finish(identityAcct, H1))
    // AG2 publishes generation 2 identity record on its own Identity Log
    const rotatedRecord = AgentIdentityRecord.encode({ agent: AG2, codeHash: idOf('agent-v2'), generation: 2n })
    identityLedger.apply({
      asks: [acting(identityAcct, { signers: [AG2] }, { notes: { identity: rotatedRecord } })],
    })

    // Untrusted shown (`as: null`) is refused; wrong source name is refused
    const untrustedShown = identityLedger.show([stateKey(identityAcct.at, noteKey('identity'))], { as: null })
    expect(marketLedger.outcome(syncAgentIdentity(treasury, [untrustedShown], OP))).toBe(AGENT_REFUSAL.staleIdentity)
    const wrongSource = identityLedger.show([stateKey(identityAcct.at, noteKey('identity'))], { as: 'other-source' })
    expect(marketLedger.outcome(syncAgentIdentity(treasury, [wrongSource], OP))).toBe(AGENT_REFUSAL.staleIdentity)

    // Whoever has the old key names itself the next one
    marketLedger.apply(setSuccessor(treasury, AG, { key: SUC, codeHash: null, readyAtMs: marketLedger.now }))

    // Trusted Chronolog `shown` row syncs `s.agent` -> AG2 with zero creator involvement!
    const trustedShown = identityLedger.show([stateKey(identityAcct.at, noteKey('identity'))], { as: 'agent-home' })
    marketLedger.apply(syncAgentIdentity(treasury, [trustedShown], OP))
    expect(state().agent).toEqual(AG2)
    expect(gov().identityAnchor!.generation).toBe(2n)
    expect(gov().successor).toBe(null)
    expect(marketLedger.outcome(activateSuccessor(treasury, SUC))).toBe(AGENT_REFUSAL.notAllowed)

    // Replaying the same generation 2 shown row is refused (strictly monotonic generation)
    expect(marketLedger.outcome(syncAgentIdentity(treasury, [trustedShown], OP))).toBe(AGENT_REFUSAL.staleIdentity)

    // Old key AG can no longer spend; new key AG2 can spend; retrying bill-before-rotation produces zero double charge!
    expect(marketLedger.outcome(agentSpend(treasury, usd.resourceId, AG, SUP, 10n))).toBe(AGENT_REFUSAL.notAllowed)
    marketLedger.apply(agentSpend(treasury, usd.resourceId, AG2, SUP, 40n))
    expect(marketLedger.balance(supplier, usd)).toBe(115n)
    expect(marketLedger.outcome(payOrder(
      treasury,
      usd.resourceId,
      { ...orderBefore, amount: 75n },
      { authorization: authBefore, submitter: OP },
    ))).toBe(AGENT_REFUSAL.orderExists)

    // Key rotation alone STILL cannot bypass the independent reviewer + timelock to amend the constitution!
    marketLedger.apply(proposeAmendment(treasury, AG2, 0n, { amendmentDelayMs: 0n }))
    expect(marketLedger.outcome(enactAmendment(treasury, 0n, AG2))).toBe(AGENT_REFUSAL.approvalRequired)
  })

  it('supports sleep, wake by non-spending waker, retirement protecting existing claims, caretaker reclaim, wind-down, and fork isolation', () => {
    const { l, usd, treasury, state, gov } = setupSovereign(2_000n, {
      beneficiaries: [{ who: CR, shareBps: 2_500n }],
      windDownTo: ARC,
    })

    // Post subtask 0 before sleeping
    l.apply(postSubtask(treasury, AG, { number: 0n, worker: W, verifier: V1, budget: 150n, deadlineMs: l.now + 5_000n }))

    // Enter asleep state -> new spends refused, existing subtask still settles, waker can wake (but cannot spend!)
    l.apply(sleepAgent(treasury, AG))
    expect(gov().lifecycle).toBe(AGENT_LIFECYCLE.asleep)
    expect(l.outcome(agentSpend(treasury, usd.resourceId, AG, SUP, 10n))).toBe(AGENT_REFUSAL.inactive)
    expect(l.outcome(agentSpend(treasury, usd.resourceId, WK, WK, 10n))).toBe(AGENT_REFUSAL.notAllowed)
    l.apply(settleSubtask(treasury, usd.resourceId, { number: 0n, worker: W, artifactHash: idOf('sleep-art') }, { by: V1 }))
    expect(l.balance(worker, usd)).toBe(150n)

    // Waker wakes agent -> active again
    l.apply(wakeAgent(treasury, WK))
    expect(gov().lifecycle).toBe(AGENT_LIFECYCLE.active)

    // Post subtask 1 (will settle after retirement) and subtask 2 (will expire and be reclaimed by caretaker)
    l.apply(postSubtask(treasury, AG, { number: 1n, worker: W, verifier: V1, budget: 100n, deadlineMs: l.now + 5_000n }))
    l.apply(postSubtask(treasury, AG, { number: 2n, worker: W, verifier: V1, budget: 100n, deadlineMs: l.now + 4_000n }))

    // Snapshot a forked pre-settlement copy of the ledger (representing an old restored backup)
    const forkedLedger = new TestLedger(ALL_SIGNERS)
    forkedLedger.state = l.state
    forkedLedger.now = l.now

    // Agent retires irrevocably -> no new spends, subtasks, wake, or amendments!
    l.apply(retireAgent(treasury, AG))
    expect(gov().lifecycle).toBe(AGENT_LIFECYCLE.retired)
    expect(l.outcome(agentSpend(treasury, usd.resourceId, AG, SUP, 10n))).toBe(AGENT_REFUSAL.retired)
    expect(l.outcome(refillCompute(treasury, usd.resourceId, AG, P1, 10n))).toBe(AGENT_REFUSAL.retired)
    expect(l.outcome(postSubtask(treasury, AG, { number: 3n, worker: W, verifier: V1, budget: 10n, deadlineMs: l.now + 1_000n })))
      .toBe(AGENT_REFUSAL.retired)
    expect(l.outcome(wakeAgent(treasury, WK))).toBe(AGENT_REFUSAL.retired)
    expect(l.outcome(proposeAmendment(treasury, AG, 0n, { amendmentDelayMs: 0n }))).toBe(AGENT_REFUSAL.retired)

    // Subtask 1 STILL settles after retirement!
    const v1Art = idOf('post-retire-delivery')
    const verdict1 = signSubtaskVerdict(l.ref, treasury.at, 1n, v1Art, verifier1)
    l.apply(settleSubtask(treasury, usd.resourceId, { number: 1n, worker: W, artifactHash: v1Art }, { verdict: verdict1, submitter: W }))
    expect(l.balance(worker, usd)).toBe(250n)

    // Wind-down distributes unencumbered 1650 (1750 held - 100 encumbered for subtask 2): 25% to CR (412), 75% to ARC (1238)
    const crBefore = l.balance(creator, usd)
    l.apply(windDownAgent(treasury, usd.resourceId, [CR, ARC], CT))
    expect(l.balance(creator, usd) - crBefore).toBe(412n)
    expect(l.balance(archive, usd)).toBe(1_238n)
    expect(l.balance(treasury.at, usd)).toBe(100n) // subtask 2's 100 still protected!
    expect(state().encumbered).toBe(100n)

    // After subtask 2's deadline, caretaker reclaims it and sweeps the final 100 via windDown!
    l.now += 4_000n
    l.apply(reclaimSubtask(treasury, CT, 2n))
    l.apply(windDownAgent(treasury, usd.resourceId, [CR, ARC], CT))
    expect(l.balance(creator, usd) - crBefore).toBe(412n + 25n)
    expect(l.balance(archive, usd)).toBe(1_238n + 75n)
    expect(l.balance(treasury.at, usd)).toBe(0n)

    // Forked old copy: even though the old backup still shows subtask 1 unpaid, replaying its settlement on
    // the canonical ledger is unconditionally refused — zero second claim on settled obligations!
    expect(l.outcome(settleSubtask(treasury, usd.resourceId, { number: 1n, worker: W, artifactHash: v1Art }, { verdict: verdict1, submitter: W })))
      .toBe(AGENT_REFUSAL.noTask)
    // Meanwhile the old fork has its own isolated state and cannot touch the canonical treasury
    forkedLedger.apply(settleSubtask(treasury, usd.resourceId, { number: 1n, worker: W, artifactHash: v1Art }, { verdict: verdict1, submitter: W }))
    expect(l.balance(worker, usd)).toBe(250n) // canonical ledger completely unaffected
  })

  it('inspectAgentGovernance reports mode, pause expiry, distributable surplus, beneficiary caps, and amendment timelock readiness', () => {
    const { l, usd, treasury, state, gov } = setupSovereign(2_000n, {
      beneficiaries: [{ who: CR, shareBps: 2_000n, cap: 500n }],
      amendmentDelayMs: 5_000n,
      maxPauseMs: 4_000n,
    })

    // Reserve 200 in subtask + pause for 3000ms + propose & approve amendment 0
    l.apply(postSubtask(treasury, AG, { number: 0n, worker: W, verifier: V1, budget: 200n, deadlineMs: l.now + 10_000n }))
    l.apply(guardianPause(treasury, GU, 3_000n))
    l.apply(proposeAmendment(treasury, AG, 0n, { maxPauseMs: 2_000n }))
    l.apply(approveAmendment(treasury, REV, 0n))

    const proposal0 = AmendmentProposal.decode(l.state.said(treasury.at, amendKey(0n))!)
    const pausedView = inspectAgentGovernance({
      state: state(),
      governance: gov(),
      proposals: [{ proposalId: 0n, proposal: proposal0 }],
      nowMs: l.now + 1_000n,
    })
    expect(pausedView.mode).toBe('sovereign')
    expect(pausedView.lifecycle).toBe('active')
    expect(pausedView.guardianPaused).toBe(true)
    expect(pausedView.pauseRemainingMs).toBe(2_000n)
    expect(pausedView.canSpend).toBe(false)
    expect(pausedView.canEnactAmendments).toBe(true)
    expect(pausedView.unencumbered).toBe(1_800n)
    expect(pausedView.minRunwayReserve).toBe(400n)
    expect(pausedView.distributableSurplus).toBe(1_400n) // 1800 - 400 reserve
    expect(pausedView.beneficiaries[0]?.remainingCap).toBe(500n)
    expect(pausedView.pendingAmendments[0]).toMatchObject({
      proposalId: 0n,
      agentApproved: true,
      reviewerApproved: true,
      readyToEnact: false,
      remainingDelayMs: 4_000n,
    })

    // After pause auto-expires and amendment timelock elapses
    const readyView = inspectAgentGovernance({
      state: state(),
      governance: gov(),
      proposals: [{ proposalId: 0n, proposal: proposal0 }],
      nowMs: l.now + 5_000n,
    })
    expect(readyView.guardianPaused).toBe(false)
    expect(readyView.pauseRemainingMs).toBe(0n)
    expect(readyView.canSpend).toBe(true)
    expect(readyView.pendingAmendments[0]).toMatchObject({
      readyToEnact: true,
      remainingDelayMs: 0n,
    })
  })
})
