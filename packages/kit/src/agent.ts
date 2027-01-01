import {
  codec, concatBytes, statementType, utf8,
  type Of, type ShownPart, type SignedStatement,
} from '@chronolog-ledger/core'
import type { Speaking } from './account.js'
import {
  newContract, signStatement,
  type Asking, type Contract, type IntentPlan, type LedgerId, type Party, type Signer,
} from './intent.js'

/**
 * A purse for an economically autonomous agent, from owner-controlled allowances to sovereign self-governance
 * (`crates/contracts/agent`, Specs 22 & 29).
 *
 * - In owned mode (Stages 1–4): the agent spends within its constitution (`minRunwayReserve`, `maxPerTx`,
 *   `maxEpochDrawdown`, `maxComputePerEpoch`), and the owner may freeze, amend, invoke `killSwitch`,
 *   or irrevocably `graduate` the treasury into sovereign mode.
 * - In sovereign mode (Stage 5, or sovereign from genesis): no owner kill-switch or unilateral freeze can seize
 *   funds. Powers are separated across `guardian` (time-bounded pause + amendment cancel), `reviewer` (amendment
 *   co-approval), `beneficiaries` (surplus share with zero governance veto, named by amendment), `caretaker` (settle/reclaim existing
 *   obligations with dormant amendment power), `waker` (wake from sleep/hibernation without spend authority),
 *   payee-locked idempotent orders (`authorizeOrder`/`executeOrder`/`payOrder`), constitutional timelocked
 *   amendments (`proposeAmendment`/`approveAmendment`/`enactAmendment`), cross-log identity anchor sync via
 *   Chronolog `shown` rows (`syncAgentIdentity`), and orderly retirement (`retireAgent`/`windDownAgent`).
 */
const { amount, choice, domainId, flag, id, list, nullable, raw, record, str, u64 } = codec

export const AgentConstitution = record({
  epochMs: u64,
  maxPerTx: amount,
  maxEpochDrawdown: amount,
  minRunwayReserve: amount,
  maxComputePerEpoch: amount,
  longestTaskMs: u64,
})
export type AgentConstitution = Of<typeof AgentConstitution>

export const AgentState = record({
  /** What was put in with `begin` and `fund` and hasn't left. Anything else that somebody sends is a gift, which nothing here counts. */
  held: amount,
  agent: id,
  asset: id,
  epoch: u64,
  owner: id,
  frozen: flag,
  encumbered: amount,
  computeSpent: amount,
  constitution: AgentConstitution,
  economicSpent: amount,
  computeProviders: list(id),
  verifiers: list(id),
  /** How many tasks there have been: the next one's number. */
  tasks: u64,
})
export type AgentState = Of<typeof AgentState>

export const BeneficiarySpec = record({
  who: id,
  shareBps: u64,
  cap: nullable(amount),
})
export type BeneficiarySpec = Of<typeof BeneficiarySpec>

export const Beneficiary = record({
  who: id,
  shareBps: u64,
  cap: nullable(amount),
  paid: amount,
})
export type Beneficiary = Of<typeof Beneficiary>

export const SuccessorPolicy = record({
  key: id,
  codeHash: nullable(id),
  readyAtMs: u64,
})
export type SuccessorPolicy = Of<typeof SuccessorPolicy>

export const IdentityAnchor = record({
  source: str,
  domain: domainId,
  account: id,
  rowKey: raw,
  generation: u64,
})
export type IdentityAnchor = Of<typeof IdentityAnchor>

export const AgentIdentityRecord = record({
  agent: id,
  codeHash: nullable(id),
  generation: u64,
})
export type AgentIdentityRecord = Of<typeof AgentIdentityRecord>

export const GovernanceOpening = record({
  sovereign: flag,
  guardian: nullable(id),
  maxPauseMs: u64,
  reviewer: nullable(id),
  amendmentDelayMs: u64,
  caretaker: nullable(id),
  waker: nullable(id),
  windDownTo: nullable(id),
  beneficiaries: list(BeneficiarySpec),
  identityAnchor: nullable(IdentityAnchor),
})
export type GovernanceOpening = Of<typeof GovernanceOpening>

export const GovernanceState = record({
  sovereign: flag,
  guardian: nullable(id),
  maxPauseMs: u64,
  pausedUntilMs: u64,
  reviewer: nullable(id),
  amendmentDelayMs: u64,
  caretaker: nullable(id),
  waker: nullable(id),
  windDownTo: nullable(id),
  beneficiaries: list(Beneficiary),
  lifecycle: u64,
  proposals: u64,
  /** Proposals before this one count no more: since it was let go, or whoever approves changed. */
  firstProposal: u64,
  successor: nullable(SuccessorPolicy),
  identityAnchor: nullable(IdentityAnchor),
})
export type GovernanceState = Of<typeof GovernanceState>

export const RoleChange = choice({
  keep: {},
  set: { member: id },
  clear: {},
})
export type RoleChange = Of<typeof RoleChange>

/** What is to be another way. An owner does it at once (`amendAgent`), and an agent without one by an amendment (`proposeAmendment`). */
export const AmendmentChange = record({
  constitution: nullable(AgentConstitution),
  computeProviders: nullable(list(id)),
  verifiers: nullable(list(id)),
  agent: nullable(id),
  guardian: RoleChange,
  maxPauseMs: nullable(u64),
  reviewer: RoleChange,
  amendmentDelayMs: nullable(u64),
  caretaker: RoleChange,
  waker: RoleChange,
  windDownTo: RoleChange,
  questionHash: nullable(id),
  beneficiaries: nullable(list(BeneficiarySpec)),
  identityAnchor: nullable(IdentityAnchor),
})
export type AmendmentChange = Of<typeof AmendmentChange>

export const AmendmentProposal = record({
  change: AmendmentChange,
  proposedAtMs: u64,
  readyAtMs: nullable(u64),
  /** By whoever the purse belongs to: the agent once it is sovereign, and its owner before. */
  agentApproved: flag,
  reviewerApproved: flag,
})
export type AmendmentProposal = Of<typeof AmendmentProposal>

export const OrderRecord = record({
  payee: id,
  maxAmount: amount,
  compute: flag,
  expiresAtMs: u64,
  paid: flag,
})
export type OrderRecord = Of<typeof OrderRecord>

export const OrderAuthStatement = record({
  agent: id,
  orderRef: id,
  payee: id,
  maxAmount: amount,
  compute: flag,
  expiresAtMs: u64,
})
export type OrderAuthStatement = Of<typeof OrderAuthStatement>

export const AgentSubtask = record({
  budget: amount,
  worker: id,
  verifier: id,
  deadlineMs: u64,
})
export type AgentSubtask = Of<typeof AgentSubtask>

export const SubtaskVerdict = record({
  agent: id,
  subtask: u64,
  artifactHash: id,
})
export type SubtaskVerdict = Of<typeof SubtaskVerdict>

/** What an agent's treasury begins with. */
export const AgentOpening = record({
  agent: id,
  asset: id,
  owner: id,
  amount,
  epochMs: u64,
  maxPerTx: amount,
  computeProviders: list(id),
  maxEpochDrawdown: amount,
  minRunwayReserve: amount,
  maxComputePerEpoch: amount,
  verifiers: list(id),
  longestTaskMs: u64,
  governance: nullable(GovernanceOpening),
})

export const AgentWish = choice({
  fund: { amount },
  spend: { payee: id, amount },
  refillCompute: { amount, provider: id },
  postSubtask: { budget: amount, worker: id, subtask: u64, verifier: id, deadlineMs: u64 },
  settleSubtask: { subtask: u64, artifactHash: id },
  reclaimSubtask: { subtask: u64 },
  setFrozen: { frozen: flag },
  amend: { change: AmendmentChange },
  killSwitch: { payee: id },
  graduate: { governance: GovernanceOpening },
  guardianPause: { durationMs: u64 },
  guardianUnpause: {},
  distributeSurplus: { amount },
  authorizeOrder: { orderRef: id, payee: id, maxAmount: amount, compute: flag, expiresAtMs: u64 },
  executeOrder: { orderRef: id, amount },
  payOrder: { orderRef: id, payee: id, amount, maxAmount: amount, compute: flag, expiresAtMs: u64 },
  proposeAmendment: { proposalId: u64, change: AmendmentChange },
  approveAmendment: { proposalId: u64 },
  cancelAmendment: { proposalId: u64 },
  enactAmendment: { proposalId: u64 },
  setSuccessor: { successor: nullable(SuccessorPolicy) },
  activateSuccessor: { codeHash: nullable(id) },
  syncIdentity: {},
  setLifecycle: { state: u64 },
  windDown: {},
})
export type AgentWish = Of<typeof AgentWish>

export const AGENT_KEY = utf8('agent')
export const GOVERNANCE_KEY = utf8('governance')
export function taskKey(number: bigint): Uint8Array {
  const count = new Uint8Array(8)
  new DataView(count.buffer).setBigUint64(0, number, false)
  return concatBytes(utf8('task/'), count)
}
export function orderKey(orderRef: Uint8Array): Uint8Array {
  return concatBytes(utf8('order/'), orderRef)
}
export function amendKey(proposalId: bigint): Uint8Array {
  const count = new Uint8Array(8)
  new DataView(count.buffer).setBigUint64(0, proposalId, false)
  return concatBytes(utf8('amend/'), count)
}
export const SUBTASK_VERDICT_TYPE = statementType('chronolog-ledger/agent/subtask-verdict/v1')
export const ORDER_AUTH_TYPE = statementType('chronolog-ledger/agent/order-auth/v1')

export const AGENT_LIFECYCLE = {
  active: 0n,
  asleep: 1n,
  hibernating: 2n,
  retired: 3n,
} as const

/** Refusal codes returned by `agent.wasm`. */
export const AGENT_REFUSAL = {
  notNamed: 'no:1',
  malformed: 'no:2',
  notAllowed: 'no:3',
  frozen: 'no:4',
  overLimit: 'no:5',
  unknownProvider: 'no:6',
  taskExists: 'no:7',
  noTask: 'no:8',
  notExpired: 'no:9',
  thereAlready: 'no:10',
  unknownVerifier: 'no:11',
  outOfTurn: 'no:12',
  sovereignLocked: 'no:13',
  retired: 'no:14',
  inactive: 'no:15',
  orderExists: 'no:16',
  noOrder: 'no:17',
  orderExpired: 'no:18',
  noProposal: 'no:19',
  notReady: 'no:20',
  approvalRequired: 'no:21',
  staleIdentity: 'no:22',
} as const

type Authority = Uint8Array | Speaking
const speakingOf = (by: Authority | undefined): { readonly signers?: readonly Uint8Array[]; readonly after?: readonly Asking[] } => {
  if (!by) return {}
  if (by instanceof Uint8Array) return { signers: [by] }
  return { ...(by.signers ? { signers: by.signers } : {}), ...(by.accounts ? { after: by.accounts } : {}) }
}

export interface BeneficiaryInput {
  readonly who: Uint8Array
  readonly shareBps: bigint
  readonly cap?: bigint | null
}
const toBeneficiary = (b: BeneficiaryInput): BeneficiarySpec => ({ who: b.who, shareBps: b.shareBps, cap: b.cap ?? null })

export interface GovernanceOpeningInput {
  readonly sovereign: boolean
  readonly guardian?: Uint8Array | null
  readonly maxPauseMs?: bigint
  readonly reviewer?: Uint8Array | null
  readonly amendmentDelayMs?: bigint
  readonly caretaker?: Uint8Array | null
  readonly waker?: Uint8Array | null
  /** Who gets what is left at the end. A sovereign agent has to name somebody; an owned one's is its owner's else. */
  readonly windDownTo?: Uint8Array | null
  readonly beneficiaries?: readonly BeneficiaryInput[]
  readonly identityAnchor?: IdentityAnchor | null
}

/** What an agent without an owner is governed by. Who gets what is left has to stand there: nobody could say it for the agent later, and it can't be the agent's. */
export type SovereignGovernanceInput = Omit<GovernanceOpeningInput, 'sovereign' | 'windDownTo'> & { readonly windDownTo: Uint8Array }

function toGovernanceOpening(g: GovernanceOpeningInput): GovernanceOpening {
  return {
    sovereign: g.sovereign,
    guardian: g.guardian ?? null,
    maxPauseMs: g.maxPauseMs ?? 0n,
    reviewer: g.reviewer ?? null,
    amendmentDelayMs: g.amendmentDelayMs ?? 0n,
    caretaker: g.caretaker ?? null,
    waker: g.waker ?? null,
    windDownTo: g.windDownTo ?? null,
    beneficiaries: (g.beneficiaries ?? []).map(toBeneficiary),
    identityAnchor: g.identityAnchor ?? null,
  }
}

export interface NewAgentParams {
  readonly owner: Uint8Array
  readonly agent: Uint8Array
  readonly asset: Uint8Array
  readonly computeProviders: readonly Uint8Array[]
  readonly minRunwayReserve: bigint
  readonly maxPerTx: bigint
  readonly maxEpochDrawdown: bigint
  readonly maxComputePerEpoch: bigint
  readonly epochMs: bigint
  /** Who may say that a task is done. */
  readonly verifiers: readonly Uint8Array[]
  /** How far away a task's deadline may be, and so how long promised money may take to come back. */
  readonly longestTaskMs: bigint
  /** Optional governance & sovereign configuration (omit for default owner-controlled mode). */
  readonly governance?: GovernanceOpeningInput | null
  /** Authority speaking for `owner` (defaults to signing directly as `owner`). */
  readonly by?: Authority
  /** Optional initial deposit into the newly created treasury in the same transaction. */
  readonly initialFunding?: { readonly from: Party; readonly amount: bigint }
}

/** Create a new autonomous agent treasury under `owner`'s constitution (or sovereign from genesis via `governance`). */
export function newAgent(program: Uint8Array, params: NewAgentParams): IntentPlan {
  const input = AgentOpening.encode({
    owner: params.owner,
    amount: params.initialFunding?.amount ?? 0n,
    agent: params.agent,
    asset: params.asset,
    computeProviders: params.computeProviders,
    minRunwayReserve: params.minRunwayReserve,
    maxPerTx: params.maxPerTx,
    maxEpochDrawdown: params.maxEpochDrawdown,
    maxComputePerEpoch: params.maxComputePerEpoch,
    epochMs: params.epochMs,
    verifiers: params.verifiers,
    longestTaskMs: params.longestTaskMs,
    governance: params.governance ? toGovernanceOpening(params.governance) : null,
  })
  const at: Asking = { ...newContract(program, input), ...speakingOf(params.by ?? params.owner) }
  if (!params.initialFunding) return { asks: [at] }
  const { from, amount: initialAmount } = params.initialFunding
  return {
    asks: [at],
    gives: [{ from: { owner: from, resourceId: params.asset }, amount: initialAmount, to: at }],
  }
}

/** Convenience builder for creating a sovereign agent treasury from genesis (no owner kill-switch from day one). */
export function newSovereignAgent(
  program: Uint8Array,
  params: Omit<NewAgentParams, 'governance' | 'owner'> & {
    readonly creator?: Uint8Array
    readonly governance: SovereignGovernanceInput
  },
): IntentPlan {
  return newAgent(program, {
    ...params,
    owner: params.creator ?? params.agent,
    governance: { ...params.governance, sovereign: true },
  })
}

/**
 * Have an agent's treasury count `deposit` more of `asset`: paid in by `from` in the same entry, or, with `from` null, money that came to it before, such as
 * what somebody paid it for its work. Until it is counted the treasury spends none of it.
 */
export function fundAgent(it: Contract, asset: Uint8Array, from: Party | null, deposit: bigint): IntentPlan {
  return {
    asks: [{ ...it, input: AgentWish.encode({ kind: 'fund', amount: deposit }), from: [{ owner: it.at, resourceId: asset }] }],
    gives: from ? [{ from: { owner: from, resourceId: asset }, amount: deposit, to: it.at }] : [],
  }
}

/** Spend `asset` on a non-compute economic transfer authorized by the agent, preserving `minRunwayReserve`. */
export function agentSpend(it: Contract, asset: Uint8Array, by: Authority, to: Uint8Array, spend: bigint): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'spend', payee: to, amount: spend }),
      from: [{ owner: it.at, resourceId: asset }],
      pays: [{ of: asset, to: to }],
      ...speakingOf(by),
    }],
  }
}

/** Pay an allowlisted compute provider out of the dedicated compute lane (may draw into `minRunwayReserve`). */
export function refillCompute(it: Contract, asset: Uint8Array, by: Authority, provider: Uint8Array, spend: bigint): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'refillCompute', provider, amount: spend }),
      from: [{ owner: it.at, resourceId: asset }],
      pays: [{ of: asset, to: provider }],
      ...speakingOf(by),
    }],
  }
}

export interface SubtaskSpec {
  /** `AgentState.tasks` as it stands. */
  readonly number: bigint
  readonly worker: Uint8Array
  readonly verifier: Uint8Array
  readonly budget: bigint
  readonly deadlineMs: bigint
}

/** Post a proof-gated subtask, encumbering `budget` against economic drawdown and runway conservation. */
export function postSubtask(it: Contract, by: Authority, task: SubtaskSpec): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({
        kind: 'postSubtask',
        subtask: task.number,
        worker: task.worker,
        verifier: task.verifier,
        budget: task.budget,
        deadlineMs: task.deadlineMs,
      }),
      ...speakingOf(by),
    }],
  }
}

/** Sign a `chronolog-ledger/agent/subtask-verdict/v1` statement attesting that `subtask` produced `artifactHash`. */
export function signSubtaskVerdict(
  ledger: LedgerId,
  agentThing: Uint8Array,
  subtask: bigint,
  artifactHash: Uint8Array,
  verifier: Signer,
): SignedStatement {
  return signStatement(ledger, SUBTASK_VERDICT_TYPE, SubtaskVerdict, { agent: agentThing, subtask, artifactHash }, [verifier])
}

export interface SettleSubtaskAuth {
  /** Direct verifier authority (key or multi-sig account) signing the transaction. */
  readonly by?: Authority
  /** Signed `SubtaskVerdict` statement from the subtask's verifier. */
  readonly verdict?: SignedStatement
  /** Transaction submitter (e.g., the worker) when settling via `verdict` without `by`. */
  readonly submitter?: Uint8Array
}

/** Settle a subtask and release its encumbered bounty to `worker` on verifier signature or signed verdict statement. */
export function settleSubtask(
  it: Contract,
  asset: Uint8Array,
  task: { readonly number: bigint; readonly worker: Uint8Array; readonly artifactHash: Uint8Array },
  auth: SettleSubtaskAuth,
): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'settleSubtask', subtask: task.number, artifactHash: task.artifactHash }),
      from: [{ owner: it.at, resourceId: asset }],
      pays: [{ of: asset, to: task.worker }],
      ...speakingOf(auth.by),
    }],
    ...(auth.verdict ? { statements: [auth.verdict] } : {}),
    ...(auth.submitter ? { signers: [auth.submitter] } : {}),
  }
}

/** Reclaim an expired subtask's encumbrance at or after `deadlineMs`, authorized by `agent`, `owner` (if not sovereign), or `caretaker`. */
export function reclaimSubtask(it: Contract, by: Authority, number: bigint): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'reclaimSubtask', subtask: number }),
      ...speakingOf(by),
    }],
  }
}

/** Freeze or unfreeze agent spending. Unconditionally authorized by `owner` in owned mode (refused once sovereign). */
export function setAgentFrozen(it: Contract, by: Authority, frozen: boolean): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'setFrozen', frozen }),
      decides: true,
      ...speakingOf(by),
    }],
  }
}

/**
 * Anything about the agent another way from now on, by its `owner` and at once: limits, lists, roles, beneficiaries, its key. What was spent in this epoch still
 * counts, and what is promised for tasks stays so. Of a sovereign agent the same changes only by an amendment (`proposeAmendment`).
 */
export function amendAgent(it: Contract, by: Authority, change: AmendmentChangeInput): IntentPlan {
  return { asks: [{ ...it, input: AgentWish.encode({ kind: 'amend', change: toAmendmentChange(change) }), decides: true, ...speakingOf(by) }] }
}

/** Stops the agent and pays all that isn't promised for a task to `to`, whatever the reserve. Refused once graduated to sovereign mode. */
export function killAgent(it: Contract, asset: Uint8Array, by: Authority, to: Uint8Array): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'killSwitch', payee: to }),
      from: [{ owner: it.at, resourceId: asset }],
      pays: [{ of: asset, to: to }],
      decides: true,
      ...speakingOf(by),
    }],
  }
}

/** Irrevocably graduate an owned treasury into sovereign mode: disables owner kill-switch/freeze/direct-amend forever. Nothing its owner approved before binds it. */
export function graduateAgent(
  it: Contract,
  by: Authority,
  governance: SovereignGovernanceInput,
): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'graduate', governance: toGovernanceOpening({ ...governance, sovereign: true }) }),
      decides: true,
      ...speakingOf(by),
    }],
  }
}

/** Time-bounded guardian pause (`0 < durationMs <= maxPauseMs`). Auto-expires at `atMs + durationMs`; guardian cannot withdraw funds. */
export function guardianPause(it: Contract, by: Authority, durationMs: bigint): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'guardianPause', durationMs }),
      decides: true,
      ...speakingOf(by),
    }],
  }
}

/** End an active guardian pause early (authorized by `guardian`, or by `agent` + `reviewer` together). */
export function guardianUnpause(it: Contract, by: Authority): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'guardianUnpause' }),
      decides: true,
      ...speakingOf(by),
    }],
  }
}

/** Distribute `amount` of unencumbered, above-reserve surplus to appointed beneficiaries (`agent` authorized). */
export function distributeSurplus(
  it: Contract,
  asset: Uint8Array,
  by: Authority,
  amount: bigint,
  payees: readonly Uint8Array[],
): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'distributeSurplus', amount }),
      from: [{ owner: it.at, resourceId: asset }],
      pays: payees.map(to => ({ of: asset, to })),
      ...speakingOf(by),
    }],
  }
}

export interface OrderAuthorizationSpec {
  readonly orderRef: Uint8Array
  readonly payee: Uint8Array
  readonly maxAmount: bigint
  readonly compute: boolean
  readonly expiresAtMs: bigint
}

/** Record a payee-locked, idempotent order authorization on-ledger (`agent` authorized). */
export function authorizeOrder(it: Contract, by: Authority, order: OrderAuthorizationSpec): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'authorizeOrder', ...order }),
      ...speakingOf(by),
    }],
  }
}

/**
 * Execute a previously authorized order (permissionless; pays EXCLUSIVELY the locked `payee`, once per `orderRef`). An amount below its `maxAmount`
 * needs the agent or the payee as `submitter`, since the order is settled by it for good.
 */
export function executeOrder(
  it: Contract,
  asset: Uint8Array,
  order: { readonly orderRef: Uint8Array; readonly payee: Uint8Array; readonly amount: bigint; readonly submitter?: Uint8Array },
): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'executeOrder', orderRef: order.orderRef, amount: order.amount }),
      from: [{ owner: it.at, resourceId: asset }],
      pays: [{ of: asset, to: order.payee }],
    }],
    ...(order.submitter ? { signers: [order.submitter] } : {}),
  }
}

/** Sign an off-ledger `chronolog-ledger/agent/order-auth/v1` statement authorizing payment for `orderRef` exclusively to `payee`. */
export function signOrderAuthorization(
  ledger: LedgerId,
  agentThing: Uint8Array,
  order: OrderAuthorizationSpec,
  agentSigner: Signer,
): SignedStatement {
  return signStatement(ledger, ORDER_AUTH_TYPE, OrderAuthStatement, { agent: agentThing, ...order }, [agentSigner])
}

/**
 * Pay an order directly using a signed `OrderAuthStatement` (or `agent` signature); idempotent by `orderRef` across retries & key rotations.
 * An amount below `maxAmount` needs the agent or the payee beside the statement (`by` or `submitter`).
 */
export function payOrder(
  it: Contract,
  asset: Uint8Array,
  order: OrderAuthorizationSpec & { readonly amount: bigint },
  auth: { readonly by?: Authority; readonly authorization?: SignedStatement; readonly submitter?: Uint8Array },
): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'payOrder', ...order }),
      from: [{ owner: it.at, resourceId: asset }],
      pays: [{ of: asset, to: order.payee }],
      ...speakingOf(auth.by),
    }],
    ...(auth.authorization ? { statements: [auth.authorization] } : {}),
    ...(auth.submitter ? { signers: [auth.submitter] } : {}),
  }
}

export interface AmendmentChangeInput {
  readonly constitution?: AgentConstitution | null
  readonly computeProviders?: readonly Uint8Array[] | null
  readonly verifiers?: readonly Uint8Array[] | null
  readonly agent?: Uint8Array | null
  readonly guardian?: RoleChange
  readonly maxPauseMs?: bigint | null
  readonly reviewer?: RoleChange
  readonly amendmentDelayMs?: bigint | null
  readonly caretaker?: RoleChange
  readonly waker?: RoleChange
  readonly windDownTo?: RoleChange
  readonly questionHash?: Uint8Array | null
  /** All of them, in place of those there are. What somebody was paid still counts against their cap. */
  readonly beneficiaries?: readonly BeneficiaryInput[] | null
  readonly identityAnchor?: IdentityAnchor | null
}

const KEEP_ROLE: RoleChange = { kind: 'keep' }
export const setRole = (member: Uint8Array): RoleChange => ({ kind: 'set', member })
export const clearRole = (): RoleChange => ({ kind: 'clear' })
export const keepRole = (): RoleChange => KEEP_ROLE

function toAmendmentChange(c: AmendmentChangeInput): AmendmentChange {
  return {
    constitution: c.constitution ?? null,
    computeProviders: c.computeProviders ?? null,
    verifiers: c.verifiers ?? null,
    agent: c.agent ?? null,
    guardian: c.guardian ?? KEEP_ROLE,
    maxPauseMs: c.maxPauseMs ?? null,
    reviewer: c.reviewer ?? KEEP_ROLE,
    amendmentDelayMs: c.amendmentDelayMs ?? null,
    caretaker: c.caretaker ?? KEEP_ROLE,
    waker: c.waker ?? KEEP_ROLE,
    windDownTo: c.windDownTo ?? KEEP_ROLE,
    questionHash: c.questionHash ?? null,
    beneficiaries: c.beneficiaries?.map(toBeneficiary) ?? null,
    identityAnchor: c.identityAnchor ?? null,
  }
}

/**
 * Propose a constitutional amendment (never allowed by caretaker; silence during hibernation never counts as approval). While the agent has an owner,
 * the owner's approval is what it needs, and the agent's counts for nothing. What was approved counts no more once whoever approves is another: a sovereign
 * agent's key, or the reviewer.
 */
export function proposeAmendment(it: Contract, by: Authority, proposalId: bigint, change: AmendmentChangeInput): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'proposeAmendment', proposalId, change: toAmendmentChange(change) }),
      ...speakingOf(by),
    }],
  }
}

/** Record explicit approval by whoever the purse belongs to (a sovereign `agent`, which must be Active, or the `owner`) and/or `reviewer`. */
export function approveAmendment(it: Contract, by: Authority, proposalId: bigint): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'approveAmendment', proposalId }),
      ...speakingOf(by),
    }],
  }
}

/** Cancel a pending constitutional amendment before enactment (`guardian`, `reviewer`, and the `agent` if sovereign or else its `owner`). */
export function cancelAmendment(it: Contract, by: Authority, proposalId: bigint): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'cancelAmendment', proposalId }),
      ...speakingOf(by),
    }],
  }
}

/** Enact a fully approved constitutional amendment once its timelock delay has elapsed (permissionless). */
export function enactAmendment(it: Contract, proposalId: bigint, submitter?: Uint8Array): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'enactAmendment', proposalId }),
    }],
    ...(submitter ? { signers: [submitter] } : {}),
  }
}

/** Pre-approve (or clear) a successor key + optional code hash (`agent` authorized). */
export function setSuccessor(it: Contract, by: Authority, successor: SuccessorPolicy | null): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'setSuccessor', successor }),
      ...speakingOf(by),
    }],
  }
}

/** Activate a pre-approved successor once `readyAtMs` has elapsed (`successor.key` authorized). */
export function activateSuccessor(it: Contract, by: Authority, codeHash: Uint8Array | null = null): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'activateSuccessor', codeHash }),
      ...speakingOf(by),
    }],
  }
}

/** Sync `AgentState.agent` from a Chronolog-verified `ShownPart` row on the agent's own identity log. */
export function syncAgentIdentity(it: Contract, shown: readonly ShownPart[], submitter?: Uint8Array): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'syncIdentity' }),
    }],
    shown,
    ...(submitter ? { signers: [submitter] } : {}),
  }
}

/** Transition agent lifecycle (`active` / `asleep` / `hibernating` / `retired`). */
export function setAgentLifecycle(it: Contract, by: Authority, state: bigint): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'setLifecycle', state }),
      ...speakingOf(by),
    }],
  }
}

export const sleepAgent = (it: Contract, by: Authority): IntentPlan => setAgentLifecycle(it, by, AGENT_LIFECYCLE.asleep)
export const hibernateAgent = (it: Contract, by: Authority): IntentPlan => setAgentLifecycle(it, by, AGENT_LIFECYCLE.hibernating)
export const wakeAgent = (it: Contract, by: Authority): IntentPlan => setAgentLifecycle(it, by, AGENT_LIFECYCLE.active)
export const retireAgent = (it: Contract, by: Authority): IntentPlan => setAgentLifecycle(it, by, AGENT_LIFECYCLE.retired)

/**
 * Distribute all unencumbered remainder of a retired treasury strictly per its founding beneficiaries + `windDownTo` policy.
 * With no `windDownTo` the rest is the owner's. A sovereign agent always names one.
 */
export function windDownAgent(
  it: Contract,
  asset: Uint8Array,
  payees: readonly Uint8Array[],
  submitter?: Uint8Array,
): IntentPlan {
  return {
    asks: [{
      ...it,
      input: AgentWish.encode({ kind: 'windDown' }),
      from: [{ owner: it.at, resourceId: asset }],
      pays: payees.map(to => ({ of: asset, to })),
    }],
    ...(submitter ? { signers: [submitter] } : {}),
  }
}

export type AgentLifecycleName = 'active' | 'asleep' | 'hibernating' | 'retired'

export interface InspectedBeneficiary {
  readonly who: Uint8Array
  readonly shareBps: bigint
  readonly cap: bigint | null
  readonly paid: bigint
  readonly remainingCap: bigint | null
}

export interface InspectedAmendment {
  readonly proposalId: bigint
  readonly proposedAtMs: bigint
  readonly readyAtMs: bigint | null
  readonly agentApproved: boolean
  readonly reviewerApproved: boolean
  readonly readyToEnact: boolean
  readonly remainingDelayMs: bigint
  readonly change: AmendmentChange
}

export interface AgentGovernanceSnapshot {
  readonly mode: 'owned' | 'sovereign'
  readonly lifecycle: AgentLifecycleName
  readonly frozen: boolean
  readonly guardianPaused: boolean
  readonly pauseRemainingMs: bigint
  readonly canSpend: boolean
  readonly canEnactAmendments: boolean
  readonly held: bigint
  readonly encumbered: bigint
  readonly unencumbered: bigint
  readonly minRunwayReserve: bigint
  readonly distributableSurplus: bigint
  readonly guardian: Uint8Array | null
  readonly reviewer: Uint8Array | null
  readonly caretaker: Uint8Array | null
  readonly waker: Uint8Array | null
  readonly windDownTo: Uint8Array | null
  readonly amendmentDelayMs: bigint
  readonly maxPauseMs: bigint
  readonly beneficiaries: readonly InspectedBeneficiary[]
  readonly pendingAmendments: readonly InspectedAmendment[]
  readonly successor: SuccessorPolicy | null
  readonly identityAnchor: IdentityAnchor | null
}

function lifecycleName(code: bigint): AgentLifecycleName {
  if (code === AGENT_LIFECYCLE.asleep) return 'asleep'
  if (code === AGENT_LIFECYCLE.hibernating) return 'hibernating'
  if (code === AGENT_LIFECYCLE.retired) return 'retired'
  return 'active'
}

/**
 * Pure, deterministic inspection helper for dashboards, wallets, and agents reading an
 * `AgentState` + optional `GovernanceState` + open `AmendmentProposal`s at `nowMs`.
 * Mirrors the formally proved `runway` arithmetic (`is_paused`, `distributable_surplus`, `amendment_ready`).
 */
export function inspectAgentGovernance(input: {
  readonly state: AgentState
  readonly governance?: GovernanceState | null
  readonly proposals?: ReadonlyArray<{ readonly proposalId: bigint; readonly proposal: AmendmentProposal }>
  readonly nowMs: bigint
}): AgentGovernanceSnapshot {
  const { state, nowMs } = input
  const gov = input.governance ?? null
  const mode: 'owned' | 'sovereign' = gov?.sovereign ? 'sovereign' : 'owned'
  const lifecycle: AgentLifecycleName = gov ? lifecycleName(gov.lifecycle) : 'active'
  const pausedUntilMs = gov?.pausedUntilMs ?? 0n
  const guardianPaused = pausedUntilMs > nowMs
  const pauseRemainingMs = guardianPaused ? pausedUntilMs - nowMs : 0n
  const unencumbered = state.held > state.encumbered ? state.held - state.encumbered : 0n
  const reserve = state.constitution.minRunwayReserve
  const distributableSurplus = unencumbered > reserve ? unencumbered - reserve : 0n
  const canSpend = !state.frozen && !guardianPaused && lifecycle === 'active'
  const canEnactAmendments = lifecycle !== 'retired'

  const beneficiaries: InspectedBeneficiary[] = (gov?.beneficiaries ?? []).map(b => ({
    who: b.who,
    shareBps: b.shareBps,
    cap: b.cap,
    paid: b.paid,
    remainingCap: b.cap === null ? null : (b.cap > b.paid ? b.cap - b.paid : 0n),
  }))

  const pendingAmendments: InspectedAmendment[] = (input.proposals ?? []).filter(p => p.proposalId >= (gov?.firstProposal ?? 0n)).map(({ proposalId, proposal }) => {
    const readyAtMs = proposal.readyAtMs
    const reviewerSatisfied = gov?.reviewer === null || gov?.reviewer === undefined || proposal.reviewerApproved
    const readyToEnact = canEnactAmendments
      && proposal.agentApproved
      && reviewerSatisfied
      && readyAtMs !== null
      && nowMs >= readyAtMs
    const remainingDelayMs = readyAtMs !== null && readyAtMs > nowMs ? readyAtMs - nowMs : 0n
    return {
      proposalId,
      proposedAtMs: proposal.proposedAtMs,
      readyAtMs,
      agentApproved: proposal.agentApproved,
      reviewerApproved: proposal.reviewerApproved,
      readyToEnact,
      remainingDelayMs,
      change: proposal.change,
    }
  })

  return {
    mode,
    lifecycle,
    frozen: state.frozen,
    guardianPaused,
    pauseRemainingMs,
    canSpend,
    canEnactAmendments,
    held: state.held,
    encumbered: state.encumbered,
    unencumbered,
    minRunwayReserve: reserve,
    distributableSurplus,
    guardian: gov?.guardian ?? null,
    reviewer: gov?.reviewer ?? null,
    caretaker: gov?.caretaker ?? null,
    waker: gov?.waker ?? null,
    windDownTo: gov?.windDownTo ?? null,
    amendmentDelayMs: gov?.amendmentDelayMs ?? 0n,
    maxPauseMs: gov?.maxPauseMs ?? 0n,
    beneficiaries,
    pendingAmendments,
    successor: gov?.successor ?? null,
    identityAnchor: gov?.identityAnchor ?? null,
  }
}
