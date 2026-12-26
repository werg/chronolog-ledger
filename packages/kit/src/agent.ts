import { codec, concatBytes, equalBytes, statementType, utf8, type Of, type SignedStatement } from '@chronolog-ledger/core'
import type { Speaking } from './account.js'
import { accountOf } from './accounts.js'
import { signStatement, type Asking, type IntentPlan, type LedgerId, type Party, type Signer, type Thing } from './intent.js'

/**
 * Economically autonomous agent treasury (`crates/contracts/agent`, Spec 22).
 *
 * Enforces five constitutional laws backed by the pure-Rust `#![no_std]` `runway` base:
 * 1. Runway reserve conservation (non-compute spends never breach `minRunwayReserve`).
 * 2. Bounded epoch drawdown (`maxPerTx` and `maxEpochDrawdown` over monotonic epochs).
 * 3. Dedicated compute lane (only allowlisted `computeProviders` may draw from compute budget / runway).
 * 4. Proof-gated subcontracting (encumbered bounty released only on verifier signature or signed `SubtaskVerdict`).
 * 5. Unconditional owner freeze & kill-switch (freezes immediately and drains all unencumbered balance).
 */
const { amount, choice, flag, id, list, record, u64 } = codec

export const AgentConstitution = record({
  epochMs: u64,
  maxPerTx: amount,
  maxEpochDrawdown: amount,
  minRunwayReserve: amount,
  maxComputePerEpoch: amount,
})
export type AgentConstitution = Of<typeof AgentConstitution>

export const AgentState = record({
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
})
export type AgentState = Of<typeof AgentState>

export const AgentSubtask = record({
  budget: amount,
  worker: id,
  verifier: id,
  deadlineMs: u64,
})
export type AgentSubtask = Of<typeof AgentSubtask>

export const SubtaskVerdict = record({
  agent: id,
  subtask: id,
  artifactHash: id,
})
export type SubtaskVerdict = Of<typeof SubtaskVerdict>

export const AgentWish = choice({
  begin: {
    agent: id,
    asset: id,
    owner: id,
    epochMs: u64,
    maxPerTx: amount,
    computeProviders: list(id),
    maxEpochDrawdown: amount,
    minRunwayReserve: amount,
    maxComputePerEpoch: amount,
  },
  fund: { amount },
  spend: { payee: id, amount },
  refillCompute: { amount, provider: id },
  postSubtask: { budget: amount, worker: id, subtask: id, verifier: id, deadlineMs: u64 },
  settleSubtask: { subtask: id, artifactHash: id },
  reclaimSubtask: { subtask: id },
  setFrozen: { frozen: flag },
  killSwitch: { payee: id },
})
export type AgentWish = Of<typeof AgentWish>

export const AGENT_KEY = utf8('agent')
export const taskKey = (subtaskId: Uint8Array): Uint8Array => concatBytes(utf8('task/'), subtaskId)
export const SUBTASK_VERDICT_TYPE = statementType('chronolog-ledger/agent/subtask-verdict/v1')

/** Refusal codes returned by `agent.wasm`. */
export const AGENT_REFUSAL = {
  notNamed: 'ask:no(1)',
  malformed: 'ask:no(2)',
  notAllowed: 'ask:no(3)',
  frozen: 'ask:no(4)',
  overLimit: 'ask:no(5)',
  unknownProvider: 'ask:no(6)',
  taskExists: 'ask:no(7)',
  noTask: 'ask:no(8)',
  notExpired: 'ask:no(9)',
  thereAlready: 'ask:no(10)',
} as const

type Authority = Uint8Array | Speaking
const speakingOf = (by: Authority | undefined): { readonly signers?: readonly Uint8Array[]; readonly after?: readonly Asking[] } => {
  if (!by) return {}
  if (by instanceof Uint8Array) return { signers: [by] }
  return { ...(by.signers ? { signers: by.signers } : {}), ...(by.accounts ? { after: by.accounts } : {}) }
}
const payTo = (at: Thing, asset: Uint8Array, to: Uint8Array) => ({ of: asset, to: equalBytes(to, at.thing) ? null : to })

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
  /** Authority speaking for `owner` (defaults to signing directly as `owner`). */
  readonly by?: Authority
  /** Optional initial deposit into the newly created treasury in the same transaction. */
  readonly initialFunding?: { readonly from: Party; readonly amount: bigint }
}

/** Create a new autonomous agent treasury under `owner`'s constitution, optionally capitalized atomically. */
export function newAgent(program: Uint8Array, params: NewAgentParams): IntentPlan {
  const input = AgentWish.encode({
    kind: 'begin',
    owner: params.owner,
    agent: params.agent,
    asset: params.asset,
    computeProviders: params.computeProviders,
    minRunwayReserve: params.minRunwayReserve,
    maxPerTx: params.maxPerTx,
    maxEpochDrawdown: params.maxEpochDrawdown,
    maxComputePerEpoch: params.maxComputePerEpoch,
    epochMs: params.epochMs,
  })
  const at: Asking = { thing: null, program, input, reads: [AGENT_KEY], ...speakingOf(params.by ?? params.owner) }
  if (!params.initialFunding) return { asks: [at] }
  const { from, amount: initialAmount } = params.initialFunding
  return {
    asks: [at],
    takes: [{ from: { owner: accountOf(from), resourceId: params.asset }, amount: initialAmount, to: at, by: from }],
  }
}

/** Deposit `asset` into an existing agent treasury from any party. */
export function fundAgent(at: Thing, asset: Uint8Array, from: Party, deposit: bigint): IntentPlan {
  return {
    asks: [{ ...at, input: AgentWish.encode({ kind: 'fund', amount: deposit }), reads: [AGENT_KEY] }],
    takes: [{ from: { owner: accountOf(from), resourceId: asset }, amount: deposit, to: at.thing, by: from }],
  }
}

/** Spend `asset` on a non-compute economic transfer authorized by the agent, preserving `minRunwayReserve`. */
export function agentSpend(at: Thing, asset: Uint8Array, by: Authority, to: Uint8Array, spend: bigint): IntentPlan {
  return {
    asks: [{
      ...at,
      input: AgentWish.encode({ kind: 'spend', payee: to, amount: spend }),
      reads: [AGENT_KEY],
      rows: [{ owner: at.thing, resourceId: asset }],
      pays: [payTo(at, asset, to)],
      ...speakingOf(by),
    }],
  }
}

/** Pay an allowlisted compute provider out of the dedicated compute lane (may draw into `minRunwayReserve`). */
export function refillCompute(at: Thing, asset: Uint8Array, by: Authority, provider: Uint8Array, spend: bigint): IntentPlan {
  return {
    asks: [{
      ...at,
      input: AgentWish.encode({ kind: 'refillCompute', provider, amount: spend }),
      reads: [AGENT_KEY],
      rows: [{ owner: at.thing, resourceId: asset }],
      pays: [payTo(at, asset, provider)],
      ...speakingOf(by),
    }],
  }
}

export interface SubtaskSpec {
  readonly id: Uint8Array
  readonly worker: Uint8Array
  readonly verifier: Uint8Array
  readonly budget: bigint
  readonly deadlineMs: bigint
}

/** Post a proof-gated subtask, encumbering `budget` against economic drawdown and runway conservation. */
export function postSubtask(at: Thing, asset: Uint8Array, by: Authority, task: SubtaskSpec): IntentPlan {
  return {
    asks: [{
      ...at,
      input: AgentWish.encode({
        kind: 'postSubtask',
        subtask: task.id,
        worker: task.worker,
        verifier: task.verifier,
        budget: task.budget,
        deadlineMs: task.deadlineMs,
      }),
      reads: [AGENT_KEY, taskKey(task.id)],
      rows: [{ owner: at.thing, resourceId: asset }],
      ...speakingOf(by),
    }],
  }
}

/** Sign a `chronolog-ledger/agent/subtask-verdict/v1` statement attesting that `subtask` produced `artifactHash`. */
export function signSubtaskVerdict(
  ledger: LedgerId,
  agentThing: Uint8Array,
  subtask: Uint8Array,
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
  at: Thing,
  asset: Uint8Array,
  task: { readonly id: Uint8Array; readonly worker: Uint8Array; readonly artifactHash: Uint8Array },
  auth: SettleSubtaskAuth,
): IntentPlan {
  return {
    asks: [{
      ...at,
      input: AgentWish.encode({ kind: 'settleSubtask', subtask: task.id, artifactHash: task.artifactHash }),
      reads: [AGENT_KEY, taskKey(task.id)],
      rows: [{ owner: at.thing, resourceId: asset }],
      pays: [payTo(at, asset, task.worker)],
      ...speakingOf(auth.by),
    }],
    ...(auth.verdict ? { statements: [auth.verdict] } : {}),
    ...(auth.submitter ? { signers: [auth.submitter] } : {}),
  }
}

/** Reclaim an expired subtask's encumbrance at or after `deadlineMs`, authorized by `agent` or `owner`. */
export function reclaimSubtask(at: Thing, by: Authority, subtaskId: Uint8Array): IntentPlan {
  return {
    asks: [{
      ...at,
      input: AgentWish.encode({ kind: 'reclaimSubtask', subtask: subtaskId }),
      reads: [AGENT_KEY, taskKey(subtaskId)],
      ...speakingOf(by),
    }],
  }
}

/** Freeze or unfreeze agent spending. Unconditionally authorized by `owner`. */
export function setAgentFrozen(at: Thing, by: Authority, frozen: boolean): IntentPlan {
  return {
    asks: [{
      ...at,
      input: AgentWish.encode({ kind: 'setFrozen', frozen }),
      reads: [AGENT_KEY],
      decides: true,
      ...speakingOf(by),
    }],
  }
}

/** Unconditional owner kill-switch: freezes the agent and drains all unencumbered balance to `to`. */
export function killAgent(at: Thing, asset: Uint8Array, by: Authority, to: Uint8Array): IntentPlan {
  return {
    asks: [{
      ...at,
      input: AgentWish.encode({ kind: 'killSwitch', payee: to }),
      reads: [AGENT_KEY],
      rows: [{ owner: at.thing, resourceId: asset }],
      pays: [payTo(at, asset, to)],
      decides: true,
      ...speakingOf(by),
    }],
  }
}
