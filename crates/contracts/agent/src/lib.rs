//! An economically autonomous agent treasury (Spec 22).
//!
//! An owner (a bare key or a multi-sig `account.wasm`) capitalizes an agent treasury under a
//! constitutional policy enforced by `runway`:
//! 1. Runway reserve conservation: non-compute economic spends can never reduce unencumbered balance
//!    below `min_runway_reserve`.
//! 2. Bounded epoch drawdown: economic spends and subtask budgets are capped per transaction and per
//!    monotonically advancing epoch.
//! 3. Dedicated compute lane: only allowlisted `compute_providers` may draw against the compute budget
//!    and the runway reserve.
//! 4. Proof-gated subcontracting: the agent may encumber a bounty for a worker, released only on the
//!    authorized verifier's signature or signed `SubtaskVerdict` statement (or reclaimed after deadline).
//! 5. Unconditional owner kill-switch & freeze: the owner can freeze or drain all unencumbered funds
//!    at any time regardless of agent state.
use contract::account::says;
use contract::{choice, decode, record, statement_type, Amount, Goes, Id, Look, No, Question, Yes, MALFORMED};
use runway::{check_compute_spend, check_economic_spend, kill_switch_payout, Constitution, Usage};

const NOT_ALLOWED: No = No(3);
const FROZEN: No = No(4);
const OVER_LIMIT: No = No(5);
const UNKNOWN_PROVIDER: No = No(6);
const TASK_EXISTS: No = No(7);
const NO_TASK: No = No(8);
const NOT_EXPIRED: No = No(9);
const THERE_ALREADY: No = No(10);

pub const MAX_PROVIDERS: usize = 32;
const AGENT_KEY: &[u8] = b"agent";
const VERDICT_STATEMENT: &str = "chronolog-ledger/agent/subtask-verdict/v1";

fn task_key(id: &Id) -> Vec<u8> {
    [b"task/", &id[..]].concat()
}

record! {
    /// Constitutional limits stored inside the agent treasury state.
    AgentConstitution {
        epoch_ms: u64 = "epochMs",
        max_per_tx: Amount = "maxPerTx",
        max_epoch_drawdown: Amount = "maxEpochDrawdown",
        min_runway_reserve: Amount = "minRunwayReserve",
        max_compute_per_epoch: Amount = "maxComputePerEpoch",
    }
}

record! {
    /// Treasury state stored under key `b"agent"`.
    AgentState {
        agent: Id = "agent",
        asset: Id = "asset",
        epoch: u64 = "epoch",
        owner: Id = "owner",
        frozen: bool = "frozen",
        encumbered: Amount = "encumbered",
        compute_spent: Amount = "computeSpent",
        constitution: AgentConstitution = "constitution",
        economic_spent: Amount = "economicSpent",
        compute_providers: Vec<Id> = "computeProviders",
    }
}

record! {
    /// An active proof-gated subtask stored under key `b"task/" || subtask_id`.
    Subtask {
        budget: Amount = "budget",
        worker: Id = "worker",
        verifier: Id = "verifier",
        deadline_ms: u64 = "deadlineMs",
    }
}

record! {
    /// Payload of a `chronolog-ledger/agent/subtask-verdict/v1` statement signed by `verifier`.
    SubtaskVerdict {
        agent: Id = "agent",
        subtask: Id = "subtask",
        artifact_hash: Id = "artifactHash",
    }
}

choice! { Wish {
    /// Initialize the agent treasury. Signed or agreed by `owner`.
    Begin = "begin" {
        agent: Id = "agent",
        asset: Id = "asset",
        owner: Id = "owner",
        epoch_ms: u64 = "epochMs",
        max_per_tx: Amount = "maxPerTx",
        compute_providers: Vec<Id> = "computeProviders",
        max_epoch_drawdown: Amount = "maxEpochDrawdown",
        min_runway_reserve: Amount = "minRunwayReserve",
        max_compute_per_epoch: Amount = "maxComputePerEpoch"
    },
    /// Deposit `amount` of the treasury's asset from anyone.
    Fund = "fund" { amount: Amount = "amount" },
    /// Non-compute economic spend authorized by `agent`, subject to constitution and runway reserve.
    Spend = "spend" { to: Id = "payee", amount: Amount = "amount" },
    /// Dedicated compute-lane payment authorized by `agent` to an allowlisted provider.
    RefillCompute = "refillCompute" { amount: Amount = "amount", provider: Id = "provider" },
    /// Encumber `budget` for a proof-gated subtask, counted against economic drawdown and runway reserve.
    PostSubtask = "postSubtask" {
        budget: Amount = "budget",
        worker: Id = "worker",
        id: Id = "subtask",
        verifier: Id = "verifier",
        deadline_ms: u64 = "deadlineMs"
    },
    /// Release a subtask's encumbered bounty to `worker` on `verifier`'s signature or signed verdict statement.
    SettleSubtask = "settleSubtask" { id: Id = "subtask", artifact_hash: Id = "artifactHash" },
    /// Reclaim an expired subtask's encumbrance at or after `deadline_ms` by `agent` or `owner`.
    ReclaimSubtask = "reclaimSubtask" { id: Id = "subtask" },
    /// Freeze or unfreeze agent spending. Authorized unconditionally by `owner`.
    SetFrozen = "setFrozen" { frozen: bool = "frozen" },
    /// Unconditional owner kill-switch: freezes the agent and drains all unencumbered funds to `to`.
    KillSwitch = "killSwitch" { to: Id = "payee" },
} }

impl AgentState {
    fn constitution_values(&self) -> Constitution {
        Constitution {
            min_runway_reserve: self.constitution.min_runway_reserve.low(),
            max_per_tx: self.constitution.max_per_tx.low(),
            max_epoch_drawdown: self.constitution.max_epoch_drawdown.low(),
            max_compute_per_epoch: self.constitution.max_compute_per_epoch.low(),
            epoch_ms: self.constitution.epoch_ms,
        }
    }

    fn usage(&self) -> Usage {
        Usage {
            epoch: self.epoch,
            economic_spent: self.economic_spent.low(),
            compute_spent: self.compute_spent.low(),
        }
    }

    fn apply_usage(&mut self, next: Usage) {
        self.epoch = next.epoch;
        self.economic_spent = Amount::from_u128(next.economic_spent);
        self.compute_spent = Amount::from_u128(next.compute_spent);
    }
}

fn verdict_given(q: &Question, verifier: &Id, subtask: &Id, artifact_hash: &Id) -> bool {
    if says(q, verifier) {
        return true;
    }
    let kind = statement_type(VERDICT_STATEMENT);
    q.statements.iter().any(|st| {
        st.core.type_id == kind
            && st.core.signers.contains(verifier)
            && decode::<SubtaskVerdict>(&st.core.payload)
                .is_ok_and(|v| v.agent == q.me && v.subtask == *subtask && v.artifact_hash == *artifact_hash)
    })
}

contract::program!(answer);
fn answer(q: &Question) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let (at, existing) = q.own::<AgentState>(AGENT_KEY)?;
    let mut yes = Yes::default();

    let (wish, mut s) = match (wish, existing) {
        (
            Wish::Begin {
                agent,
                asset,
                owner,
                epoch_ms,
                max_per_tx,
                compute_providers,
                max_epoch_drawdown,
                min_runway_reserve,
                max_compute_per_epoch,
            },
            None,
        ) => {
            if !says(q, &owner) {
                return Err(NOT_ALLOWED);
            }
            if !min_runway_reserve.is_u128()
                || !max_per_tx.is_u128()
                || !max_epoch_drawdown.is_u128()
                || !max_compute_per_epoch.is_u128()
                || compute_providers.len() > MAX_PROVIDERS
                || compute_providers.iter().enumerate().any(|(i, p)| compute_providers[..i].contains(p))
            {
                return Err(MALFORMED);
            }
            let epoch = if epoch_ms == 0 { 0 } else { q.at_ms / epoch_ms };
            let state = AgentState {
                agent,
                asset,
                epoch,
                owner,
                frozen: false,
                encumbered: Amount::ZERO,
                compute_spent: Amount::ZERO,
                constitution: AgentConstitution {
                    epoch_ms,
                    max_per_tx,
                    max_epoch_drawdown,
                    min_runway_reserve,
                    max_compute_per_epoch,
                },
                economic_spent: Amount::ZERO,
                compute_providers,
            };
            yes.once = true;
            yes.put(at, &state);
            return Ok(yes);
        }
        (Wish::Begin { .. }, Some(_)) => return Err(THERE_ALREADY),
        (_, None) => return Err(MALFORMED),
        (wish, Some(s)) => (wish, s),
    };

    match wish {
        Wish::Begin { .. } => return Err(THERE_ALREADY),
        Wish::Fund { amount } => {
            if amount == Amount::ZERO || !amount.is_u128() {
                return Err(MALFORMED);
            }
            yes.want(s.asset, amount.low());
            return Ok(yes);
        }
        Wish::Spend { to, amount } => {
            if !says(q, &s.agent) {
                return Err(NOT_ALLOWED);
            }
            if s.frozen {
                return Err(FROZEN);
            }
            if amount == Amount::ZERO || !amount.is_u128() {
                return Err(MALFORMED);
            }
            let row = q.mine(&s.asset)?;
            let balance = q.rows[row as usize].amount.low();
            let next = check_economic_spend(
                &s.constitution_values(),
                &s.usage(),
                balance,
                s.encumbered.low(),
                q.at_ms,
                amount.low(),
            )
            .ok_or(OVER_LIMIT)?;
            s.apply_usage(next);
            yes.give(row, amount.low(), Goes::One { id: to });
            yes.put(at, &s);
        }
        Wish::RefillCompute { amount, provider } => {
            if !says(q, &s.agent) {
                return Err(NOT_ALLOWED);
            }
            if s.frozen {
                return Err(FROZEN);
            }
            if !s.compute_providers.contains(&provider) {
                return Err(UNKNOWN_PROVIDER);
            }
            if amount == Amount::ZERO || !amount.is_u128() {
                return Err(MALFORMED);
            }
            let row = q.mine(&s.asset)?;
            let balance = q.rows[row as usize].amount.low();
            let next = check_compute_spend(
                &s.constitution_values(),
                &s.usage(),
                balance,
                s.encumbered.low(),
                q.at_ms,
                amount.low(),
            )
            .ok_or(OVER_LIMIT)?;
            s.apply_usage(next);
            yes.give(row, amount.low(), Goes::One { id: provider });
            yes.put(at, &s);
        }
        Wish::PostSubtask { budget, worker, id, verifier, deadline_ms } => {
            if !says(q, &s.agent) {
                return Err(NOT_ALLOWED);
            }
            if s.frozen {
                return Err(FROZEN);
            }
            if budget == Amount::ZERO || !budget.is_u128() || deadline_ms <= q.at_ms {
                return Err(MALFORMED);
            }
            let (task_at, existing_task) = q.own::<Subtask>(&task_key(&id))?;
            if existing_task.is_some() {
                return Err(TASK_EXISTS);
            }
            let row = q.mine(&s.asset)?;
            let balance = q.rows[row as usize].amount.low();
            let next = check_economic_spend(
                &s.constitution_values(),
                &s.usage(),
                balance,
                s.encumbered.low(),
                q.at_ms,
                budget.low(),
            )
            .ok_or(OVER_LIMIT)?;
            let next_encumbered = s.encumbered.low().checked_add(budget.low()).ok_or(OVER_LIMIT)?;
            s.apply_usage(next);
            s.encumbered = Amount::from_u128(next_encumbered);
            yes.put(task_at, &Subtask { budget, worker, verifier, deadline_ms });
            yes.put(at, &s);
        }
        Wish::SettleSubtask { id, artifact_hash } => {
            let (task_at, existing_task) = q.own::<Subtask>(&task_key(&id))?;
            let task = existing_task.ok_or(NO_TASK)?;
            if !verdict_given(q, &task.verifier, &id, &artifact_hash) {
                return Err(NOT_ALLOWED);
            }
            let row = q.mine(&s.asset)?;
            let next_encumbered = s.encumbered.low().checked_sub(task.budget.low()).ok_or(MALFORMED)?;
            s.encumbered = Amount::from_u128(next_encumbered);
            yes.give(row, task.budget.low(), Goes::One { id: task.worker });
            yes.drop(task_at);
            yes.put(at, &s);
        }
        Wish::ReclaimSubtask { id } => {
            let (task_at, existing_task) = q.own::<Subtask>(&task_key(&id))?;
            let task = existing_task.ok_or(NO_TASK)?;
            if !says(q, &s.agent) && !says(q, &s.owner) {
                return Err(NOT_ALLOWED);
            }
            if q.at_ms < task.deadline_ms {
                return Err(NOT_EXPIRED);
            }
            let next_encumbered = s.encumbered.low().checked_sub(task.budget.low()).ok_or(MALFORMED)?;
            s.encumbered = Amount::from_u128(next_encumbered);
            yes.drop(task_at);
            yes.put(at, &s);
        }
        Wish::SetFrozen { frozen } => {
            if !says(q, &s.owner) {
                return Err(NOT_ALLOWED);
            }
            s.frozen = frozen;
            yes.once = true;
            yes.put(at, &s);
        }
        Wish::KillSwitch { to } => {
            if !says(q, &s.owner) {
                return Err(NOT_ALLOWED);
            }
            let row = q.mine(&s.asset)?;
            let balance = q.rows[row as usize].amount.low();
            let payout = kill_switch_payout(balance, s.encumbered.low());
            s.frozen = true;
            yes.once = true;
            yes.give(row, payout, Goes::One { id: to });
            yes.put(at, &s);
        }
    }

    Ok(yes)
}
