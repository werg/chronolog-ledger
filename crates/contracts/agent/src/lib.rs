//! A purse that somebody else spends from, within limits that its owner set (Spec 22). `runway` has the proved arithmetic.
use contract::{choice, decode, record, statement_type, yes, Agrees, Amount, Goes, Id, Look, Mine, Needs, No, Question, State, Word, WordExt, MALFORMED};
use runway::{amended, check_compute_spend, check_economic_spend, epoch_of, kill_switch_payout, Constitution, Usage};

const NOT_ALLOWED: No = No(3);
const FROZEN: No = No(4);
const OVER_LIMIT: No = No(5);
const UNKNOWN_PROVIDER: No = No(6);
const TASK_EXISTS: No = No(7);
const NO_TASK: No = No(8);
const NOT_EXPIRED: No = No(9);
const THERE_ALREADY: No = No(10);
const UNKNOWN_VERIFIER: No = No(11);
const OUT_OF_TURN: No = No(12);

pub const MAX_NAMED: usize = 32;
const AGENT_KEY: &[u8] = b"agent";
const VERDICT_STATEMENT: &str = "chronolog-ledger/agent/subtask-verdict/v1";

fn task_key(number: u64) -> Vec<u8> {
    [&b"task/"[..], &number.to_be_bytes()].concat()
}
fn named_twice(of: &[Id]) -> bool {
    of.len() > MAX_NAMED || of.iter().enumerate().any(|(i, p)| of[..i].contains(p))
}

record! {
    AgentConstitution {
        epoch_ms: u64 = "epochMs",
        max_per_tx: Amount = "maxPerTx",
        longest_task_ms: u64 = "longestTaskMs",
        max_epoch_drawdown: Amount = "maxEpochDrawdown",
        min_runway_reserve: Amount = "minRunwayReserve",
        max_compute_per_epoch: Amount = "maxComputePerEpoch",
    }
}
record! {
    AgentState {
        /// What was counted with `begin` and `fund` and hasn't left. What somebody else sends it lies there until `fund` counts it.
        held: Amount = "held",
        agent: Id = "agent",
        asset: Id = "asset",
        epoch: u64 = "epoch",
        owner: Id = "owner",
        tasks: u64 = "tasks",
        frozen: bool = "frozen",
        verifiers: Vec<Id> = "verifiers",
        encumbered: Amount = "encumbered",
        compute_spent: Amount = "computeSpent",
        constitution: AgentConstitution = "constitution",
        economic_spent: Amount = "economicSpent",
        compute_providers: Vec<Id> = "computeProviders",
    }
}
record! {
    Subtask {
        budget: Amount = "budget",
        worker: Id = "worker",
        verifier: Id = "verifier",
        deadline_ms: u64 = "deadlineMs",
    }
}
record! {
    SubtaskVerdict {
        agent: Id = "agent",
        subtask: u64 = "subtask",
        artifact_hash: Id = "artifactHash",
    }
}

choice! { Wish {
    Begin = "begin" {
        agent: Id = "agent",
        asset: Id = "asset",
        owner: Id = "owner",
        amount: Amount = "amount",
        epoch_ms: u64 = "epochMs",
        max_per_tx: Amount = "maxPerTx",
        verifiers: Vec<Id> = "verifiers",
        longest_task_ms: u64 = "longestTaskMs",
        compute_providers: Vec<Id> = "computeProviders",
        max_epoch_drawdown: Amount = "maxEpochDrawdown",
        min_runway_reserve: Amount = "minRunwayReserve",
        max_compute_per_epoch: Amount = "maxComputePerEpoch"
    },
    Fund = "fund" { amount: Amount = "amount" },
    Spend = "spend" { to: Id = "payee", amount: Amount = "amount" },
    RefillCompute = "refillCompute" { amount: Amount = "amount", provider: Id = "provider" },
    PostSubtask = "postSubtask" {
        budget: Amount = "budget",
        worker: Id = "worker",
        number: u64 = "subtask",
        verifier: Id = "verifier",
        deadline_ms: u64 = "deadlineMs"
    },
    SettleSubtask = "settleSubtask" { number: u64 = "subtask", artifact_hash: Id = "artifactHash" },
    ReclaimSubtask = "reclaimSubtask" { number: u64 = "subtask" },
    SetFrozen = "setFrozen" { frozen: bool = "frozen" },
    Amend = "amend" { constitution: AgentConstitution = "constitution" },
    KillSwitch = "killSwitch" { to: Id = "payee" },
} }

impl AgentConstitution {
    fn fits(&self) -> bool {
        [self.min_runway_reserve, self.max_per_tx, self.max_epoch_drawdown, self.max_compute_per_epoch].iter().all(|a| a.is_u128())
    }
}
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
    fn leaves(&mut self, n: u128) -> Result<(), No> {
        self.held = self.held.low().checked_sub(n).map(Amount::from_u128).ok_or(OVER_LIMIT)?;
        Ok(())
    }
    fn usage(&self) -> Usage {
        Usage { epoch: self.epoch, economic_spent: self.economic_spent.low(), compute_spent: self.compute_spent.low() }
    }
    fn apply_usage(&mut self, next: Usage) {
        self.epoch = next.epoch;
        self.economic_spent = Amount::from_u128(next.economic_spent);
        self.compute_spent = Amount::from_u128(next.compute_spent);
    }
}

fn verdict_given(q: &Question, mine: &Mine, said: &mut Word, verifier: &Id, subtask: u64, artifact_hash: &Id) -> bool {
    if q.speaks(verifier, mine, said) {
        return true;
    }
    let kind = statement_type(VERDICT_STATEMENT);
    q.statements.iter().any(|st| {
        st.core.type_id == kind
            && st.core.signers.contains(verifier)
            && decode::<SubtaskVerdict>(&st.core.payload)
                .is_ok_and(|v| v.agent == mine.me && v.subtask == subtask && v.artifact_hash == *artifact_hash)
    })
}

contract::program!(needs, run);
fn needs(input: &[u8]) -> Needs {
    Needs::of(600, input)
}
fn run(q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let wish: Wish = decode(q.input(&mine.me)).map_err(|_| MALFORMED)?;
    let existing = state.get::<AgentState>(AGENT_KEY)?;
    let mut said = yes();

    let (wish, mut s) = match (wish, existing) {
        (
            Wish::Begin {
                agent, asset, owner, amount, epoch_ms, max_per_tx, verifiers, longest_task_ms, compute_providers,
                max_epoch_drawdown, min_runway_reserve, max_compute_per_epoch,
            },
            None,
        ) => {
            if !q.speaks(&owner, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            let constitution = AgentConstitution { epoch_ms, max_per_tx, longest_task_ms, max_epoch_drawdown, min_runway_reserve, max_compute_per_epoch };
            if !amount.is_u128() || !constitution.fits() || named_twice(&compute_providers) || named_twice(&verifiers) {
                return Err(MALFORMED);
            }
            let st = AgentState {
                held: amount, agent, asset, epoch: epoch_of(epoch_ms, q.at_ms), owner, tasks: 0, frozen: false, verifiers,
                encumbered: Amount::ZERO, compute_spent: Amount::ZERO, constitution, economic_spent: Amount::ZERO, compute_providers,
            };
            said.want(mine.me, asset, amount.low());
            said.agrees = Agrees::Deal {};
            state.set(AGENT_KEY, &st)?;
            return Ok(said);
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
            s.held = s.held.plus(amount).filter(Amount::is_u128).ok_or(OVER_LIMIT)?;
            // It may come with this entry, or have come before: either way it has to be there
            said.keep(s.asset, s.held.low());
            state.set(AGENT_KEY, &s)?;
        }
        Wish::Spend { to, amount } => {
            if !q.speaks(&s.agent, mine, &mut said) { return Err(NOT_ALLOWED); }
            if s.frozen { return Err(FROZEN); }
            if amount == Amount::ZERO || !amount.is_u128() { return Err(MALFORMED); }
            let row = q.mine(&mine.me, &s.asset)?;
            let next = check_economic_spend(&s.constitution_values(), &s.usage(), s.held.low(), s.encumbered.low(), q.at_ms, amount.low()).ok_or(OVER_LIMIT)?;
            s.apply_usage(next);
            s.leaves(amount.low())?;
            said.spends(row, amount.low(), Goes::One { id: to });
            state.set(AGENT_KEY, &s)?;
        }
        Wish::RefillCompute { amount, provider } => {
            if !q.speaks(&s.agent, mine, &mut said) { return Err(NOT_ALLOWED); }
            if s.frozen { return Err(FROZEN); }
            if !s.compute_providers.contains(&provider) { return Err(UNKNOWN_PROVIDER); }
            if amount == Amount::ZERO || !amount.is_u128() { return Err(MALFORMED); }
            let row = q.mine(&mine.me, &s.asset)?;
            let next = check_compute_spend(&s.constitution_values(), &s.usage(), s.held.low(), s.encumbered.low(), q.at_ms, amount.low()).ok_or(OVER_LIMIT)?;
            s.apply_usage(next);
            s.leaves(amount.low())?;
            said.spends(row, amount.low(), Goes::One { id: provider });
            state.set(AGENT_KEY, &s)?;
        }
        Wish::PostSubtask { budget, worker, number, verifier, deadline_ms } => {
            if !q.speaks(&s.agent, mine, &mut said) { return Err(NOT_ALLOWED); }
            if s.frozen { return Err(FROZEN); }
            if budget == Amount::ZERO || !budget.is_u128() || deadline_ms <= q.at_ms { return Err(MALFORMED); }
            if !s.verifiers.contains(&verifier) { return Err(UNKNOWN_VERIFIER); }
            if deadline_ms - q.at_ms > s.constitution.longest_task_ms { return Err(OVER_LIMIT); }
            if number != s.tasks { return Err(OUT_OF_TURN); }
            s.tasks = number.checked_add(1).ok_or(MALFORMED)?;
            let key = task_key(number);
            if state.has(&key) { return Err(TASK_EXISTS); }
            let next = check_economic_spend(&s.constitution_values(), &s.usage(), s.held.low(), s.encumbered.low(), q.at_ms, budget.low()).ok_or(OVER_LIMIT)?;
            let next_encumbered = s.encumbered.low().checked_add(budget.low()).ok_or(OVER_LIMIT)?;
            s.apply_usage(next);
            s.encumbered = Amount::from_u128(next_encumbered);
            state.set(&key, &Subtask { budget, worker, verifier, deadline_ms })?;
            state.set(AGENT_KEY, &s)?;
        }
        Wish::SettleSubtask { number, artifact_hash } => {
            let key = task_key(number);
            let task = state.get::<Subtask>(&key)?.ok_or(NO_TASK)?;
            if !verdict_given(q, mine, &mut said, &task.verifier, number, &artifact_hash) { return Err(NOT_ALLOWED); }
            let row = q.mine(&mine.me, &s.asset)?;
            let next_encumbered = s.encumbered.low().checked_sub(task.budget.low()).ok_or(MALFORMED)?;
            s.encumbered = Amount::from_u128(next_encumbered);
            s.leaves(task.budget.low())?;
            // The worker's pay: anybody who has the verdict can carry it there
            said.pays_out(row, task.budget.low(), Goes::One { id: task.worker });
            state.drop(&key);
            state.set(AGENT_KEY, &s)?;
        }
        Wish::ReclaimSubtask { number } => {
            let key = task_key(number);
            let task = state.get::<Subtask>(&key)?.ok_or(NO_TASK)?;
            if !q.speaks(&s.agent, mine, &mut said) && !q.speaks(&s.owner, mine, &mut said) { return Err(NOT_ALLOWED); }
            if q.at_ms < task.deadline_ms { return Err(NOT_EXPIRED); }
            let next_encumbered = s.encumbered.low().checked_sub(task.budget.low()).ok_or(MALFORMED)?;
            s.encumbered = Amount::from_u128(next_encumbered);
            state.drop(&key);
            state.set(AGENT_KEY, &s)?;
        }
        Wish::SetFrozen { frozen } => {
            if !q.speaks(&s.owner, mine, &mut said) { return Err(NOT_ALLOWED); }
            s.frozen = frozen;
            said.agrees = Agrees::Deal {};
            state.set(AGENT_KEY, &s)?;
        }
        Wish::Amend { constitution } => {
            if !q.speaks(&s.owner, mine, &mut said) { return Err(NOT_ALLOWED); }
            if !constitution.fits() { return Err(MALFORMED); }
            let spent = amended(s.constitution.epoch_ms, constitution.epoch_ms, &s.usage(), q.at_ms);
            s.apply_usage(spent);
            s.constitution = constitution;
            said.agrees = Agrees::Deal {};
            state.set(AGENT_KEY, &s)?;
        }
        Wish::KillSwitch { to } => {
            if !q.speaks(&s.owner, mine, &mut said) { return Err(NOT_ALLOWED); }
            let payout = kill_switch_payout(s.held.low(), s.encumbered.low());
            s.leaves(payout)?;
            s.frozen = true;
            said.agrees = Agrees::Deal {};
            if payout > 0 {
                said.spends(q.mine(&mine.me, &s.asset)?, payout, Goes::One { id: to });
            }
            state.set(AGENT_KEY, &s)?;
        }
    }

    Ok(said)
}
