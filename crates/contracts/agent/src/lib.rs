//! A purse for an economically autonomous agent, from owner-controlled allowances to sovereign self-governance (Specs 22 & 29).
//! `runway` holds the formally proved arithmetic (`crates/contracts/runway/proof/RunwayProof.lean`).
use contract::{
    choice, decode, is_state_row, record, statement_type, yes, Agrees, Amount, DomainId, Id, Look, Mine, Needs, No,
    Question, ShownFrom, State, To, Word, WordExt, MALFORMED,
};
use runway::{
    amended, amendment_ready, amendment_ready_at, check_compute_spend, check_economic_spend, distributable_surplus,
    epoch_of, is_paused, kill_switch_payout, pause_until, share_of, Constitution, Usage,
};
use std::rc::Rc;

const NOT_ALLOWED: No = No(3);
const FROZEN: No = No(4);
const OVER_LIMIT: No = No(5);
const UNKNOWN_PROVIDER: No = No(6);
const TASK_EXISTS: No = No(7);
const NO_TASK: No = No(8);
const NOT_EXPIRED: No = No(9);
const UNKNOWN_VERIFIER: No = No(11);
const OUT_OF_TURN: No = No(12);
const SOVEREIGN_LOCKED: No = No(13);
const RETIRED: No = No(14);
const INACTIVE: No = No(15);
const ORDER_EXISTS: No = No(16);
const NO_ORDER: No = No(17);
const ORDER_EXPIRED: No = No(18);
const NO_PROPOSAL: No = No(19);
const NOT_READY: No = No(20);
const APPROVAL_REQUIRED: No = No(21);
const STALE_IDENTITY: No = No(22);

pub const MAX_NAMED: usize = 32;
pub const LIFECYCLE_ACTIVE: u64 = 0;
pub const LIFECYCLE_ASLEEP: u64 = 1;
pub const LIFECYCLE_HIBERNATING: u64 = 2;
pub const LIFECYCLE_RETIRED: u64 = 3;

const AGENT_KEY: &[u8] = b"agent";
const GOVERNANCE_KEY: &[u8] = b"governance";
const VERDICT_STATEMENT: &str = "chronolog-ledger/agent/subtask-verdict/v1";
const ORDER_AUTH_STATEMENT: &str = "chronolog-ledger/agent/order-auth/v1";

fn task_key(number: u64) -> Vec<u8> {
    [&b"task/"[..], &number.to_be_bytes()].concat()
}
fn order_key(order_ref: &Id) -> Vec<u8> {
    [&b"order/"[..], &order_ref[..]].concat()
}
fn amend_key(proposal_id: u64) -> Vec<u8> {
    [&b"amend/"[..], &proposal_id.to_be_bytes()].concat()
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
    BeneficiarySpec {
        cap: Option<Amount> = "cap",
        who: Id = "who",
        share_bps: u64 = "shareBps",
    }
}
record! {
    Beneficiary {
        cap: Option<Amount> = "cap",
        who: Id = "who",
        paid: Amount = "paid",
        share_bps: u64 = "shareBps",
    }
}
record! {
    SuccessorPolicy {
        key: Id = "key",
        code_hash: Option<Id> = "codeHash",
        ready_at_ms: u64 = "readyAtMs",
    }
}
record! {
    /// Cross-log anchor tying this treasury to the agent's own home/identity log via Chronolog `shown` rows.
    IdentityAnchor {
        domain: DomainId = "domain",
        row_key: Rc<[u8]> = "rowKey",
        source: Rc<str> = "source",
        account: Id = "account",
        generation: u64 = "generation",
    }
}
record! {
    /// Canonical CBOR published in a state row on the agent's identity log and verified cross-log via `ShownPart`.
    AgentIdentityRecord {
        agent: Id = "agent",
        code_hash: Option<Id> = "codeHash",
        generation: u64 = "generation",
    }
}
record! {
    GovernanceOpening {
        waker: Option<Id> = "waker",
        guardian: Option<Id> = "guardian",
        reviewer: Option<Id> = "reviewer",
        caretaker: Option<Id> = "caretaker",
        sovereign: bool = "sovereign",
        max_pause_ms: u64 = "maxPauseMs",
        wind_down_to: Option<Id> = "windDownTo",
        beneficiaries: Vec<BeneficiarySpec> = "beneficiaries",
        identity_anchor: Option<IdentityAnchor> = "identityAnchor",
        amendment_delay_ms: u64 = "amendmentDelayMs",
    }
}
record! {
    GovernanceState {
        waker: Option<Id> = "waker",
        guardian: Option<Id> = "guardian",
        reviewer: Option<Id> = "reviewer",
        caretaker: Option<Id> = "caretaker",
        lifecycle: u64 = "lifecycle",
        proposals: u64 = "proposals",
        sovereign: bool = "sovereign",
        successor: Option<SuccessorPolicy> = "successor",
        max_pause_ms: u64 = "maxPauseMs",
        wind_down_to: Option<Id> = "windDownTo",
        beneficiaries: Vec<Beneficiary> = "beneficiaries",
        paused_until_ms: u64 = "pausedUntilMs",
        identity_anchor: Option<IdentityAnchor> = "identityAnchor",
        amendment_delay_ms: u64 = "amendmentDelayMs",
    }
}
choice! { RoleChange {
    Keep = "keep" {},
    Set = "set" { member: Id = "member" },
    Clear = "clear" {},
} }
record! {
    AmendmentChange {
        agent: Option<Id> = "agent",
        waker: RoleChange = "waker",
        guardian: RoleChange = "guardian",
        reviewer: RoleChange = "reviewer",
        caretaker: RoleChange = "caretaker",
        verifiers: Option<Vec<Id>> = "verifiers",
        max_pause_ms: Option<u64> = "maxPauseMs",
        wind_down_to: RoleChange = "windDownTo",
        constitution: Option<AgentConstitution> = "constitution",
        question_hash: Option<Id> = "questionHash",
        identity_anchor: Option<IdentityAnchor> = "identityAnchor",
        amendment_delay_ms: Option<u64> = "amendmentDelayMs",
        compute_providers: Option<Vec<Id>> = "computeProviders",
    }
}
record! {
    AmendmentProposal {
        change: AmendmentChange = "change",
        ready_at_ms: Option<u64> = "readyAtMs",
        proposed_at_ms: u64 = "proposedAtMs",
        agent_approved: bool = "agentApproved",
        reviewer_approved: bool = "reviewerApproved",
    }
}
record! {
    OrderRecord {
        paid: bool = "paid",
        payee: Id = "payee",
        compute: bool = "compute",
        max_amount: Amount = "maxAmount",
        expires_at_ms: u64 = "expiresAtMs",
    }
}
record! {
    OrderAuthStatement {
        agent: Id = "agent",
        payee: Id = "payee",
        compute: bool = "compute",
        order_ref: Id = "orderRef",
        max_amount: Amount = "maxAmount",
        expires_at_ms: u64 = "expiresAtMs",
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

record! {
    /// What one begins with, and so what its id stands for.
    Opening {
        agent: Id = "agent",
        asset: Id = "asset",
        owner: Id = "owner",
        amount: Amount = "amount",
        epoch_ms: u64 = "epochMs",
        max_per_tx: Amount = "maxPerTx",
        verifiers: Vec<Id> = "verifiers",
        governance: Option<GovernanceOpening> = "governance",
        longest_task_ms: u64 = "longestTaskMs",
        compute_providers: Vec<Id> = "computeProviders",
        max_epoch_drawdown: Amount = "maxEpochDrawdown",
        min_runway_reserve: Amount = "minRunwayReserve",
        max_compute_per_epoch: Amount = "maxComputePerEpoch",
    }
}
choice! { Wish {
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
    AmendLists = "amendLists" { verifiers: Vec<Id> = "verifiers", compute_providers: Vec<Id> = "computeProviders" },
    Graduate = "graduate" { governance: GovernanceOpening = "governance" },
    GuardianPause = "guardianPause" { duration_ms: u64 = "durationMs" },
    GuardianUnpause = "guardianUnpause" {},
    SetBeneficiaries = "setBeneficiaries" { beneficiaries: Vec<BeneficiarySpec> = "beneficiaries" },
    DistributeSurplus = "distributeSurplus" { amount: Amount = "amount" },
    AuthorizeOrder = "authorizeOrder" {
        payee: Id = "payee",
        compute: bool = "compute",
        order_ref: Id = "orderRef",
        max_amount: Amount = "maxAmount",
        expires_at_ms: u64 = "expiresAtMs"
    },
    ExecuteOrder = "executeOrder" { amount: Amount = "amount", order_ref: Id = "orderRef" },
    PayOrder = "payOrder" {
        payee: Id = "payee",
        amount: Amount = "amount",
        compute: bool = "compute",
        order_ref: Id = "orderRef",
        max_amount: Amount = "maxAmount",
        expires_at_ms: u64 = "expiresAtMs"
    },
    ProposeAmendment = "proposeAmendment" { change: AmendmentChange = "change", proposal_id: u64 = "proposalId" },
    ApproveAmendment = "approveAmendment" { proposal_id: u64 = "proposalId" },
    CancelAmendment = "cancelAmendment" { proposal_id: u64 = "proposalId" },
    EnactAmendment = "enactAmendment" { proposal_id: u64 = "proposalId" },
    SetSuccessor = "setSuccessor" { successor: Option<SuccessorPolicy> = "successor" },
    ActivateSuccessor = "activateSuccessor" { code_hash: Option<Id> = "codeHash" },
    SyncIdentity = "syncIdentity" {},
    SetLifecycle = "setLifecycle" { state: u64 = "state" },
    WindDown = "windDown" {},
} }

impl AgentConstitution {
    fn fits(&self) -> bool {
        [self.min_runway_reserve, self.max_per_tx, self.max_epoch_drawdown, self.max_compute_per_epoch]
            .iter()
            .all(Amount::is_u128)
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

impl GovernanceState {
    fn default_owned() -> Self {
        Self {
            waker: None,
            guardian: None,
            reviewer: None,
            caretaker: None,
            lifecycle: LIFECYCLE_ACTIVE,
            proposals: 0,
            sovereign: false,
            successor: None,
            max_pause_ms: 0,
            wind_down_to: None,
            beneficiaries: Vec::new(),
            paused_until_ms: 0,
            identity_anchor: None,
            amendment_delay_ms: 0,
        }
    }
    fn from_opening(o: GovernanceOpening, prior: &[Beneficiary]) -> Result<Self, No> {
        if o.guardian.is_some() && o.max_pause_ms == 0 {
            return Err(MALFORMED);
        }
        let beneficiaries = build_beneficiaries(o.beneficiaries, prior)?;
        Ok(Self {
            waker: o.waker,
            guardian: o.guardian,
            reviewer: o.reviewer,
            caretaker: o.caretaker,
            lifecycle: LIFECYCLE_ACTIVE,
            proposals: 0,
            sovereign: o.sovereign,
            successor: None,
            max_pause_ms: o.max_pause_ms,
            wind_down_to: o.wind_down_to,
            beneficiaries,
            paused_until_ms: 0,
            identity_anchor: o.identity_anchor,
            amendment_delay_ms: o.amendment_delay_ms,
        })
    }
}

fn build_beneficiaries(specs: Vec<BeneficiarySpec>, prior: &[Beneficiary]) -> Result<Vec<Beneficiary>, No> {
    if specs.len() > MAX_NAMED {
        return Err(MALFORMED);
    }
    let mut total_bps: u64 = 0;
    let mut out = Vec::with_capacity(specs.len());
    for (i, b) in specs.iter().enumerate() {
        if specs[..i].iter().any(|p| p.who == b.who) {
            return Err(MALFORMED);
        }
        if b.cap.is_some_and(|c| !c.is_u128()) {
            return Err(MALFORMED);
        }
        total_bps = total_bps.checked_add(b.share_bps).ok_or(MALFORMED)?;
        if total_bps > 10_000 {
            return Err(MALFORMED);
        }
        let paid = prior.iter().find(|p| p.who == b.who).map_or(Amount::ZERO, |p| p.paid);
        out.push(Beneficiary { cap: b.cap, who: b.who, paid, share_bps: b.share_bps });
    }
    Ok(out)
}

fn apply_role(current: Option<Id>, change: &RoleChange) -> Option<Id> {
    match change {
        RoleChange::Keep {} => current,
        RoleChange::Set { member } => Some(*member),
        RoleChange::Clear {} => None,
    }
}

fn validate_change(g: &GovernanceState, change: &AmendmentChange) -> Result<(), No> {
    if let Some(c) = &change.constitution {
        if !c.fits() {
            return Err(MALFORMED);
        }
    }
    if let Some(ps) = &change.compute_providers {
        if named_twice(ps) {
            return Err(MALFORMED);
        }
    }
    if let Some(vs) = &change.verifiers {
        if named_twice(vs) {
            return Err(MALFORMED);
        }
    }
    let next_guardian = apply_role(g.guardian, &change.guardian);
    let next_max_pause = change.max_pause_ms.unwrap_or(g.max_pause_ms);
    if next_guardian.is_some() && next_max_pause == 0 {
        return Err(MALFORMED);
    }
    Ok(())
}

/// Checks whether ANY candidate principal speaks for this deal without adding speculative non-signing
/// accounts to `word.relies`: direct signers are checked across all candidates first.
fn any_speaks(q: &Question, mine: &Mine, said: &mut Word, candidates: &[Option<Id>]) -> bool {
    for who in candidates.iter().flatten() {
        if mine.signers.contains(who) {
            return true;
        }
    }
    for who in candidates.iter().flatten() {
        if q.asked_before(&mine.me, who) {
            return q.speaks(who, mine, said);
        }
    }
    false
}

fn check_active_unpaused(s: &AgentState, g: &GovernanceState, at_ms: u64) -> Result<(), No> {
    if g.lifecycle == LIFECYCLE_RETIRED {
        return Err(RETIRED);
    }
    if g.lifecycle != LIFECYCLE_ACTIVE {
        return Err(INACTIVE);
    }
    if s.frozen || is_paused(g.paused_until_ms, at_ms) {
        return Err(FROZEN);
    }
    Ok(())
}

fn verdict_given(q: &Question, mine: &Mine, said: &mut Word, verifier: &Id, subtask: u64, artifact_hash: &Id) -> bool {
    if mine.signers.contains(verifier) {
        return true;
    }
    let kind = statement_type(VERDICT_STATEMENT);
    if q.statements.iter().any(|st| {
        st.core.type_id == kind
            && st.core.signers.contains(verifier)
            && decode::<SubtaskVerdict>(&st.core.payload)
                .is_ok_and(|v| v.agent == mine.me && v.subtask == subtask && v.artifact_hash == *artifact_hash)
    }) {
        return true;
    }
    q.speaks(verifier, mine, said)
}

#[allow(clippy::too_many_arguments)]
fn order_auth_given(
    q: &Question,
    mine: &Mine,
    said: &mut Word,
    agent: &Id,
    order_ref: &Id,
    payee: &Id,
    max_amount: Amount,
    compute: bool,
    expires_at_ms: u64,
) -> bool {
    if mine.signers.contains(agent) {
        return true;
    }
    let kind = statement_type(ORDER_AUTH_STATEMENT);
    if q.statements.iter().any(|st| {
        st.core.type_id == kind
            && st.core.signers.contains(agent)
            && decode::<OrderAuthStatement>(&st.core.payload).is_ok_and(|a| {
                a.agent == mine.me
                    && a.order_ref == *order_ref
                    && a.payee == *payee
                    && a.max_amount == max_amount
                    && a.compute == compute
                    && a.expires_at_ms == expires_at_ms
            })
    }) {
        return true;
    }
    q.speaks(agent, mine, said)
}

fn load_governance(state: &State) -> Result<GovernanceState, No> {
    Ok(state.get::<GovernanceState>(GOVERNANCE_KEY)?.unwrap_or_else(GovernanceState::default_owned))
}

contract::program!(needs, begin, run);
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    Needs::of(1200, first, input)
}
fn begin(first: &[u8], q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let Opening {
        agent,
        asset,
        owner,
        amount,
        epoch_ms,
        max_per_tx,
        verifiers,
        governance,
        longest_task_ms,
        compute_providers,
        max_epoch_drawdown,
        min_runway_reserve,
        max_compute_per_epoch,
    } = decode(first).map_err(|_| MALFORMED)?;
    let constitution = AgentConstitution {
        epoch_ms,
        max_per_tx,
        longest_task_ms,
        max_epoch_drawdown,
        min_runway_reserve,
        max_compute_per_epoch,
    };
    if !amount.is_u128() || !constitution.fits() || named_twice(&compute_providers) || named_twice(&verifiers) {
        return Err(MALFORMED);
    }
    let gov = match governance {
        None => GovernanceState::default_owned(),
        Some(o) => GovernanceState::from_opening(o, &[])?,
    };
    let st = AgentState {
        held: amount,
        agent,
        asset,
        epoch: epoch_of(epoch_ms, q.at_ms),
        owner,
        tasks: 0,
        frozen: false,
        verifiers,
        encumbered: Amount::ZERO,
        compute_spent: Amount::ZERO,
        constitution,
        economic_spent: Amount::ZERO,
        compute_providers,
    };
    let mut said = yes();
    said.want(mine.me, asset, amount.low());
    state.set(AGENT_KEY, &st)?;
    state.set(GOVERNANCE_KEY, &gov)?;
    Ok(said)
}

fn run(input: &[u8], q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let wish: Wish = decode(input).map_err(|_| MALFORMED)?;
    let mut s = state.get::<AgentState>(AGENT_KEY)?.ok_or(MALFORMED)?;
    let mut g = load_governance(state)?;
    let mut said = yes();

    match wish {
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
            if !q.speaks(&s.agent, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            check_active_unpaused(&s, &g, q.at_ms)?;
            if amount == Amount::ZERO || !amount.is_u128() {
                return Err(MALFORMED);
            }
            let row = q.mine(&mine.me, &s.asset)?;
            let next = check_economic_spend(
                &s.constitution_values(),
                &s.usage(),
                s.held.low(),
                s.encumbered.low(),
                q.at_ms,
                amount.low(),
            )
            .ok_or(OVER_LIMIT)?;
            s.apply_usage(next);
            s.leaves(amount.low())?;
            said.spends(row, amount.low(), To::Account { owner: to });
            state.set(AGENT_KEY, &s)?;
        }
        Wish::RefillCompute { amount, provider } => {
            if !q.speaks(&s.agent, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            check_active_unpaused(&s, &g, q.at_ms)?;
            if !s.compute_providers.contains(&provider) {
                return Err(UNKNOWN_PROVIDER);
            }
            if amount == Amount::ZERO || !amount.is_u128() {
                return Err(MALFORMED);
            }
            let row = q.mine(&mine.me, &s.asset)?;
            let next = check_compute_spend(
                &s.constitution_values(),
                &s.usage(),
                s.held.low(),
                s.encumbered.low(),
                q.at_ms,
                amount.low(),
            )
            .ok_or(OVER_LIMIT)?;
            s.apply_usage(next);
            s.leaves(amount.low())?;
            said.spends(row, amount.low(), To::Account { owner: provider });
            state.set(AGENT_KEY, &s)?;
        }
        Wish::PostSubtask { budget, worker, number, verifier, deadline_ms } => {
            if !q.speaks(&s.agent, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            check_active_unpaused(&s, &g, q.at_ms)?;
            if budget == Amount::ZERO || !budget.is_u128() || deadline_ms <= q.at_ms {
                return Err(MALFORMED);
            }
            if !s.verifiers.contains(&verifier) {
                return Err(UNKNOWN_VERIFIER);
            }
            if deadline_ms - q.at_ms > s.constitution.longest_task_ms {
                return Err(OVER_LIMIT);
            }
            if number != s.tasks {
                return Err(OUT_OF_TURN);
            }
            s.tasks = number.checked_add(1).ok_or(MALFORMED)?;
            let key = task_key(number);
            if state.has(&key) {
                return Err(TASK_EXISTS);
            }
            let next = check_economic_spend(
                &s.constitution_values(),
                &s.usage(),
                s.held.low(),
                s.encumbered.low(),
                q.at_ms,
                budget.low(),
            )
            .ok_or(OVER_LIMIT)?;
            let next_encumbered = s.encumbered.low().checked_add(budget.low()).ok_or(OVER_LIMIT)?;
            s.apply_usage(next);
            s.encumbered = Amount::from_u128(next_encumbered);
            state.set(&key, &Subtask { budget, worker, verifier, deadline_ms })?;
            state.set(AGENT_KEY, &s)?;
        }
        Wish::SettleSubtask { number, artifact_hash } => {
            // Existing obligations ALWAYS settle even while frozen, paused, asleep, hibernating, or retired.
            let key = task_key(number);
            let task = state.get::<Subtask>(&key)?.ok_or(NO_TASK)?;
            if !verdict_given(q, mine, &mut said, &task.verifier, number, &artifact_hash) {
                return Err(NOT_ALLOWED);
            }
            let row = q.mine(&mine.me, &s.asset)?;
            let next_encumbered = s.encumbered.low().checked_sub(task.budget.low()).ok_or(MALFORMED)?;
            s.encumbered = Amount::from_u128(next_encumbered);
            s.leaves(task.budget.low())?;
            said.pays_out(row, task.budget.low(), To::Account { owner: task.worker });
            state.drop(&key);
            state.set(AGENT_KEY, &s)?;
        }
        Wish::ReclaimSubtask { number } => {
            let key = task_key(number);
            let task = state.get::<Subtask>(&key)?.ok_or(NO_TASK)?;
            let allowed = any_speaks(
                q,
                mine,
                &mut said,
                &[Some(s.agent), (!g.sovereign).then_some(s.owner), g.caretaker],
            );
            if !allowed {
                return Err(NOT_ALLOWED);
            }
            if q.at_ms < task.deadline_ms {
                return Err(NOT_EXPIRED);
            }
            let next_encumbered = s.encumbered.low().checked_sub(task.budget.low()).ok_or(MALFORMED)?;
            s.encumbered = Amount::from_u128(next_encumbered);
            state.drop(&key);
            state.set(AGENT_KEY, &s)?;
        }
        Wish::SetFrozen { frozen } => {
            if g.sovereign {
                return Err(SOVEREIGN_LOCKED);
            }
            if !q.speaks(&s.owner, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            s.frozen = frozen;
            said.agrees = Agrees::Deal {};
            state.set(AGENT_KEY, &s)?;
        }
        Wish::Amend { constitution } => {
            if g.sovereign {
                return Err(SOVEREIGN_LOCKED);
            }
            if !q.speaks(&s.owner, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            if !constitution.fits() {
                return Err(MALFORMED);
            }
            let spent = amended(s.constitution.epoch_ms, constitution.epoch_ms, &s.usage(), q.at_ms);
            s.apply_usage(spent);
            s.constitution = constitution;
            said.agrees = Agrees::Deal {};
            state.set(AGENT_KEY, &s)?;
        }
        Wish::AmendLists { verifiers, compute_providers } => {
            if g.sovereign {
                return Err(SOVEREIGN_LOCKED);
            }
            if g.lifecycle == LIFECYCLE_RETIRED {
                return Err(RETIRED);
            }
            if !q.speaks(&s.owner, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            if named_twice(&compute_providers) || named_twice(&verifiers) {
                return Err(MALFORMED);
            }
            s.compute_providers = compute_providers;
            s.verifiers = verifiers;
            said.agrees = Agrees::Deal {};
            state.set(AGENT_KEY, &s)?;
        }
        Wish::KillSwitch { to } => {
            if g.sovereign {
                return Err(SOVEREIGN_LOCKED);
            }
            if !q.speaks(&s.owner, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            let payout = kill_switch_payout(s.held.low(), s.encumbered.low());
            s.leaves(payout)?;
            s.frozen = true;
            said.agrees = Agrees::Deal {};
            if payout > 0 {
                said.spends(q.mine(&mine.me, &s.asset)?, payout, To::Account { owner: to });
            }
            state.set(AGENT_KEY, &s)?;
        }
        Wish::Graduate { governance } => {
            if g.sovereign {
                return Err(SOVEREIGN_LOCKED);
            }
            if g.lifecycle == LIFECYCLE_RETIRED {
                return Err(RETIRED);
            }
            if !q.speaks(&s.owner, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            if !governance.sovereign {
                return Err(MALFORMED);
            }
            let mut next_gov = GovernanceState::from_opening(governance, &g.beneficiaries)?;
            next_gov.proposals = g.proposals;
            next_gov.lifecycle = g.lifecycle;
            next_gov.successor = g.successor;
            // Clear owner freeze upon irrevocable graduation so no orphaned owner freeze can brick a sovereign agent.
            s.frozen = false;
            said.agrees = Agrees::Deal {};
            state.set(AGENT_KEY, &s)?;
            state.set(GOVERNANCE_KEY, &next_gov)?;
        }
        Wish::GuardianPause { duration_ms } => {
            if g.lifecycle == LIFECYCLE_RETIRED {
                return Err(RETIRED);
            }
            let guardian = g.guardian.ok_or(NOT_ALLOWED)?;
            if !q.speaks(&guardian, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            let until = pause_until(q.at_ms, duration_ms, g.max_pause_ms).ok_or(OVER_LIMIT)?;
            g.paused_until_ms = until;
            said.agrees = Agrees::Deal {};
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::GuardianUnpause {} => {
            if g.lifecycle == LIFECYCLE_RETIRED {
                return Err(RETIRED);
            }
            let guardian_ok = g.guardian.is_some_and(|gu| q.can_speak(&gu, mine));
            if guardian_ok {
                let gu = g.guardian.ok_or(NOT_ALLOWED)?;
                if !q.speaks(&gu, mine, &mut said) {
                    return Err(NOT_ALLOWED);
                }
            } else if let Some(rev) = g.reviewer {
                if !q.speaks(&s.agent, mine, &mut said) || !q.speaks(&rev, mine, &mut said) {
                    return Err(NOT_ALLOWED);
                }
            } else {
                return Err(NOT_ALLOWED);
            }
            g.paused_until_ms = 0;
            said.agrees = Agrees::Deal {};
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::SetBeneficiaries { beneficiaries } => {
            if g.sovereign {
                if !q.speaks(&s.agent, mine, &mut said) {
                    return Err(NOT_ALLOWED);
                }
                check_active_unpaused(&s, &g, q.at_ms)?;
            } else {
                if g.lifecycle == LIFECYCLE_RETIRED {
                    return Err(RETIRED);
                }
                if !q.speaks(&s.owner, mine, &mut said) {
                    return Err(NOT_ALLOWED);
                }
            }
            g.beneficiaries = build_beneficiaries(beneficiaries, &g.beneficiaries)?;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::DistributeSurplus { amount } => {
            if !q.speaks(&s.agent, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            check_active_unpaused(&s, &g, q.at_ms)?;
            if amount == Amount::ZERO || !amount.is_u128() || g.beneficiaries.is_empty() {
                return Err(MALFORMED);
            }
            let available = distributable_surplus(
                s.held.low(),
                s.encumbered.low(),
                s.constitution.min_runway_reserve.low(),
            );
            if amount.low() > available {
                return Err(OVER_LIMIT);
            }
            let row = q.mine(&mine.me, &s.asset)?;
            let mut total_paid: u128 = 0;
            for b in &mut g.beneficiaries {
                let raw = share_of(amount.low(), b.share_bps).ok_or(MALFORMED)?;
                let pay = match b.cap {
                    None => raw,
                    Some(cap) => raw.min(cap.low().saturating_sub(b.paid.low())),
                };
                if pay > 0 {
                    b.paid = Amount::from_u128(b.paid.low().checked_add(pay).ok_or(OVER_LIMIT)?);
                    total_paid = total_paid.checked_add(pay).ok_or(OVER_LIMIT)?;
                    said.pays_out(row, pay, To::Account { owner: b.who });
                }
            }
            if total_paid == 0 {
                return Err(OVER_LIMIT);
            }
            s.leaves(total_paid)?;
            state.set(AGENT_KEY, &s)?;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::AuthorizeOrder { payee, compute, order_ref, max_amount, expires_at_ms } => {
            if !q.speaks(&s.agent, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            check_active_unpaused(&s, &g, q.at_ms)?;
            if max_amount == Amount::ZERO || !max_amount.is_u128() || expires_at_ms < q.at_ms {
                return Err(MALFORMED);
            }
            if compute && !s.compute_providers.contains(&payee) {
                return Err(UNKNOWN_PROVIDER);
            }
            let key = order_key(&order_ref);
            if state.has(&key) {
                return Err(ORDER_EXISTS);
            }
            state.set(&key, &OrderRecord { paid: false, payee, compute, max_amount, expires_at_ms })?;
        }
        Wish::ExecuteOrder { amount, order_ref } => {
            check_active_unpaused(&s, &g, q.at_ms)?;
            if amount == Amount::ZERO || !amount.is_u128() {
                return Err(MALFORMED);
            }
            let key = order_key(&order_ref);
            let mut order = state.get::<OrderRecord>(&key)?.ok_or(NO_ORDER)?;
            if order.paid {
                return Err(ORDER_EXISTS);
            }
            if q.at_ms > order.expires_at_ms {
                return Err(ORDER_EXPIRED);
            }
            if amount.low() > order.max_amount.low() {
                return Err(OVER_LIMIT);
            }
            let row = q.mine(&mine.me, &s.asset)?;
            let next = if order.compute {
                if !s.compute_providers.contains(&order.payee) {
                    return Err(UNKNOWN_PROVIDER);
                }
                check_compute_spend(
                    &s.constitution_values(),
                    &s.usage(),
                    s.held.low(),
                    s.encumbered.low(),
                    q.at_ms,
                    amount.low(),
                )
            } else {
                check_economic_spend(
                    &s.constitution_values(),
                    &s.usage(),
                    s.held.low(),
                    s.encumbered.low(),
                    q.at_ms,
                    amount.low(),
                )
            }
            .ok_or(OVER_LIMIT)?;
            s.apply_usage(next);
            s.leaves(amount.low())?;
            order.paid = true;
            // Payee is locked by the agent's authorization: no operator can divert payment to itself.
            said.pays_out(row, amount.low(), To::Account { owner: order.payee });
            state.set(&key, &order)?;
            state.set(AGENT_KEY, &s)?;
        }
        Wish::PayOrder { payee, amount, compute, order_ref, max_amount, expires_at_ms } => {
            check_active_unpaused(&s, &g, q.at_ms)?;
            if amount == Amount::ZERO || !amount.is_u128() || !max_amount.is_u128() {
                return Err(MALFORMED);
            }
            if q.at_ms > expires_at_ms {
                return Err(ORDER_EXPIRED);
            }
            if amount.low() > max_amount.low() {
                return Err(OVER_LIMIT);
            }
            let key = order_key(&order_ref);
            if state.has(&key) {
                return Err(ORDER_EXISTS);
            }
            if !order_auth_given(q, mine, &mut said, &s.agent, &order_ref, &payee, max_amount, compute, expires_at_ms) {
                return Err(NOT_ALLOWED);
            }
            let row = q.mine(&mine.me, &s.asset)?;
            let next = if compute {
                if !s.compute_providers.contains(&payee) {
                    return Err(UNKNOWN_PROVIDER);
                }
                check_compute_spend(
                    &s.constitution_values(),
                    &s.usage(),
                    s.held.low(),
                    s.encumbered.low(),
                    q.at_ms,
                    amount.low(),
                )
            } else {
                check_economic_spend(
                    &s.constitution_values(),
                    &s.usage(),
                    s.held.low(),
                    s.encumbered.low(),
                    q.at_ms,
                    amount.low(),
                )
            }
            .ok_or(OVER_LIMIT)?;
            s.apply_usage(next);
            s.leaves(amount.low())?;
            said.pays_out(row, amount.low(), To::Account { owner: payee });
            state.set(&key, &OrderRecord { paid: true, payee, compute, max_amount, expires_at_ms })?;
            state.set(AGENT_KEY, &s)?;
        }
        Wish::ProposeAmendment { change, proposal_id } => {
            if g.lifecycle == LIFECYCLE_RETIRED {
                return Err(RETIRED);
            }
            if proposal_id != g.proposals {
                return Err(OUT_OF_TURN);
            }
            validate_change(&g, &change)?;
            let agent_can = g.lifecycle == LIFECYCLE_ACTIVE && q.can_speak(&s.agent, mine);
            let reviewer_can = g.reviewer.is_some_and(|rev| q.can_speak(&rev, mine));
            let guardian_can = g.guardian.is_some_and(|gu| q.can_speak(&gu, mine));
            let owner_can = !g.sovereign && q.can_speak(&s.owner, mine);
            if !agent_can && !reviewer_can && !guardian_can && !owner_can {
                return Err(NOT_ALLOWED);
            }
            let agent_approved = agent_can && q.speaks(&s.agent, mine, &mut said);
            let reviewer_approved = if reviewer_can {
                let rev = g.reviewer.ok_or(NOT_ALLOWED)?;
                q.speaks(&rev, mine, &mut said)
            } else {
                false
            };
            if !agent_approved && !reviewer_approved {
                if guardian_can {
                    let gu = g.guardian.ok_or(NOT_ALLOWED)?;
                    if !q.speaks(&gu, mine, &mut said) {
                        return Err(NOT_ALLOWED);
                    }
                } else if owner_can && !q.speaks(&s.owner, mine, &mut said) {
                    return Err(NOT_ALLOWED);
                }
            }
            let all_approved = agent_approved && (g.reviewer.is_none() || reviewer_approved);
            let ready_at_ms = if all_approved {
                Some(amendment_ready_at(q.at_ms, g.amendment_delay_ms).ok_or(OVER_LIMIT)?)
            } else {
                None
            };
            g.proposals = proposal_id.checked_add(1).ok_or(MALFORMED)?;
            state.set(
                &amend_key(proposal_id),
                &AmendmentProposal {
                    change,
                    ready_at_ms,
                    proposed_at_ms: q.at_ms,
                    agent_approved,
                    reviewer_approved,
                },
            )?;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::ApproveAmendment { proposal_id } => {
            if g.lifecycle == LIFECYCLE_RETIRED {
                return Err(RETIRED);
            }
            let key = amend_key(proposal_id);
            let mut prop = state.get::<AmendmentProposal>(&key)?.ok_or(NO_PROPOSAL)?;
            let mut recorded = false;
            // Explicit agent approval requires the agent to be Active (never satisfied while hibernating or by caretaker).
            if g.lifecycle == LIFECYCLE_ACTIVE && q.can_speak(&s.agent, mine) && q.speaks(&s.agent, mine, &mut said) {
                prop.agent_approved = true;
                recorded = true;
            }
            if let Some(rev) = g.reviewer {
                if q.can_speak(&rev, mine) && q.speaks(&rev, mine, &mut said) {
                    prop.reviewer_approved = true;
                    recorded = true;
                }
            }
            if !recorded {
                return Err(NOT_ALLOWED);
            }
            if prop.ready_at_ms.is_none() && prop.agent_approved && (g.reviewer.is_none() || prop.reviewer_approved) {
                prop.ready_at_ms = Some(amendment_ready_at(q.at_ms, g.amendment_delay_ms).ok_or(OVER_LIMIT)?);
            }
            state.set(&key, &prop)?;
        }
        Wish::CancelAmendment { proposal_id } => {
            let key = amend_key(proposal_id);
            if !state.has(&key) {
                return Err(NO_PROPOSAL);
            }
            let allowed = any_speaks(
                q,
                mine,
                &mut said,
                &[Some(s.agent), g.guardian, g.reviewer, (!g.sovereign).then_some(s.owner)],
            );
            if !allowed {
                return Err(NOT_ALLOWED);
            }
            state.drop(&key);
        }
        Wish::EnactAmendment { proposal_id } => {
            if g.lifecycle == LIFECYCLE_RETIRED {
                return Err(RETIRED);
            }
            let key = amend_key(proposal_id);
            let prop = state.get::<AmendmentProposal>(&key)?.ok_or(NO_PROPOSAL)?;
            if !prop.agent_approved || (g.reviewer.is_some() && !prop.reviewer_approved) {
                return Err(APPROVAL_REQUIRED);
            }
            let ready_at = prop.ready_at_ms.ok_or(APPROVAL_REQUIRED)?;
            if !amendment_ready(ready_at, q.at_ms) {
                return Err(NOT_READY);
            }
            validate_change(&g, &prop.change)?;
            if let Some(constitution) = prop.change.constitution {
                let spent = amended(s.constitution.epoch_ms, constitution.epoch_ms, &s.usage(), q.at_ms);
                s.apply_usage(spent);
                s.constitution = constitution;
            }
            if let Some(providers) = prop.change.compute_providers {
                s.compute_providers = providers;
            }
            if let Some(verifiers) = prop.change.verifiers {
                s.verifiers = verifiers;
            }
            if let Some(new_agent) = prop.change.agent {
                s.agent = new_agent;
            }
            g.guardian = apply_role(g.guardian, &prop.change.guardian);
            g.reviewer = apply_role(g.reviewer, &prop.change.reviewer);
            g.caretaker = apply_role(g.caretaker, &prop.change.caretaker);
            g.waker = apply_role(g.waker, &prop.change.waker);
            g.wind_down_to = apply_role(g.wind_down_to, &prop.change.wind_down_to);
            if let Some(max_pause) = prop.change.max_pause_ms {
                g.max_pause_ms = max_pause;
            }
            if let Some(delay) = prop.change.amendment_delay_ms {
                g.amendment_delay_ms = delay;
            }
            if let Some(anchor) = prop.change.identity_anchor {
                g.identity_anchor = Some(anchor);
            }
            if g.guardian.is_some() && g.max_pause_ms == 0 {
                return Err(MALFORMED);
            }
            state.drop(&key);
            state.set(AGENT_KEY, &s)?;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::SetSuccessor { successor } => {
            if !q.speaks(&s.agent, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            check_active_unpaused(&s, &g, q.at_ms)?;
            g.successor = successor;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::ActivateSuccessor { code_hash } => {
            if g.lifecycle == LIFECYCLE_RETIRED {
                return Err(RETIRED);
            }
            let succ = g.successor.as_ref().ok_or(NOT_ALLOWED)?;
            if !q.speaks(&succ.key, mine, &mut said) {
                return Err(NOT_ALLOWED);
            }
            if q.at_ms < succ.ready_at_ms {
                return Err(NOT_READY);
            }
            if succ.code_hash != code_hash {
                return Err(NOT_ALLOWED);
            }
            s.agent = succ.key;
            g.successor = None;
            state.set(AGENT_KEY, &s)?;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::SyncIdentity {} => {
            if g.lifecycle == LIFECYCLE_RETIRED {
                return Err(RETIRED);
            }
            let anchor = g.identity_anchor.as_mut().ok_or(STALE_IDENTITY)?;
            let mut found: Option<AgentIdentityRecord> = None;
            for part in &q.shown {
                let trusted = matches!(&part.of, ShownFrom::Source { name } if name == &anchor.source)
                    && part.through_ms.is_some();
                if !trusted {
                    continue;
                }
                for row in &part.rows {
                    if is_state_row(&anchor.domain, &row.path, &anchor.account, &anchor.row_key) {
                        if let Some(bytes) = &row.value {
                            if let Ok(rec) = decode::<AgentIdentityRecord>(bytes) {
                                found = Some(rec);
                                break;
                            }
                        }
                    }
                }
                if found.is_some() {
                    break;
                }
            }
            let rec = found.ok_or(STALE_IDENTITY)?;
            if rec.generation <= anchor.generation {
                return Err(STALE_IDENTITY);
            }
            s.agent = rec.agent;
            anchor.generation = rec.generation;
            state.set(AGENT_KEY, &s)?;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::SetLifecycle { state: next_state } => {
            if g.lifecycle == LIFECYCLE_RETIRED {
                return Err(RETIRED);
            }
            match next_state {
                LIFECYCLE_ASLEEP | LIFECYCLE_HIBERNATING => {
                    if !q.speaks(&s.agent, mine, &mut said) {
                        return Err(NOT_ALLOWED);
                    }
                    g.lifecycle = next_state;
                }
                LIFECYCLE_ACTIVE => {
                    if g.lifecycle == LIFECYCLE_ACTIVE {
                        return Err(MALFORMED);
                    }
                    let allowed = any_speaks(q, mine, &mut said, &[Some(s.agent), g.waker]);
                    if !allowed {
                        return Err(NOT_ALLOWED);
                    }
                    g.lifecycle = LIFECYCLE_ACTIVE;
                }
                LIFECYCLE_RETIRED => {
                    let allowed = any_speaks(q, mine, &mut said, &[Some(s.agent), (!g.sovereign).then_some(s.owner)]);
                    if !allowed {
                        return Err(NOT_ALLOWED);
                    }
                    g.lifecycle = LIFECYCLE_RETIRED;
                    s.frozen = true;
                    state.set(AGENT_KEY, &s)?;
                }
                _ => return Err(MALFORMED),
            }
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::WindDown {} => {
            if g.lifecycle != LIFECYCLE_RETIRED {
                return Err(NOT_ALLOWED);
            }
            let payout = kill_switch_payout(s.held.low(), s.encumbered.low());
            if payout > 0 {
                let row = q.mine(&mine.me, &s.asset)?;
                let mut payouts: Vec<(Id, u128)> = Vec::new();
                let mut distributed: u128 = 0;
                for b in &mut g.beneficiaries {
                    let raw = share_of(payout, b.share_bps).ok_or(MALFORMED)?;
                    let pay = match b.cap {
                        None => raw,
                        Some(cap) => raw.min(cap.low().saturating_sub(b.paid.low())),
                    };
                    if pay > 0 {
                        b.paid = Amount::from_u128(b.paid.low().checked_add(pay).ok_or(OVER_LIMIT)?);
                        distributed = distributed.checked_add(pay).ok_or(OVER_LIMIT)?;
                        payouts.push((b.who, pay));
                    }
                }
                let remainder = payout.checked_sub(distributed).ok_or(MALFORMED)?;
                if remainder > 0 {
                    let dest = g.wind_down_to.unwrap_or(s.agent);
                    if let Some((_, existing)) = payouts.iter_mut().find(|(who, _)| *who == dest) {
                        *existing = existing.checked_add(remainder).ok_or(OVER_LIMIT)?;
                    } else {
                        payouts.push((dest, remainder));
                    }
                }
                for (to, amt) in payouts {
                    said.pays_out(row, amt, To::Account { owner: to });
                }
                s.leaves(payout)?;
                state.set(AGENT_KEY, &s)?;
                state.set(GOVERNANCE_KEY, &g)?;
            }
        }
    }

    Ok(said)
}
