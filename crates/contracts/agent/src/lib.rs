//! A purse for an economically autonomous agent, from owner-controlled allowances to sovereign self-governance (Specs 22 & 29).
//! How much may go is `runway`'s (`crates/contracts/runway/proof/RunwayProof.lean`), and who may do what in which
//! state is `powers`' (`crates/contracts/powers/proof/PowersProof.lean`): both are proved. What is decided here is
//! whose signature there is, and who a verdict or an order is from.
use contract::{
    choice, decode, is_state_row, record, statement_type, yes, Agrees, Amount, DomainId, Id, Look, Mine, Needs, No,
    Question, ShownFrom, State, To, Word, WordExt, MALFORMED,
};
use powers::{after, agreed, barred, counts, may, rest_to, settled, Act, Bar, Life, Role, Stand, Ties, Turn};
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

const VERDICT_STATEMENT: &str = "chronolog-ledger/agent/subtask-verdict/v1";
const ORDER_AUTH_STATEMENT: &str = "chronolog-ledger/agent/order-auth/v1";

fn named_twice(of: &[Id]) -> bool {
    of.len() > MAX_NAMED || of.iter().enumerate().any(|(i, p)| of[..i].contains(p))
}

record! {
    AgentConstitution {
        epoch_ms: u64 = "epochMs" as "How long a period is" (span),
        max_per_tx: Amount = "maxPerTx" as "At most so much at once" (sum "agent:asset"),
        longest_task_ms: u64 = "longestTaskMs" as "The longest time a task may take" (span),
        max_epoch_drawdown: Amount = "maxEpochDrawdown" as "At most so much in each period" (sum "agent:asset"),
        min_runway_reserve: Amount = "minRunwayReserve" as "So much always stays" (sum "agent:asset"),
        max_compute_per_epoch: Amount = "maxComputePerEpoch" as "At most so much for computing in each period" (sum "agent:asset"),
    }
}
record! {
    AgentState {
        /// What was counted with `begin` and `fund` and hasn't left. What somebody else sends it lies there until `fund` counts it.
        held: Amount = "held" as "What it holds" (sum "asset"),
        agent: Id = "agent" as "The agent",
        asset: Id = "asset" as "The asset" (asset),
        epoch: u64 = "epoch",
        owner: Id = "owner" as "The owner",
        tasks: u64 = "tasks",
        frozen: bool = "frozen",
        verifiers: Vec<Id> = "verifiers",
        encumbered: Amount = "encumbered" as "Set aside for tasks" (sum "asset"),
        compute_spent: Amount = "computeSpent" as "Spent on computing in this period" (sum "asset"),
        constitution: AgentConstitution = "constitution",
        economic_spent: Amount = "economicSpent" as "Spent otherwise in this period" (sum "asset"),
        compute_providers: Vec<Id> = "computeProviders",
    }
}
record! {
    BeneficiarySpec {
        cap: Option<Amount> = "cap" as "At most so much" (sum "agent:asset"),
        who: Id = "who",
        share_bps: u64 = "shareBps" as "Their share" (bps),
    }
}
record! {
    Beneficiary {
        cap: Option<Amount> = "cap" as "At most so much" (sum "agent:asset"),
        who: Id = "who",
        paid: Amount = "paid" (sum "agent:asset"),
        share_bps: u64 = "shareBps" as "Their share" (bps),
    }
}
record! {
    SuccessorPolicy {
        key: Id = "key" as "The key that takes over",
        code_hash: Option<Id> = "codeHash" as "The code that has to run",
        ready_at_ms: u64 = "readyAtMs" as "Not before" (time),
    }
}
record! {
    /// Cross-log anchor tying this treasury to the agent's own home/identity log via Chronolog `shown` rows.
    IdentityAnchor {
        domain: DomainId = "domain" as "The ledger of its identity",
        row_key: Rc<[u8]> = "rowKey" (text),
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
        waker: Option<Id> = "waker" as "Who may wake it",
        guardian: Option<Id> = "guardian" as "Who may pause it",
        reviewer: Option<Id> = "reviewer" as "Who has to agree to changes",
        caretaker: Option<Id> = "caretaker" as "Who looks after it",
        sovereign: bool = "sovereign" as "Nobody owns it",
        max_pause_ms: u64 = "maxPauseMs" as "The longest pause" (span),
        wind_down_to: Option<Id> = "windDownTo" as "Who gets what is left",
        beneficiaries: Vec<BeneficiarySpec> = "beneficiaries" as "Who gets a share of a surplus",
        identity_anchor: Option<IdentityAnchor> = "identityAnchor" as "Where its identity is kept",
        amendment_delay_ms: u64 = "amendmentDelayMs" as "How long a change waits" (span),
    }
}
record! {
    GovernanceState {
        waker: Option<Id> = "waker" as "Who may wake it",
        guardian: Option<Id> = "guardian" as "Who may pause it",
        reviewer: Option<Id> = "reviewer" as "Who has to agree to changes",
        caretaker: Option<Id> = "caretaker" as "Who looks after it",
        lifecycle: u64 = "lifecycle",
        proposals: u64 = "proposals",
        sovereign: bool = "sovereign" as "Nobody owns it",
        successor: Option<SuccessorPolicy> = "successor",
        max_pause_ms: u64 = "maxPauseMs" as "The longest pause" (span),
        wind_down_to: Option<Id> = "windDownTo" as "Who gets what is left",
        beneficiaries: Vec<Beneficiary> = "beneficiaries" as "Who gets a share of a surplus",
        /// Proposals before this one count no more: whoever approved them then may not be who approves now.
        first_proposal: u64 = "firstProposal",
        paused_until_ms: u64 = "pausedUntilMs" (time),
        identity_anchor: Option<IdentityAnchor> = "identityAnchor" as "Where its identity is kept",
        amendment_delay_ms: u64 = "amendmentDelayMs" as "How long a change waits" (span),
    }
}
choice! { RoleChange {
    Keep = "keep" as "Stays as it is" {},
    Set = "set" as "Becomes" { member: Id = "member" },
    Clear = "clear" as "Nobody any more" {},
} }
record! {
    /// What is to be another way. An owner does it at once (`amend`), and an agent without one by an amendment.
    AmendmentChange {
        agent: Option<Id> = "agent" as "The agent",
        waker: RoleChange = "waker" as "Who may wake it",
        guardian: RoleChange = "guardian" as "Who may pause it",
        reviewer: RoleChange = "reviewer" as "Who has to agree to changes",
        caretaker: RoleChange = "caretaker" as "Who looks after it",
        verifiers: Option<Vec<Id>> = "verifiers" as "Who checks its tasks",
        max_pause_ms: Option<u64> = "maxPauseMs" as "The longest pause" (span),
        wind_down_to: RoleChange = "windDownTo" as "Who gets what is left",
        constitution: Option<AgentConstitution> = "constitution" as "Its limits",
        question_hash: Option<Id> = "questionHash" as "The question that was put",
        beneficiaries: Option<Vec<BeneficiarySpec>> = "beneficiaries" as "Who gets a share of a surplus",
        identity_anchor: Option<IdentityAnchor> = "identityAnchor" as "Where its identity is kept",
        amendment_delay_ms: Option<u64> = "amendmentDelayMs" as "How long a change waits" (span),
        compute_providers: Option<Vec<Id>> = "computeProviders" as "Who may be paid for computing",
    }
}
record! {
    AmendmentProposal {
        change: AmendmentChange = "change",
        ready_at_ms: Option<u64> = "readyAtMs" as "Can be brought in from" (time),
        proposed_at_ms: u64 = "proposedAtMs" (time),
        /// By whoever the purse belongs to: the agent once it is sovereign, and its owner before.
        holder_approved: bool = "agentApproved",
        reviewer_approved: bool = "reviewerApproved",
    }
}
record! {
    OrderRecord {
        paid: bool = "paid",
        payee: Id = "payee" as "Who is paid",
        compute: bool = "compute" as "It is for computing",
        max_amount: Amount = "maxAmount" as "At most so much" (sum "agent:asset"),
        expires_at_ms: u64 = "expiresAtMs" as "Ends" (time),
    }
}
record! {
    OrderAuthStatement {
        agent: Id = "agent",
        payee: Id = "payee" as "Who is paid",
        compute: bool = "compute" as "It is for computing",
        order_ref: Id = "orderRef" as "The name of the order",
        max_amount: Amount = "maxAmount" as "At most so much" (sum "agent:asset"),
        expires_at_ms: u64 = "expiresAtMs" as "Ends" (time),
    }
}
record! {
    Subtask {
        budget: Amount = "budget" as "What it is paid" (sum "agent:asset"),
        worker: Id = "worker",
        verifier: Id = "verifier",
        deadline_ms: u64 = "deadlineMs" (time),
    }
}
record! {
    SubtaskVerdict {
        agent: Id = "agent",
        subtask: u64 = "subtask",
        artifact_hash: Id = "artifactHash" as "What was delivered",
    }
}

record! {
    /// What one begins with, and so what its id stands for.
    Opening {
        agent: Id = "agent" as "The agent",
        asset: Id = "asset" as "The asset" (asset),
        owner: Id = "owner" as "The owner",
        amount: Amount = "amount" as "What it starts with" (sum "asset"),
        epoch_ms: u64 = "epochMs" as "How long a period is" (span),
        max_per_tx: Amount = "maxPerTx" as "At most so much at once" (sum "agent:asset"),
        verifiers: Vec<Id> = "verifiers" as "Who checks its tasks",
        governance: Option<GovernanceOpening> = "governance",
        longest_task_ms: u64 = "longestTaskMs" as "The longest time a task may take" (span),
        compute_providers: Vec<Id> = "computeProviders" as "Who may be paid for computing",
        max_epoch_drawdown: Amount = "maxEpochDrawdown" as "At most so much in each period" (sum "agent:asset"),
        min_runway_reserve: Amount = "minRunwayReserve" as "So much always stays" (sum "agent:asset"),
        max_compute_per_epoch: Amount = "maxComputePerEpoch" as "At most so much for computing in each period" (sum "agent:asset"),
    }
}
choice! { Wish {
    Fund = "fund" as "Count money that it was sent" { amount: Amount = "amount" as "How much" (sum "agent:asset") },
    Spend = "spend" as "Pay somebody" { to: Id = "payee" as "Who is paid", amount: Amount = "amount" as "How much" (sum "agent:asset") },
    RefillCompute = "refillCompute" as "Pay for computing" { amount: Amount = "amount" as "How much" (sum "agent:asset"), provider: Id = "provider" as "Who is paid" },
    PostSubtask = "postSubtask" as "Set money aside for a task" {
        budget: Amount = "budget" as "What the task is paid" (sum "agent:asset"),
        worker: Id = "worker" as "Who does it",
        number: u64 = "subtask" as "The number of the new task",
        verifier: Id = "verifier" as "Who checks it",
        deadline_ms: u64 = "deadlineMs" as "Until" (time)
    },
    SettleSubtask = "settleSubtask" as "Pay for a task that was done" { number: u64 = "subtask" as "The task" (row "task/"), artifact_hash: Id = "artifactHash" as "What was delivered" },
    ReclaimSubtask = "reclaimSubtask" as "Take money back from a task that is late" { number: u64 = "subtask" as "The task" (row "task/") },
    SetFrozen = "setFrozen" as "Freeze it or let it go on" { frozen: bool = "frozen" },
    Amend = "amend" as "Change its rules at once" { change: AmendmentChange = "change" },
    KillSwitch = "killSwitch" as "Take everything out" { to: Id = "payee" as "Who gets it" },
    Graduate = "graduate" as "Make it its own master, for good" { governance: GovernanceOpening = "governance" },
    GuardianPause = "guardianPause" as "Pause it" { duration_ms: u64 = "durationMs" as "For so long" (span) },
    GuardianUnpause = "guardianUnpause" as "End the pause" {},
    DistributeSurplus = "distributeSurplus" as "Share out a surplus" { amount: Amount = "amount" as "How much" (sum "agent:asset") },
    AuthorizeOrder = "authorizeOrder" as "Allow an order that is paid later" {
        payee: Id = "payee" as "Who is paid",
        compute: bool = "compute" as "It is for computing",
        order_ref: Id = "orderRef" as "The name of the order",
        max_amount: Amount = "maxAmount" as "At most so much" (sum "agent:asset"),
        expires_at_ms: u64 = "expiresAtMs" as "Ends" (time)
    },
    ExecuteOrder = "executeOrder" as "Pay an order that was allowed" { amount: Amount = "amount" as "How much" (sum "agent:asset"), order_ref: Id = "orderRef" as "The order" (row "order/") },
    PayOrder = "payOrder" as "Pay an order that the agent signed" {
        payee: Id = "payee" as "Who is paid",
        amount: Amount = "amount" as "How much" (sum "agent:asset"),
        compute: bool = "compute" as "It is for computing",
        order_ref: Id = "orderRef" as "The name of the order",
        max_amount: Amount = "maxAmount" as "At most so much" (sum "agent:asset"),
        expires_at_ms: u64 = "expiresAtMs" as "Ends" (time)
    },
    ProposeAmendment = "proposeAmendment" as "Propose other rules" { change: AmendmentChange = "change", proposal_id: u64 = "proposalId" as "The number of the proposal" },
    ApproveAmendment = "approveAmendment" as "Agree to a proposal" { proposal_id: u64 = "proposalId" as "The proposal" (row "amend/") },
    CancelAmendment = "cancelAmendment" as "Drop a proposal" { proposal_id: u64 = "proposalId" as "The proposal" (row "amend/") },
    EnactAmendment = "enactAmendment" as "Bring in a proposal" { proposal_id: u64 = "proposalId" as "The proposal" (row "amend/") },
    SetSuccessor = "setSuccessor" as "Name who takes over" { successor: Option<SuccessorPolicy> = "successor" },
    ActivateSuccessor = "activateSuccessor" as "Take over as the named successor" { code_hash: Option<Id> = "codeHash" as "The code that runs" },
    SyncIdentity = "syncIdentity" as "Take over the identity from its own ledger" {},
    SetLifecycle = "setLifecycle" as "Put it to sleep, wake it or retire it" { state: u64 = "state" as "Zero for active, then asleep, hibernating, retired" },
    WindDown = "windDown" as "Wind it down and pay out what is left" {},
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
    /// Counts `n` against the limits of this epoch: those for computing, or those for everything else.
    fn counts(&mut self, compute: bool, at_ms: u64, n: u128) -> Result<(), No> {
        let (limits, usage) = (self.constitution_values(), self.usage());
        let (held, promised) = (self.held.low(), self.encumbered.low());
        let next = if compute {
            check_compute_spend(&limits, &usage, held, promised, at_ms, n)
        } else {
            check_economic_spend(&limits, &usage, held, promised, at_ms, n)
        };
        self.apply_usage(next.ok_or(OVER_LIMIT)?);
        Ok(())
    }
    /// What pays `n` at once: it counts, and is gone.
    fn pays(&mut self, compute: bool, at_ms: u64, n: u128) -> Result<(), No> {
        self.counts(compute, at_ms, n)?;
        self.leaves(n)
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
            first_proposal: 0,
            paused_until_ms: 0,
            identity_anchor: None,
            amendment_delay_ms: 0,
        }
    }
    fn from_opening(o: GovernanceOpening, prior: &[Beneficiary]) -> Result<Self, No> {
        if o.guardian.is_some() && o.max_pause_ms == 0 {
            return Err(MALFORMED);
        }
        // Without an owner nobody else could say later who gets what is left
        if !settled(o.sovereign, o.wind_down_to.is_some()) {
            return Err(MALFORMED);
        }
        let beneficiaries = build_beneficiaries(&o.beneficiaries, prior)?;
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
            first_proposal: 0,
            paused_until_ms: 0,
            identity_anchor: o.identity_anchor,
            amendment_delay_ms: o.amendment_delay_ms,
        })
    }
    /// Whoever approves for it is another from now on, or may be: what was said before binds it no more (`powers::after`).
    fn turns(&mut self, turn: &Turn) {
        let ties = Ties { since: self.first_proposal, proposals: self.proposals, successor: self.successor.is_some() };
        let ties = after(ties, self.sovereign, turn);
        self.first_proposal = ties.since;
        if !ties.successor {
            self.successor = None;
        }
    }
}

fn build_beneficiaries(specs: &[BeneficiarySpec], prior: &[Beneficiary]) -> Result<Vec<Beneficiary>, No> {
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

/// Makes it another way, or refuses all of it. What was spent in this period stays spent, and what somebody was paid of their cap stays paid.
fn apply_change(s: &mut AgentState, g: &mut GovernanceState, change: AmendmentChange, at_ms: u64) -> Result<(), No> {
    if let Some(constitution) = change.constitution {
        if !constitution.fits() {
            return Err(MALFORMED);
        }
        let spent = amended(s.constitution.epoch_ms, constitution.epoch_ms, &s.usage(), at_ms);
        s.apply_usage(spent);
        s.constitution = constitution;
    }
    if let Some(providers) = change.compute_providers {
        if named_twice(&providers) {
            return Err(MALFORMED);
        }
        s.compute_providers = providers;
    }
    if let Some(verifiers) = change.verifiers {
        if named_twice(&verifiers) {
            return Err(MALFORMED);
        }
        s.verifiers = verifiers;
    }
    if let Some(beneficiaries) = change.beneficiaries {
        g.beneficiaries = build_beneficiaries(&beneficiaries, &g.beneficiaries)?;
    }
    if let Some(agent) = change.agent {
        s.agent = agent;
        g.turns(&Turn::Key);
    }
    if !matches!(change.reviewer, RoleChange::Keep {}) {
        g.turns(&Turn::Reviewer);
    }
    g.guardian = apply_role(g.guardian, &change.guardian);
    g.reviewer = apply_role(g.reviewer, &change.reviewer);
    g.caretaker = apply_role(g.caretaker, &change.caretaker);
    g.waker = apply_role(g.waker, &change.waker);
    g.wind_down_to = apply_role(g.wind_down_to, &change.wind_down_to);
    g.max_pause_ms = change.max_pause_ms.unwrap_or(g.max_pause_ms);
    g.amendment_delay_ms = change.amendment_delay_ms.unwrap_or(g.amendment_delay_ms);
    if let Some(anchor) = change.identity_anchor {
        g.identity_anchor = Some(anchor);
    }
    if (g.guardian.is_some() && g.max_pause_ms == 0) || !settled(g.sovereign, g.wind_down_to.is_some()) {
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

/// Who speaks for the entry, and for which part of it here. `powers` says what each part may do.
struct Cast<'a> {
    q: &'a Question,
    mine: &'a Mine,
    stand: Stand,
    parts: [(Role, Option<Id>); 7],
}
impl<'a> Cast<'a> {
    fn new(q: &'a Question, mine: &'a Mine, s: &AgentState, g: &GovernanceState) -> Self {
        let life = match g.lifecycle {
            LIFECYCLE_ACTIVE => Life::Active,
            LIFECYCLE_RETIRED => Life::Retired,
            _ => Life::Resting,
        };
        let stand = Stand { sovereign: g.sovereign, life, stopped: s.frozen || is_paused(g.paused_until_ms, q.at_ms) };
        let parts = [
            (Role::Owner, Some(s.owner)),
            (Role::Agent, Some(s.agent)),
            (Role::Guardian, g.guardian),
            (Role::Reviewer, g.reviewer),
            (Role::Caretaker, g.caretaker),
            (Role::Waker, g.waker),
            (Role::Successor, g.successor.as_ref().map(|next| next.key)),
        ];
        Self { q, mine, stand, parts }
    }
    /// What anybody may do, as far as nothing keeps everybody from it.
    fn open(&self, act: &Act) -> Result<(), No> {
        match barred(&self.stand, act) {
            None => Ok(()),
            Some(Bar::Sovereign) => Err(SOVEREIGN_LOCKED),
            Some(Bar::Retired) => Err(RETIRED),
            Some(Bar::Resting) => Err(INACTIVE),
            Some(Bar::Stopped) => Err(FROZEN),
            Some(Bar::Working) => Err(NOT_ALLOWED),
        }
    }
    /// Whether somebody speaks whose word is enough for it. `payee`: whom the order pays, if it is about one.
    fn said(&self, act: &Act, payee: Option<Id>, said: &mut Word) -> bool {
        let mut who = [None; 8];
        for (slot, (role, id)) in who.iter_mut().zip(&self.parts) {
            *slot = id.filter(|_| may(&self.stand, act, role));
        }
        who[7] = payee.filter(|_| may(&self.stand, act, &Role::Payee));
        any_speaks(self.q, self.mine, said, &who)
    }
    /// It is done, on the word of somebody who may. Who may not is told so first, unless nobody may any more.
    fn must(&self, act: &Act, said: &mut Word) -> Result<(), No> {
        if matches!(barred(&self.stand, act), Some(Bar::Sovereign | Bar::Retired)) {
            return self.open(act);
        }
        if !self.said(act, None, said) {
            return Err(NOT_ALLOWED);
        }
        self.open(act)
    }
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

/// What each beneficiary gets of `of`, up to its cap, and all of it together. It counts as paid.
fn share_out(beneficiaries: &mut [Beneficiary], of: u128) -> Result<(Vec<(Id, u128)>, u128), No> {
    let mut payouts = Vec::new();
    let mut total: u128 = 0;
    for b in beneficiaries {
        let raw = share_of(of, b.share_bps).ok_or(MALFORMED)?;
        let pay = b.cap.map_or(raw, |cap| raw.min(cap.low().saturating_sub(b.paid.low())));
        if pay > 0 {
            b.paid = Amount::from_u128(b.paid.low().checked_add(pay).ok_or(OVER_LIMIT)?);
            total = total.checked_add(pay).ok_or(OVER_LIMIT)?;
            payouts.push((b.who, pay));
        }
    }
    Ok((payouts, total))
}

fn load_proposal(state: &State, g: &GovernanceState, proposal_id: u64) -> Result<AmendmentProposal, No> {
    let ties = Ties { since: g.first_proposal, proposals: g.proposals, successor: g.successor.is_some() };
    if !counts(&ties, proposal_id) {
        return Err(NO_PROPOSAL);
    }
    state.get(&amend_key(proposal_id))?.ok_or(NO_PROPOSAL)
}

fn load_governance(state: &State) -> Result<GovernanceState, No> {
    Ok(state.get::<GovernanceState>(GOVERNANCE_KEY)?.unwrap_or_else(GovernanceState::default_owned))
}

contract::rows! { ROWS;
    AGENT_KEY = "agent": AgentState as "What it has and may",
    GOVERNANCE_KEY = "governance": GovernanceState as "Who decides what",
    task_key(u64) = "task/": Subtask as "A task",
    order_key(id) = "order/": OrderRecord as "An order",
    amend_key(u64) = "amend/": AmendmentProposal as "A proposal",
}
contract::program! { needs, begin, run, first: Opening, input: Wish, rows: ROWS, statements: { VERDICT_STATEMENT => SubtaskVerdict, ORDER_AUTH_STATEMENT => OrderAuthStatement } }
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    Needs::of(1200, first, input)
}
fn begin(first: Opening, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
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
    } = first;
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

fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let mut s = state.get::<AgentState>(AGENT_KEY)?.ok_or(MALFORMED)?;
    let mut g = load_governance(state)?;
    let mut said = yes();
    let cast = Cast::new(q, mine, &s, &g);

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
            cast.must(&Act::Work, &mut said)?;
            if amount == Amount::ZERO || !amount.is_u128() {
                return Err(MALFORMED);
            }
            let row = q.mine(&mine.me, &s.asset)?;
            s.pays(false, q.at_ms, amount.low())?;
            said.spends(row, amount.low(), To::Account { owner: to });
            state.set(AGENT_KEY, &s)?;
        }
        Wish::RefillCompute { amount, provider } => {
            cast.must(&Act::Work, &mut said)?;
            if !s.compute_providers.contains(&provider) {
                return Err(UNKNOWN_PROVIDER);
            }
            if amount == Amount::ZERO || !amount.is_u128() {
                return Err(MALFORMED);
            }
            let row = q.mine(&mine.me, &s.asset)?;
            s.pays(true, q.at_ms, amount.low())?;
            said.spends(row, amount.low(), To::Account { owner: provider });
            state.set(AGENT_KEY, &s)?;
        }
        Wish::PostSubtask { budget, worker, number, verifier, deadline_ms } => {
            cast.must(&Act::Work, &mut said)?;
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
            s.counts(false, q.at_ms, budget.low())?;
            let next_encumbered = s.encumbered.low().checked_add(budget.low()).ok_or(OVER_LIMIT)?;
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
            cast.must(&Act::Reclaim, &mut said)?;
            if q.at_ms < task.deadline_ms {
                return Err(NOT_EXPIRED);
            }
            let next_encumbered = s.encumbered.low().checked_sub(task.budget.low()).ok_or(MALFORMED)?;
            s.encumbered = Amount::from_u128(next_encumbered);
            state.drop(&key);
            state.set(AGENT_KEY, &s)?;
        }
        Wish::SetFrozen { frozen } => {
            cast.must(&Act::Freeze, &mut said)?;
            s.frozen = frozen;
            said.agrees = Agrees::Deal {};
            state.set(AGENT_KEY, &s)?;
        }
        Wish::Amend { change } => {
            cast.must(&Act::Amend, &mut said)?;
            apply_change(&mut s, &mut g, change, q.at_ms)?;
            said.agrees = Agrees::Deal {};
            state.set(AGENT_KEY, &s)?;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::KillSwitch { to } => {
            cast.must(&Act::Kill, &mut said)?;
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
            cast.must(&Act::Graduate, &mut said)?;
            if !governance.sovereign {
                return Err(MALFORMED);
            }
            let mut next_gov = GovernanceState::from_opening(governance, &g.beneficiaries)?;
            next_gov.proposals = g.proposals;
            next_gov.lifecycle = g.lifecycle;
            next_gov.successor = g.successor;
            next_gov.turns(&Turn::Graduated);
            // Clear owner freeze upon irrevocable graduation so no orphaned owner freeze can brick a sovereign agent.
            s.frozen = false;
            said.agrees = Agrees::Deal {};
            state.set(AGENT_KEY, &s)?;
            state.set(GOVERNANCE_KEY, &next_gov)?;
        }
        Wish::GuardianPause { duration_ms } => {
            cast.must(&Act::Pause, &mut said)?;
            let until = pause_until(q.at_ms, duration_ms, g.max_pause_ms).ok_or(OVER_LIMIT)?;
            g.paused_until_ms = until;
            said.agrees = Agrees::Deal {};
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::GuardianUnpause {} => {
            cast.open(&Act::Unpause)?;
            if !cast.said(&Act::Unpause, None, &mut said) {
                // Or the agent and its reviewer, both
                let reviewer = g.reviewer.ok_or(NOT_ALLOWED)?;
                if !q.can_speak(&s.agent, mine) || !q.can_speak(&reviewer, mine) {
                    return Err(NOT_ALLOWED);
                }
                q.speaks(&s.agent, mine, &mut said);
                q.speaks(&reviewer, mine, &mut said);
            }
            g.paused_until_ms = 0;
            said.agrees = Agrees::Deal {};
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::DistributeSurplus { amount } => {
            cast.must(&Act::Work, &mut said)?;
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
            let (payouts, total_paid) = share_out(&mut g.beneficiaries, amount.low())?;
            if total_paid == 0 {
                return Err(OVER_LIMIT);
            }
            for (to, pay) in payouts {
                said.pays_out(row, pay, To::Account { owner: to });
            }
            s.leaves(total_paid)?;
            state.set(AGENT_KEY, &s)?;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::AuthorizeOrder { payee, compute, order_ref, max_amount, expires_at_ms } => {
            cast.must(&Act::Work, &mut said)?;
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
            cast.open(&Act::Order)?;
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
            // Anybody may bring an order, and it is paid once only. So for less than it says only on the word of the agent or of whom it pays
            if amount != order.max_amount && !cast.said(&Act::PayLess, Some(order.payee), &mut said) {
                return Err(NOT_ALLOWED);
            }
            let row = q.mine(&mine.me, &s.asset)?;
            if order.compute && !s.compute_providers.contains(&order.payee) {
                return Err(UNKNOWN_PROVIDER);
            }
            s.pays(order.compute, q.at_ms, amount.low())?;
            order.paid = true;
            // Payee is locked by the agent's authorization: no operator can divert payment to itself.
            said.pays_out(row, amount.low(), To::Account { owner: order.payee });
            state.set(&key, &order)?;
            state.set(AGENT_KEY, &s)?;
        }
        Wish::PayOrder { payee, amount, compute, order_ref, max_amount, expires_at_ms } => {
            cast.open(&Act::Order)?;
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
            if amount != max_amount && !cast.said(&Act::PayLess, Some(payee), &mut said) {
                return Err(NOT_ALLOWED);
            }
            let row = q.mine(&mine.me, &s.asset)?;
            if compute && !s.compute_providers.contains(&payee) {
                return Err(UNKNOWN_PROVIDER);
            }
            s.pays(compute, q.at_ms, amount.low())?;
            said.pays_out(row, amount.low(), To::Account { owner: payee });
            state.set(&key, &OrderRecord { paid: true, payee, compute, max_amount, expires_at_ms })?;
            state.set(AGENT_KEY, &s)?;
        }
        Wish::ProposeAmendment { change, proposal_id } => {
            cast.open(&Act::Propose)?;
            if proposal_id != g.proposals {
                return Err(OUT_OF_TURN);
            }
            // What could never be carried out isn't proposed
            apply_change(&mut s.clone(), &mut g.clone(), change.clone(), q.at_ms)?;
            let holder_approved = cast.said(&Act::Approve, None, &mut said);
            let reviewer_approved = cast.said(&Act::Review, None, &mut said);
            // Others may propose, and it isn't approved by that
            if !holder_approved && !reviewer_approved && !cast.said(&Act::Propose, None, &mut said) {
                return Err(NOT_ALLOWED);
            }
            let ready_at_ms = if agreed(holder_approved, g.reviewer.is_some(), reviewer_approved) {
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
                    holder_approved,
                    reviewer_approved,
                },
            )?;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::ApproveAmendment { proposal_id } => {
            cast.open(&Act::Approve)?;
            let key = amend_key(proposal_id);
            let mut prop = load_proposal(state, &g, proposal_id)?;
            let by_holder = cast.said(&Act::Approve, None, &mut said);
            let by_reviewer = cast.said(&Act::Review, None, &mut said);
            if !by_holder && !by_reviewer {
                return Err(NOT_ALLOWED);
            }
            prop.holder_approved |= by_holder;
            prop.reviewer_approved |= by_reviewer;
            if prop.ready_at_ms.is_none() && agreed(prop.holder_approved, g.reviewer.is_some(), prop.reviewer_approved) {
                prop.ready_at_ms = Some(amendment_ready_at(q.at_ms, g.amendment_delay_ms).ok_or(OVER_LIMIT)?);
            }
            state.set(&key, &prop)?;
        }
        Wish::CancelAmendment { proposal_id } => {
            let key = amend_key(proposal_id);
            if !state.has(&key) {
                return Err(NO_PROPOSAL);
            }
            cast.must(&Act::Cancel, &mut said)?;
            state.drop(&key);
        }
        Wish::EnactAmendment { proposal_id } => {
            cast.open(&Act::Enact)?;
            let key = amend_key(proposal_id);
            let prop = load_proposal(state, &g, proposal_id)?;
            if !agreed(prop.holder_approved, g.reviewer.is_some(), prop.reviewer_approved) {
                return Err(APPROVAL_REQUIRED);
            }
            let ready_at = prop.ready_at_ms.ok_or(APPROVAL_REQUIRED)?;
            if !amendment_ready(ready_at, q.at_ms) {
                return Err(NOT_READY);
            }
            apply_change(&mut s, &mut g, prop.change, q.at_ms)?;
            state.drop(&key);
            state.set(AGENT_KEY, &s)?;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::SetSuccessor { successor } => {
            cast.must(&Act::Work, &mut said)?;
            g.successor = successor;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::ActivateSuccessor { code_hash } => {
            cast.must(&Act::Succeed, &mut said)?;
            let next = g.successor.clone().ok_or(NOT_ALLOWED)?;
            if q.at_ms < next.ready_at_ms {
                return Err(NOT_READY);
            }
            if next.code_hash != code_hash {
                return Err(NOT_ALLOWED);
            }
            s.agent = next.key;
            g.turns(&Turn::Key);
            state.set(AGENT_KEY, &s)?;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::SyncIdentity {} => {
            cast.open(&Act::Sync)?;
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
            g.turns(&Turn::Key);
            state.set(AGENT_KEY, &s)?;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::SetLifecycle { state: next_state } => {
            match next_state {
                LIFECYCLE_ASLEEP | LIFECYCLE_HIBERNATING => cast.must(&Act::Rest, &mut said)?,
                LIFECYCLE_ACTIVE => {
                    if g.lifecycle == LIFECYCLE_ACTIVE {
                        return Err(MALFORMED);
                    }
                    cast.must(&Act::Wake, &mut said)?;
                }
                LIFECYCLE_RETIRED => {
                    // Its owner ends it, or it does so itself
                    if cast.open(&Act::Dismiss).is_err() || !cast.said(&Act::Dismiss, None, &mut said) {
                        cast.must(&Act::Retire, &mut said)?;
                    }
                    s.frozen = true;
                    state.set(AGENT_KEY, &s)?;
                }
                _ => return Err(MALFORMED),
            }
            g.lifecycle = next_state;
            state.set(GOVERNANCE_KEY, &g)?;
        }
        Wish::WindDown {} => {
            cast.open(&Act::WindDown)?;
            let payout = kill_switch_payout(s.held.low(), s.encumbered.low());
            if payout > 0 {
                let row = q.mine(&mine.me, &s.asset)?;
                let (mut payouts, distributed) = share_out(&mut g.beneficiaries, payout)?;
                let remainder = payout.checked_sub(distributed).ok_or(MALFORMED)?;
                if remainder > 0 {
                    let dest = match rest_to(g.sovereign, g.wind_down_to.is_some()) {
                        Some(Role::Heir) => g.wind_down_to,
                        Some(Role::Owner) => Some(s.owner),
                        _ => None,
                    };
                    let dest = dest.ok_or(MALFORMED)?;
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
