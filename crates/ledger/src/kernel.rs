//! The transition kernel. Chronolog orders facts, authenticates their authors and keeps finality; this
//! decides one ledger transition against the ledger's tables. It knows rows and things and nothing else: escrow, votes and every
//! other feature are programs of things (`docs/specs/03`, `04`).
use crate::accounts;
use crate::admission::{self, AdmissionPolicy};
use crate::ask::{self, Question, ShownAsk, ShownDefinition, ShownRow, ShownStatement, ShownTake};
use crate::fees::{self, FeeSchedule, WorkUsage};
use crate::findings::FINDING;
use crate::ids::{lane_row_id, row_id, signed_payload, Amount, Id, Signature};
use crate::imports::{self, ShownPart};
use crate::state::{require, Add, Balance, Code, Fault, Host, Rule, State, Stop, Table, Topic, Writes};
use crate::supply::{self, check_descriptor, strictly_sorted, Definitions};
use crate::topics::Named;
use crate::types::{IntentBody, Mark, Marked, Once, SignedStatement, StatementCore, TransitionIntent, ONCE_PERIOD};
use crate::{
    cbor::encode,
    names,
    rows::{self, Go, Source},
    size, work,
};
use alloc::{rc::Rc, vec::Vec};

pub const MAX_SIGNERS: usize = 16;
pub const MAX_STATEMENTS: usize = 16;
pub const MAX_DEFINITIONS: usize = 8;
pub const MAX_PROGRAMS: usize = 4;
pub const MAX_PAYLOAD_BYTES: usize = 4096;

names! {
    /// Whether transitions may add programs, or the ledger runs only those of its genesis.
    Programs { Open = "open", Genesis = "genesis", }
}
/// Checks what a transition says this ledger found itself, on the evidence it carries.
pub struct Findings<'a> {
    pub evidence: &'a [Rc<[u8]>],
    pub holds: &'a dyn Fn(&[u8], &[u8], &State) -> Rule<bool>,
}
pub struct Call<'a> {
    /// The one time that counts: whatever begins or runs out is compared with it, inclusively, and with no other. Whoever runs the rules says which it is,
    /// and it never goes back from one entry to the next (Spec 11 §2). It is never a field of the transaction, or an old date would bring back
    /// what has run out.
    pub effective_time_ms: u64,
    /// Who signed the entry, by the host's word like every other signature. None if nobody's counts for what the entry carries.
    pub author: Option<&'a Id>,
    pub programs: Programs,
    pub max_fuel: u64,
    /// The statements the fact carries, in the order the intent names them.
    pub statements: &'a [SignedStatement],
    /// What Chronolog checked of other logs for this fact (`docs/SHOWN.md`).
    pub shown: &'a [ShownPart],
    /// None stands without it.
    pub findings: Option<Findings<'a>>,
    /// What follows from the transaction and its evidence.
    pub named: &'a Named,
    /// How many bytes the fact brings beside evidence and what it shows: the intent and the statements.
    pub bytes: usize,
    /// Whether this ledger's steps can be shown to others, so that their size is bounded.
    pub checkable: bool,
    /// Optional enrolled checker policy for law-governed program admission (Spec 17 §5-6).
    pub admission: Option<&'a AdmissionPolicy>,
    /// Optional in-kernel fee schedule (`Config.fees`).
    pub fees: Option<&'a FeeSchedule>,
}

pub struct Accepted {
    pub tx_id: Id,
    pub fuel: u64,
    pub writes: Writes,
}
pub enum Outcome {
    Accepted(Accepted),
    Refused { code: Code, stage: u8, fuel: u64 },
}

/// What a later state or a later time may still make good, of all that is refused before the programs are asked.
const CHANGES: [&str; 13] = [
    "admit:not_admitted",
    "admit:uncommitted",
    "ask:absent",
    "ask:other_laws",
    "ask:other_program",
    "bounds:not_checkable",
    "bounds:not_yet",
    "once:too_far",
    "program:not_admitted",
    "program:not_convicted",
    "row:absent",
    "supply:unknown_resource",
    "supply:wrong_asset",
];
/// Whether a refusal is for good: whatever this ledger takes in after it, and however late it is, the same entry is refused by the same rules
/// (`refused_for_good` in Lean). What the programs say and what lies in the rows may change.
pub fn lasts(code: &str, stage: u8) -> bool {
    stage <= 3 && !CHANGES.contains(&code)
}

/// Stage 1: the intent is well formed, for this ledger, and in its window.
pub fn syntax(state: &State, intent: &TransitionIntent, call: &Call, count: u64) -> Rule<()> {
    let b = &intent.body;
    require(b.log_id == *state.log_id && &*b.domain_id == state.domain_id, "intent:wrong_domain")?;
    require(b.valid_from_ms.is_none_or(|n| call.effective_time_ms >= n), "bounds:not_yet")?;
    require(b.valid_until_ms.is_none_or(|n| call.effective_time_ms <= n), "bounds:over")?;
    check_once(b, call.effective_time_ms)?;
    let fits = b.signers.len() <= MAX_SIGNERS
        && b.statements.len() <= MAX_STATEMENTS
        && b.definitions.len() <= MAX_DEFINITIONS
        && b.programs.len() <= MAX_PROGRAMS
        && b.rows.len() <= rows::MAX_ROWS
        && b.takes.len() <= rows::MAX_TAKES
        && b.wants.len() <= rows::MAX_WANTS
        && call.named.uses.iter().len() > 0
        && count <= call.max_fuel;
    require(fits, "bounds:exceeded")?;
    require(imports::size(call.shown) <= b.shows as usize, "bounds:shown")?;
    let formed = strictly_sorted(&b.signers)
        && b.signers.len() == intent.signatures.len()
        && !b.statements.iter().enumerate().any(|(i, x)| b.statements[..i].contains(x));
    require(formed, "intent:malformed_inputs")?;
    rows::check_shapes(b)?;
    ask::check_shapes(b)?;
    admission::check_shapes(&b.admissions)?;
    // It takes from nobody's balance and leaves its mark with nobody who has no say in it. So no account waits for what can never go through
    let says = |id: &Id| b.signers.contains(id) || b.asks.iter().enumerate().any(|(i, x)| ask::thing_of(x, &call.named.tx_id, i) == *id);
    let owned = |r: &Source| !matches!(r, Source::Balance { owner, .. } if !says(owner));
    require(says(&b.once.at) && b.rows.iter().all(owned), "intent:no_say")
}
/// How long it can be tried follows from the id of what it carries out, for whoever signs that again takes over the whole id.
fn check_once(b: &IntentBody, now_ms: u64) -> Rule<()> {
    let Some(until) = b.once.until() else { return Ok(()) };
    let ends = u64::from(until) * 60_000;
    require(b.valid_until_ms.is_some_and(|n| n <= ends), "once:window")?;
    require(u64::from(until) <= now_ms / 60_000 + u64::from(ONCE_PERIOD), "once:too_far")
}
/// Still stage 1: it was not carried out before, whoever signed it then and whatever statements it relied on. What consumes nothing could otherwise be
/// repeated: a payment, a mint, or something that approvals let anyone carry out.
fn is_new(state: &State, once: &Once) -> Rule<()> {
    let (topic, mark) = once.mark();
    require(state.marked(topic, &mark)?.is_none(), "once:done")
}

fn is_finding(core: &StatementCore) -> bool {
    core.type_id == FINDING
}
/// Stage 2: every signature the transition relies on, its own and those of the statements it names.
fn authenticate<'a>(intent: &TransitionIntent, tx: &Id, call: &Call<'a>, host: &impl Host) -> Rule<Vec<(Id, &'a StatementCore)>> {
    let b = &intent.body;
    let check = |who: &Id, message: &Id, signature: &Signature| require(host.verify(who, message, signature)?, "auth:invalid_signature");
    let payload = signed_payload(&b.log_id, &b.domain_id, tx);
    for (who, signature) in b.signers.iter().zip(&intent.signatures) {
        match signature {
            Some(_) if call.author == Some(who) => return Err(Stop::Refused("auth:signed_twice".into())),
            Some(signature) => check(who, &payload, signature)?,
            None => require(call.author == Some(who), "auth:not_signed")?,
        }
    }
    require(call.statements.len() == b.statements.len(), "statement:mismatch")?;
    let mut statements = Vec::with_capacity(call.statements.len());
    for (digest, SignedStatement { core, signatures }) in b.statements.iter().zip(call.statements) {
        require(core.digest() == *digest, "statement:mismatch")?;
        require(core.log_id == b.log_id && core.domain_id == b.domain_id, "statement:wrong_domain")?;
        // Someone signs every statement but a finding, which nobody does: whatever a contract reads as one, the last stage has checked
        let signed = if is_finding(core) { core.signers.is_empty() && call.findings.is_some() } else { !core.signers.is_empty() };
        let formed = signed
            && core.signers.len() <= MAX_SIGNERS
            && strictly_sorted(&core.signers)
            && core.signers.len() == signatures.len()
            && core.payload.len() <= MAX_PAYLOAD_BYTES;
        require(formed, "statement:malformed")?;
        for (who, signature) in core.signers.iter().zip(signatures) {
            check(who, digest, signature)?;
        }
        statements.push((*digest, core));
    }
    Ok(statements)
}

/// What a ledger takes in as a program: a WebAssembly module, which shows what it can do once it is asked.
pub fn is_program(bytes: &[u8]) -> bool {
    bytes.starts_with(b"\0asm") && bytes.len() <= ask::MAX_PROGRAM_BYTES
}

/// The last check: what the transition says this ledger found itself. It comes after the programs, so that
/// nobody has every replica run a step that no thing asked about.
fn check_findings(state: &State, statements: &[(Id, &StatementCore)], call: &Call) -> Rule<()> {
    let said: Vec<&StatementCore> = statements.iter().map(|(_, core)| *core).filter(|core| is_finding(core)).collect();
    let evidence = call.findings.as_ref().map_or(&[][..], |f| f.evidence);
    require(said.len() == evidence.len(), "finding:mismatch")?;
    for (core, evidence) in said.iter().zip(evidence) {
        let holds = match &call.findings {
            Some(f) => (f.holds)(&core.payload, evidence, state)?,
            None => false,
        };
        require(holds, "finding:not_found")?;
    }
    Ok(())
}

/// Decide one transition. A fault is no refusal: nothing was decided.
pub fn transition(state: &State, intent: &TransitionIntent, call: &Call, host: &impl Host) -> Result<Outcome, Fault> {
    let evidence = call.findings.as_ref().map_or(&[][..], |f| f.evidence);
    let (mut stage, fuel) = (1, work::count(&intent.body, call.bytes, evidence));
    match run(state, intent, call, host, &mut stage, fuel) {
        Ok(accepted) => Ok(Outcome::Accepted(accepted)),
        Err(Stop::Refused(code)) => Ok(Outcome::Refused { code, stage, fuel }),
        Err(Stop::Fault(fault)) => Err(fault),
    }
}
fn run(state: &State, intent: &TransitionIntent, call: &Call, host: &impl Host, stage: &mut u8, fuel: u64) -> Rule<Accepted> {
    let b = &intent.body;
    require(!call.checkable || work::brings(b, call.bytes) <= size::BOUND as u64, "bounds:exceeded")?;
    syntax(state, intent, call, fuel)?;
    let Named { tx_id, programs: brought, uses, .. } = call.named;
    let tx_id = *tx_id;
    // From here on only rows that were counted are read. So the outcome rests on nothing but the values of these rows
    let counted = size::count(state, b, call.named, call.checkable.then(|| work::brings(b, call.bytes)), call.fees)?;
    let state = &State { tables: &counted, ..*state };
    is_new(state, &b.once)?;

    *stage = 2;
    let statements = authenticate(intent, &tx_id, call, host)?;

    *stage = 3;
    let signs = |id: &Id| b.signers.contains(id);
    let things = ask::things(state, b, &tx_id)?;
    let admitted = admission::check(state, call.admission, &b.admissions, &b.signers, &statements, call.effective_time_ms)?;
    let asked = |id: &Id| things.iter().any(|t| t.id == *id);
    for p in &b.programs {
        require(call.programs == Programs::Open, "program:closed")?;
        require(is_program(p), "program:invalid")?;
    }
    let definitions = Definitions::new(&b.definitions, *state);
    for (i, (id, d)) in definitions.brought().iter().enumerate() {
        require(d.origin_log_id == b.log_id && d.origin_domain_id == b.domain_id, "resource:invalid_descriptor")?;
        check_descriptor(d)?;
        require(signs(&d.issuer) || asked(&d.issuer), "resource:issuer_unsigned")?;
        let twice = definitions.brought()[..i].iter().any(|(x, _)| x == id);
        require(!state.has(Topic::Asset(*id), Table::Definitions, &[])? && !twice, "resource:already_defined")?;
    }
    let takes = rows::takes(b, &tx_id);
    let lying = rows::load(state, &definitions, b, &takes)?;
    // Everybody in whose name something is taken said so
    for t in &takes {
        match &t.mints {
            Some(of) => definitions.may_mint(of, &t.by, signs)?,
            None => require(signs(&t.by), "row:not_signed")?,
        }
    }

    *stage = 4;
    let mut heard = ask::Heard::default();
    if !things.is_empty() {
        let all = Question {
            me: tx_id,
            tx: tx_id,
            log: b.log_id,
            asks: things.iter().map(|t| ShownAsk { input: t.ask.input.clone(), thing: t.id, program: t.ask.program }).collect(),
            at_ms: call.effective_time_ms,
            plan: b.plan_id(),
            rows: lying.iter().map(ShownRow::of).collect(),
            shown: call.shown.to_vec(),
            state: Vec::new(),
            takes: takes.iter().map(ShownTake::of).collect(),
            wants: b.wants.clone(),
            domain: b.domain_id.clone(),
            defined: definitions.brought().iter().map(|(id, d)| ShownDefinition { id: *id, definition: (**d).clone() }).collect(),
            signers: b.signers.clone(),
            statements: statements.iter().map(|(id, core)| ShownStatement { id: *id, core: (*core).clone() }).collect(),
        };
        // What the transition brings, then what the ledger has
        let program = |id: &Id| match brought.iter().zip(&b.programs).find(|(x, _)| *x == id) {
            Some((_, p)) => Ok(Some(p.clone())),
            None => state.program(id),
        };
        let answers = ask::put(&things, &all, &program, host)?;
        heard = ask::hear(state, b, &things, answers, &lying, uses, &definitions, brought)?;
    }
    // Nobody can use up what somebody else may want to carry out
    let takes_it = things.iter().zip(&heard.said).any(|(t, said)| t.id == b.once.at && said.once);
    require(signs(&b.once.at) || takes_it, "once:not_by_its_account")?;

    *stage = 5;
    // What the signers said and what the things answered is one deal
    let said: Vec<Go> = takes.into_iter().chain(heard.takes).collect();
    let wants: Vec<rows::Want> = b.wants.iter().cloned().chain(heard.wants).collect();
    let rows::Dealt { left, advanced, rows: landed } = rows::deal(call.effective_time_ms, &lying, &wants, &said)?;
    let supplies = supply::settle(state, &definitions, &said)?;
    let accounts = accounts::touched(state, uses, &lying, &said)?;
    let balances = accounts.iter().map(|a| a.left()).collect::<Rule<Vec<_>>>()?;
    check_findings(state, &statements, call)?;
    let fee_settled = fees::settle(state, uses, call.fees, &b.once.at, call.effective_time_ms, fuel, &accounts, &balances, &supplies)?;

    *stage = 6;
    let mut writes = Writes::default();
    for (id, p) in brought.iter().zip(&b.programs) {
        writes.adds.entry(Topic::Program(*id)).or_default().push(Add::Row(Table::Programs, Vec::new(), p.to_vec()));
    }
    for (a, left) in accounts.iter().zip(balances) {
        let topic = Topic::Account(a.owner);
        match left {
            Some(amount) => {
                writes.rows.insert((topic, Table::Balances, a.resource_id.to_vec()), Balance { amount }.row());
            }
            // What arrives where nothing was looked at is added
            None => writes.adds.entry(topic).or_default().push(Add::Money(a.resource_id, a.paid_in)),
        }
    }
    for (((source, r), left), adv) in b.rows.iter().zip(&lying).zip(&left).zip(&advanced) {
        if let (Source::Row { id }, Some(row)) = (source, r.lying_drawn(*left, adv.then_some(call.effective_time_ms))) {
            writes.rows.insert((Topic::Row(*id), Table::Rows, Vec::new()), (*left > 0).then(|| encode(&row)));
        }
    }
    for (t, r) in said.iter().zip(&landed) {
        if let Some(orig) = &t.laid {
            match orig.lanes {
                Some(k) => {
                    for (lane, amt) in rows::lane_amounts(r.n, orig.terms.per, k) {
                        if let Some(row) = r.lying(amt) {
                            writes
                                .adds
                                .entry(Topic::Row(lane_row_id(&tx_id, t.place, lane)))
                                .or_default()
                                .push(Add::Row(Table::Rows, Vec::new(), encode(&row)));
                        }
                    }
                }
                None => {
                    if let Some(row) = r.lying(r.n) {
                        writes.adds.entry(Topic::Row(row_id(&tx_id, t.place))).or_default().push(Add::Row(Table::Rows, Vec::new(), encode(&row)));
                    }
                }
            }
        }
    }
    for (id, d) in definitions.brought() {
        writes.put(Topic::Asset(*id), Table::Definitions, &[], &**d);
    }
    for (id, s) in &supplies {
        writes.put(Topic::Supply(*id), Table::Supply, &[], s);
    }
    for of in said.iter().filter_map(|t| t.mints) {
        if let Some(unit) = &of.unit {
            writes.mark(state, Topic::Supply(of.resource_id), &Mark::Unit { unit: *unit }, &Marked { tx_id })?;
        }
    }
    let (topic, mark) = b.once.mark();
    writes.mark(state, topic, &mark, &Marked { tx_id })?;
    admission::write(&mut writes, &admitted);
    for (t, said) in things.iter().zip(&heard.said) {
        let mut set = |key: &[u8], value: Option<Vec<u8>>| writes.rows.insert((Topic::Account(t.id), Table::State, key.to_vec()), value);
        // Under no key: which program it has (32 bytes), plus optional laws hash (64 bytes)
        if said.over {
            set(&[], None);
        } else if let Some(program) = said.becomes.or(t.ask.thing.is_none().then_some(t.ask.program)) {
            let mut header = program.to_vec();
            if let Some(laws) = &t.ask.laws {
                header.extend_from_slice(laws);
            }
            set(&[], Some(header));
        }
        for put in &said.state {
            if let Some(key) = t.ask.reads.get(put.at as usize) {
                set(&key.key, put.value.as_ref().map(|v| v.to_vec()));
            }
        }
    }
    if let Some(fs) = fee_settled {
        writes.rows.insert(
            (Topic::Account(fs.payer), Table::Work, Vec::new()),
            Some(WorkUsage { bucket: fs.bucket, used: fs.work_after }.row()),
        );
        if fs.fee > 0 {
            if let Some(bal) = fs.payer_balance_after {
                writes.rows.insert(
                    (Topic::Account(fs.payer), Table::Balances, fs.asset.to_vec()),
                    Balance { amount: bal }.row(),
                );
            }
            if let Some(collector) = fs.collector {
                if collector != fs.payer {
                    if let Some(bal) = fs.collector_balance_after {
                        writes.rows.insert(
                            (Topic::Account(collector), Table::Balances, fs.asset.to_vec()),
                            Balance { amount: bal }.row(),
                        );
                    } else {
                        writes
                            .adds
                            .entry(Topic::Account(collector))
                            .or_default()
                            .push(Add::Money(fs.asset, Amount::from_u128(fs.fee)));
                    }
                }
            }
            if let Some(sr) = &fs.supply_after {
                writes.put(Topic::Supply(fs.asset), Table::Supply, &[], sr);
            }
        }
    }
    counted.covers(&writes)?;
    Ok(Accepted { tx_id, fuel, writes })
}
