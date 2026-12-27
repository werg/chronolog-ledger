//! The transition kernel. Chronolog orders facts, authenticates their authors and keeps finality; this
//! decides one ledger transition against the ledger's tables: whether it may be entered at all. What it moves is the money book's to say (`book.rs`), and escrow,
//! votes and every other feature are programs of things (`docs/specs/03`, `04`).
use crate::admission::{self, AdmissionPolicy};
use crate::ask;
use crate::deal::{self, Book};
use crate::findings::Home;
use crate::freezing;
use crate::ids::Id;
use crate::imports::{self, parse_tree_row, ShownEntryRow, ShownPart};
use crate::signed;
use crate::state::{require, Code, Fault, Host, Rule, State, Stop, Table, Topic, Writes};
use crate::topics::Named;
use crate::intent::{IntentBody, TransitionIntent};
use crate::types::{SignedStatement, StatementCore};
use crate::{
    cbor::encode,
    names,
    rows,
    size, work,
};
use alloc::{rc::Rc, vec::Vec};

/// Whom the rules ask beside the state and beside those whom the book asks.
pub trait Judges: Host {
    /// What another ledger's program, by the content hash of its module, says of a step it is asked about; none if it says nothing.
    fn verdict(&self, module: &Id, question: &[u8]) -> Rule<Option<Vec<u8>>>;
}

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
    /// What the rules it runs under are known by (`findings::rules_hash`).
    pub rules: &'a Id,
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
    /// The ledger where others check this one's steps, if any. Their size is bounded there.
    pub home: Option<&'a Home>,
    /// Optional enrolled checker policy for law-governed program admission (Spec 17 §5-6).
    pub admission: Option<&'a AdmissionPolicy>,
    /// What the entry counts (`work::count`).
    pub fuel: u64,
}

pub struct Accepted {
    pub tx_id: Id,
    pub writes: Writes,
}
/// The code of a transition that goes through.
pub const ACCEPTED: &str = "accepted";
pub enum Outcome {
    Accepted(Accepted),
    Refused { code: Code, stage: u8 },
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

/// Whether none of its lists is longer than it may be. What it does is looked at only then.
pub fn fits(b: &IntentBody) -> bool {
    signed::fits(&b.order()) && b.admissions.len() <= admission::MAX_ADMISSIONS && b.freezes.len() <= freezing::MAX_FREEZES && b.holders.len() <= rows::MAX_ROWS
}

/// Stage 1: the intent is well formed, for this ledger, and in its window.
pub fn syntax(state: &State, intent: &TransitionIntent, call: &Call) -> Rule<()> {
    let (b, order) = (&intent.body, intent.body.order());
    signed::is_for(&order, state)?;
    require(b.rules.is_none_or(|only| only == *call.rules), "intent:other_rules")?;
    signed::in_time(&order, call.effective_time_ms)?;
    // None are named for one that is too long, or that names more than fit
    require(call.named.uses.iter().len() > 0 && call.fuel <= call.max_fuel, "bounds:exceeded")?;
    require(imports::size(call.shown) <= b.shows as usize, "bounds:shown")?;
    signed::is_formed(&order, &intent.signatures)?;
    rows::check_shapes(&order)?;
    freezing::check_shapes(b)?;
    ask::check_shapes(&order)?;
    admission::check_shapes(&b.admissions)?;
    signed::has_say(&order, &call.named.tx_id)
}

/// What a ledger takes in as a program: a WebAssembly module, which shows what it can do once it is asked.
pub fn is_program(bytes: &[u8]) -> bool {
    bytes.starts_with(b"\0asm") && bytes.len() <= ask::MAX_PROGRAM_BYTES
}

/// The last check: what the transition says this ledger found itself. It comes after the programs, so that
/// nobody has every replica run a step that no thing asked about.
fn check_findings(state: &State, statements: &[(Id, &StatementCore)], call: &Call) -> Rule<()> {
    let said: Vec<&StatementCore> = statements.iter().map(|(_, core)| *core).filter(|core| signed::is_finding(core)).collect();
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
pub fn transition(state: &State, intent: &TransitionIntent, call: &Call, host: &impl Judges) -> Result<Outcome, Fault> {
    let mut stage = 1;
    match run(state, intent, call, host, &mut stage) {
        Ok(accepted) => Ok(Outcome::Accepted(accepted)),
        Err(Stop::Refused(code)) => Ok(Outcome::Refused { code, stage }),
        Err(Stop::Fault(fault)) => Err(fault),
    }
}
/// What a ledger whose steps others check takes at all: nothing that rests on a finding, since that couldn't be judged elsewhere without its evidence, and of its home only
/// rows of a thing's state that are there, since the home could look up nothing else later.
fn for_home(call: &Call) -> Rule<()> {
    let Some(home) = call.home else { return Ok(()) };
    require(call.findings.as_ref().is_none_or(|f| f.evidence.is_empty()), "finding:mismatch")?;
    let known = |row: &ShownEntryRow| row.value.is_some() && matches!(parse_tree_row(&home.domain_id, &row.path), Some((Topic::Account(_), Table::State, _)));
    require(call.shown.iter().filter(|p| home.matches(&p.of)).flat_map(|p| &p.rows).all(known), "import:not_checkable")
}
/// All of stage 1. The rows that were counted: from here on only these are read, so that the outcome rests on nothing but their values.
fn opens<'a>(state: &State<'a>, intent: &TransitionIntent, call: &Call<'a>) -> Rule<size::Counted<'a>> {
    let b = &intent.body;
    require(call.home.is_none() || work::brings(b, call.bytes) <= size::BOUND as u64, "bounds:exceeded")?;
    syntax(state, intent, call)?;
    let counted = size::count(state, b, call.named, call.home.map(|_| work::brings(b, call.bytes)))?;
    signed::is_new(&b.order(), &State { tables: &counted, ..*state })?;
    Ok(counted)
}
fn run(state: &State, intent: &TransitionIntent, call: &Call, host: &impl Judges, stage: &mut u8) -> Rule<Accepted> {
    let b = &intent.body;
    for_home(call)?;
    let tx_id = call.named.tx_id;
    let counted = opens(state, intent, call)?;
    let state = &State { tables: &counted, ..*state };

    *stage = 2;
    let found = call.findings.is_some() && call.home.is_none();
    let statements = signed::authenticate(&b.order(), &tx_id, &intent.signatures, call.author, call.statements, found, host)?;

    *stage = 3;
    let things = ask::things(state, &b.order(), &tx_id, &|ask| admission::may_answer(state, ask))?;
    let admitted = admission::check(state, call.admission, &b.admissions, &b.signers, &statements, call.effective_time_ms)?;
    for p in &b.programs {
        require(call.programs == Programs::Open, "program:closed")?;
        require(is_program(p), "program:invalid")?;
    }
    let book = Book::open(*state, b.order(), call.named, things, call.effective_time_ms)?;

    *stage = 4;
    let heard = book.ask(&|| b.plan_id(), call.shown, &statements, &|laws, program| admission::require_admitted(state, laws, program), host)?;

    *stage = 5;
    let deal = book.deal(heard)?;
    freezing::check(state, b, &book.lying, &deal.takes, rows::day(call.effective_time_ms))?;
    let frozen = freezing::settle(state, &book.definitions, &b.freezes, |id| book.stands_behind(&deal, id), call.effective_time_ms)?;
    let settled = book.settle(deal)?;
    check_findings(state, &statements, call)?;

    *stage = 6;
    let mut own = Writes::default();
    for (id, row) in frozen {
        own.rows.insert((Topic::Frozen(id), Table::Frozen, Vec::new()), row.map(|r| encode(&r)));
    }
    admission::write(&mut own, &admitted);
    let writes = deal::beside(book.write(settled)?, own)?;
    counted.covers(&writes)?;
    Ok(Accepted { tx_id, writes })
}
