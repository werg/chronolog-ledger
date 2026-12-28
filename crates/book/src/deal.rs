//! The money book (Spec 07 §8, Spec 03 §2.2): two-phase `admit` (before contracts) and `settle` (after contracts).
//!
//! `admit` writes nothing: it validates form, domain, time, `once`, signatures, statements, definitions, rows,
//! take signers, and `brings`, then prepares `Question` (`all`) and per-contract `Mine` (`each`).
//! `settle` hears contracts' words, strikes the deal, computes supplies/balances/marks, reports
//! `BookToRules { left, freezes }` upward to `rules`, and produces `Writes` for book-owned topics only.
use crate::accounts::{self, Touched};
use crate::ask::{
    self, thing_of, Agrees, Keep, Mine, Question, Word, ShownAsk, ShownDefinition, ShownRead, ShownRow, ShownStatement, ShownTake,
};
use crate::cbor::{decode, encode};
use crate::ids::{can_freeze, lane_row_id, row_id, Amount, Id};
use crate::imports::{self, ShownPart};
use crate::rows::{self, Dealt, Go, Row, Source, To, Want};
use crate::signed;
use crate::state::{refuse, require, Add, Balance, Code, Fault, Host, OrRefuse, Rule, State, Stop, Table, Topic, Writes};
use crate::supply::{self, check_descriptor, Definitions, Supply};
use crate::topics::{Uses, MAX_NAMED};
use crate::types::{
    BookConfig, BookInput, BookToRules, CheckFreeze, Deal, LeftHolder, Mark, Marked, NeedsBelow, ProgramChange, RulesToBook,
    SupplyRecord, TopicUse, FREEZE_NOT_ALLOWED, FREEZE_NOT_FREEZABLE, FREEZE_OK, FREEZE_UNKNOWN_RESOURCE, FREEZE_WRONG_KIND,
};
use crate::work;
use alloc::{collections::{BTreeMap, BTreeSet}, format, rc::Rc, string::String, vec::Vec};

pub const ACCEPTED: &str = "accepted";

/// Refusal codes from stages 1–3 that a later state or time may still make good.
const TRANSIENT: [&str; 6] = [
    "bounds:not_yet",
    "once:too_far",
    "row:absent",
    "supply:unknown_resource",
    "supply:wrong_asset",
    "supply:wrong_kind",
];

/// Whether a refusal at `stage` (1..=5) is permanent (`lasts: true`).
pub fn lasts(code: &str, stage: u8) -> bool {
    stage <= 3 && !TRANSIENT.contains(&code)
}

/// Stage name for Chronolog's `judged.stage`.
pub fn stage_name(stage: u8) -> &'static str {
    match stage {
        1 => "syntax",
        2 => "auth",
        3 => "open",
        4 => "asks",
        5 => "deal",
        6 => "done",
        _ => "syntax",
    }
}

/// Refusal with stage number.
pub struct Refusal {
    pub code: Code,
    pub stage: u8,
}

/// Output of `book` Phase 1 (`admit`): messages for contracts below (`all`, `each` sorted by topic UTF-8 bytes).
pub struct AdmittedBook {
    pub tx_id: Id,
    pub all: Option<Vec<u8>>,
    pub each: Vec<(String, Vec<u8>)>,
}

/// Output of `book` Phase 2 (`settle`): state writes, upward `BookToRules`, and any validated program `changes`.
pub struct SettledBook {
    pub tx_id: Id,
    pub writes: Writes,
    pub up: BookToRules,
    pub changes: Vec<ProgramChange>,
}

/// What a book step needs from its caller.
pub struct BookCall<'a> {
    pub at_ms: u64,
    /// Who wrote the entry, by the word of the log.
    pub author: Option<&'a Id>,
    pub config: &'a BookConfig,
    pub input_bytes: usize,
    pub rules: &'a RulesToBook,
}

impl<'a> BookCall<'a> {
    /// Whose signature on the entry counts for the deal. Those who check a ledger from elsewhere don't see its entries, so there everybody signs the deal itself.
    fn said_by(&self) -> Option<&'a Id> {
        self.author.filter(|_| !self.config.checkable)
    }
}

/// What a deal comes to, from the rows and nothing else of the state. Who takes how much of which row is `book_strike`'s to say, which is proved.
pub fn strike(effective_time_ms: u64, rows: &[Row], wants: &[Want], takes: &[Go]) -> Rule<Dealt> {
    rows::deal(effective_time_ms, rows, wants, takes)
}

/// The most keys that Chronolog has ready for an entry.
const MAX_LOOKED_AT: usize = 64;

/// Check that a `Deal` + `BookInput` meets static bounds before `admit`.
pub fn check_bounds(input: &BookInput, input_bytes: usize, config: &BookConfig) -> Option<(Id, Uses, u64)> {
    let deal = &input.deal;
    if !signed::fits(deal) || deal.asks.len() != input.things.len() {
        return None;
    }
    let tx_id = deal.tx_id(&input.told());
    let uses = Uses::of_input(input, &tx_id);
    let (topics, total) = (uses.count(), work::total_book_fuel(input, input_bytes));
    let fits = topics <= MAX_NAMED && work::looked_at(input).len() <= MAX_LOOKED_AT && total <= config.max_fuel && work::can_be_told(deal, input_bytes) && (!config.checkable || work::can_be_shown(topics, total, input_bytes));
    fits.then_some((tx_id, uses, total))
}
/// What this book itself needs besides fuel: its topics, and whose keys. None: it takes no such deal.
pub fn needs(input: &BookInput, input_bytes: usize, config: &BookConfig) -> Option<(Id, NeedsBelow)> {
    let (tx_id, uses, _) = check_bounds(input, input_bytes, config).filter(|_| crate::ask::asks_once(&input.deal))?;
    let signers: BTreeSet<Id> = input.deal.signers.iter().chain(input.statements.iter().flat_map(|s| &s.core.signers)).copied().collect();
    Some((tx_id, NeedsBelow { uses: uses.told().collect(), signers: signers.into_iter().collect() }))
}
/// The same with all that the contracts it asks need, summed up as Chronolog's runner does it. The rules that name this book know it by this, so that an entry doesn't have to say it.
pub fn needs_in_all(input: &BookInput, input_bytes: usize, config: &BookConfig) -> Option<NeedsBelow> {
    let (tx_id, NeedsBelow { mut uses, mut signers }) = needs(input, input_bytes, config)?;
    // What is asked comes after all that the book uses itself
    let after = 1 + uses.iter().map(|u| u.turn).max().unwrap_or(0);
    for (i, (ask, below)) in input.deal.asks.iter().zip(&input.things).enumerate() {
        let name = Topic::Thing(thing_of(ask, &tx_id, i)).name();
        let mut add = |name: Rc<str>, how: &str, turn: u64| match uses.iter_mut().find(|u| u.name == name) {
            Some(known) => (known.how, known.turn) = (if *known.how == *how { how } else { "write" }.into(), known.turn.max(turn)),
            None => uses.push(TopicUse { name, how: how.into(), turn }),
        };
        // Its own row
        add(name.as_str().into(), if ask.thing.is_none() { "write" } else { "read" }, after);
        for TopicUse { name: own, how, turn } in &below.uses {
            add(if own.is_empty() { name.as_str().into() } else { format!("{name}/{own}").into() }, how, after + turn);
        }
        signers.extend(&below.signers);
    }
    signers.sort();
    signers.dedup();
    Some(NeedsBelow { uses, signers })
}

/// Phase 1 (`admit`): verify everything possible before running any contract. Writes NOTHING.
pub fn admit(
    state: State<'_>,
    input: &BookInput,
    call: &BookCall<'_>,
    shown: &[ShownPart],
    host: &impl Host,
) -> Result<Result<AdmittedBook, Refusal>, Fault> {
    let mut stage = 1u8;
    match admit_inner(state, input, call, shown, host, &mut stage) {
        Ok(admitted) => Ok(Ok(admitted)),
        Err(Stop::Refused(code)) => Ok(Err(Refusal { code, stage })),
        Err(Stop::Fault(fault)) => Err(fault),
    }
}

fn admit_inner(
    state: State<'_>,
    input: &BookInput,
    call: &BookCall<'_>,
    shown: &[ShownPart],
    host: &impl Host,
    stage: &mut u8,
) -> Rule<AdmittedBook> {
    let deal = &input.deal;
    let (tx_id, ..) = check_bounds(input, call.input_bytes, call.config).or_refuse("bounds:exceeded")?;

    signed::is_for(deal, &state)?;
    signed::in_time(deal, call.at_ms)?;
    require(imports::size(shown) <= deal.shows as usize, "bounds:shown")?;
    signed::is_formed(deal, &call.rules.signatures)?;
    rows::check_shapes(deal)?;
    ask::check_shapes(deal)?;
    signed::has_say(deal, &tx_id)?;
    let brings = ask::resolve_brings(deal, &input.brings)?;
    signed::is_new(deal, &state)?;

    *stage = 2;
    let statements = signed::authenticate(deal, &tx_id, &call.rules.signatures, call.said_by(), &input.statements, host)?;

    *stage = 3;
    let definitions = open_definitions(&state, deal, &tx_id)?;
    let takes = rows::takes(deal, &tx_id);
    let lying = rows::load(&state, &definitions, deal, &takes)?;
    check_take_signers(deal, &definitions, &takes)?;

    if deal.asks.is_empty() {
        return Ok(AdmittedBook { tx_id, all: None, each: Vec::new() });
    }

    let all = Question {
        tx: tx_id,
        log: deal.log_id,
        asks: deal
            .asks
            .iter()
            .enumerate()
            .map(|(i, a)| ShownAsk { input: a.input.clone(), thing: ask::thing_of(a, &tx_id, i), program: a.program })
            .collect(),
        at_ms: call.at_ms,
        plan: deal.plan_id(&input.told()),
        rows: lying.iter().map(ShownRow::of).collect(),
        takes: takes.iter().map(ShownTake::of).collect(),
        wants: deal.wants.clone(),
        domain: deal.domain_id.clone(),
        defined: definitions
            .brought()
            .iter()
            .map(|(id, d)| ShownDefinition { id: *id, definition: (**d).clone() })
            .collect(),
        statements: statements.into_iter().map(|(id, core)| ShownStatement { id, core: core.clone() }).collect(),
    };

    let mut each = Vec::with_capacity(deal.asks.len());
    for (i, (a, bring)) in deal.asks.iter().zip(brings).enumerate() {
        let me = ask::thing_of(a, &tx_id, i);
        let mut reads = Vec::with_capacity(a.reads.len());
        for key in &a.reads {
            let value = state.thing_row(&key.at, &key.key)?;
            reads.push(ShownRead { at: key.at, key: key.key.clone(), value });
        }
        let mine = Mine {
            me,
            reads,
            begins: a.thing.is_none(),
            brings: bring,
            signers: a.for_signers.clone().unwrap_or_else(|| deal.signers.clone()),
        };
        each.push((Topic::Thing(me).name(), encode(&mine)));
    }
    each.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));

    Ok(AdmittedBook { tx_id, all: Some(encode(&all)), each })
}

/// Phase 2 (`settle`): hear contract answers, strike the deal, compute supplies/balances/marks, and report upward to `rules`.
/// Signatures were already verified in `admit`.
pub fn settle(
    state: State<'_>,
    input: &BookInput,
    call: &BookCall<'_>,
    below: &[(String, Option<Vec<u8>>)],
) -> Result<Result<SettledBook, Refusal>, Fault> {
    let mut stage = 4u8;
    match settle_inner(state, input, call, below, &mut stage) {
        Ok(settled) => Ok(Ok(settled)),
        Err(Stop::Refused(code)) => Ok(Err(Refusal { code, stage })),
        Err(Stop::Fault(fault)) => Err(fault),
    }
}

fn settle_inner(
    state: State<'_>,
    input: &BookInput,
    call: &BookCall<'_>,
    below: &[(String, Option<Vec<u8>>)],
    stage: &mut u8,
) -> Rule<SettledBook> {
    let deal = &input.deal;
    let tx_id = deal.tx_id(&input.told());
    let uses = Uses::of_input(input, &tx_id);
    let definitions = Definitions::new(&deal.definitions, state);
    let takes = rows::takes(deal, &tx_id);
    let lying = rows::load(&state, &definitions, deal, &takes)?;

    // Decode each contract's `Word` from `below` (matched by topic name `thing/<hex>`).
    let by_topic: BTreeMap<&str, Option<&[u8]>> = below.iter().map(|(t, up)| (t.as_str(), up.as_deref())).collect();
    let mut words = Vec::with_capacity(deal.asks.len());
    for (i, a) in deal.asks.iter().enumerate() {
        let me = ask::thing_of(a, &tx_id, i);
        let topic = Topic::Thing(me).name();
        let bytes = by_topic.get(topic.as_str()).and_then(|o| *o).or_refuse("ask:no_answer")?;
        let word: Word = decode(bytes).or_refuse("ask:no_answer")?;
        words.push(word);
    }

    let heard = ask::hear(deal, &tx_id, words, &lying, &uses, &definitions)?;
    // Signed, or a thing that agrees to the whole deal
    let decides = |id: &Id| deal.signed_by(id) || heard.agrees.iter().any(|(who, a)| who == id && *a == Agrees::Deal {});
    require(decides(&deal.once.at), "once:not_by_its_account")?;
    // To be asked is not to agree: a thing is the issuer of a new asset only where it decides
    for (_, d) in definitions.brought() {
        require(decides(&d.issuer), "resource:issuer_unsigned")?;
    }

    *stage = 5;
    let all_takes: Vec<Go> = takes.into_iter().chain(heard.takes).collect();
    let all_wants: Vec<Want> = deal.wants.iter().cloned().chain(heard.wants).collect();
    let dealt = strike(call.at_ms, &lying, &all_wants, &all_takes)?;
    check_keeps(deal, &heard.keeps, &dealt.left, &lying, &all_takes)?;

    let supplies = supply::settle(&state, &definitions, &all_takes)?;
    let accounts = accounts::touched(&state, &uses, &lying, &all_takes)?;
    let balances = accounts.iter().map(Touched::left).collect::<Rule<Vec<_>>>()?;

    let left = compute_left_holders(deal, &lying, &all_takes, rows::day(call.at_ms));
    let freezes = check_freezes(&definitions, &call.rules.check_freezes, &decides)?;
    let changes = validate_changes(input, &call.rules.changes)?;

    let writes = build_writes(
        &state,
        deal,
        &tx_id,
        call.at_ms,
        &definitions,
        &lying,
        &all_takes,
        dealt,
        &supplies,
        &accounts,
        &balances,
    )?;

    Ok(SettledBook { tx_id, writes, up: BookToRules { left, freezes: freezes.into() }, changes })
}

fn open_definitions<'a>(state: &State<'a>, deal: &'a Deal, tx_id: &Id) -> Rule<Definitions<'a>> {
    let asked = |id: &Id| deal.asks.iter().enumerate().any(|(i, a)| ask::thing_of(a, tx_id, i) == *id);
    let definitions = Definitions::new(&deal.definitions, *state);
    for (i, (id, d)) in definitions.brought().iter().enumerate() {
        require(d.origin_log_id == deal.log_id && d.origin_domain_id == deal.domain_id, "resource:invalid_descriptor")?;
        check_descriptor(d)?;
        require(deal.signed_by(&d.issuer) || asked(&d.issuer), "resource:issuer_unsigned")?;
        let twice = definitions.brought()[..i].iter().any(|(x, _)| x == id);
        require(!state.has(Topic::Asset(*id), Table::Definitions, &[])? && !twice, "resource:already_defined")?;
    }
    Ok(definitions)
}

fn check_take_signers(deal: &Deal, definitions: &Definitions, takes: &[Go]) -> Rule<()> {
    for t in takes {
        match &t.mints {
            Some(of) => definitions.may_mint(of, &t.by, |id| deal.signed_by(id))?,
            None => require(deal.signed_by(&t.by), "row:not_signed")?,
        }
    }
    Ok(())
}

/// What each keeps is there once all is through: what was there, less what was taken, with what arrived.
fn check_keeps(deal: &Deal, keeps: &[(Id, Keep)], left: &[u128], lying: &[Row], all_takes: &[Go]) -> Rule<()> {
    for (me, keep) in keeps {
        let is_it = |r: &Source| matches!(r, Source::Balance { owner, resource_id } if owner == me && *resource_id == keep.of);
        let before = deal.rows.iter().position(is_it).and_then(|i| left.get(i));
        let arrives = |t: &&Go| t.to == To::One(*me) && t.laid.is_none() && lying.get(t.row).is_some_and(|r| r.what == keep.of);
        // More than there can be of anything is enough for whatever is asked
        let after = all_takes.iter().filter(arrives).fold(*before.or_refuse("ask:beyond")?, |sum, t| sum.saturating_add(t.n));
        require(after >= keep.amount.low() && keep.amount.is_u128(), "deal:not_kept")?;
    }
    Ok(())
}

/// Every freezable `(owner, asset)` whose non-bound row had anything leave or attach terms (Spec 03 §2.2).
fn compute_left_holders(deal: &Deal, lying: &[Row], all_takes: &[Go], today: u64) -> Vec<LeftHolder> {
    let mut out: Vec<LeftHolder> = Vec::new();
    for (i, (source, row)) in deal.rows.iter().zip(lying).enumerate() {
        if source.supply().is_some() || !can_freeze(&row.what) || row.is_bound(today) {
            continue;
        }
        let stays = |t: &Go| t.to == To::One(row.owner) && t.laid.is_none();
        if !all_takes.iter().filter(|t| t.row == i).all(stays) {
            let h = LeftHolder { owner: row.owner, asset: row.what };
            if !out.contains(&h) {
                out.push(h);
            }
        }
    }
    out
}

/// Evaluate `rules`'s freeze authorization requests against `book`'s asset definitions and deal decision-makers.
fn check_freezes(definitions: &Definitions, reqs: &[CheckFreeze], decides: &impl Fn(&Id) -> bool) -> Rule<Vec<u8>> {
    let mut out = Vec::with_capacity(reqs.len());
    for req in reqs {
        let of = Supply { resource_id: req.resource_id, unit: req.unit };
        let verdict = match supply::check(definitions, &of) {
            Err(Stop::Refused(code)) if code == "supply:unknown_resource" => FREEZE_UNKNOWN_RESOURCE,
            Err(Stop::Refused(_)) => FREEZE_WRONG_KIND,
            Err(Stop::Fault(f)) => return Err(Stop::Fault(f)),
            Ok(d) => match d.freezer {
                None => FREEZE_NOT_FREEZABLE,
                Some(freezer) if decides(&freezer) => FREEZE_OK,
                Some(_) => FREEZE_NOT_ALLOWED,
            },
        };
        out.push(verdict);
    }
    Ok(out)
}

/// Only pass through program changes whose target `thing/<id>` was declared in `BookInput.changes`.
fn validate_changes(input: &BookInput, changes: &[ProgramChange]) -> Rule<Vec<ProgramChange>> {
    if changes.is_empty() {
        return Ok(Vec::new());
    }
    for c in changes {
        let topic = match c {
            ProgramChange::Next { topic, .. } | ProgramChange::Notice { topic, .. } | ProgramChange::Stays { topic } => topic.as_ref(),
        };
        let Some(Topic::Thing(id)) = Topic::read(topic) else {
            return refuse("program:invalid_change");
        };
        require(input.changes.contains(&id), "program:invalid_change")?;
    }
    Ok(changes.to_vec())
}

#[allow(clippy::too_many_arguments)]
fn build_writes(
    state: &State,
    deal: &Deal,
    tx_id: &Id,
    at_ms: u64,
    definitions: &Definitions,
    lying: &[Row],
    all_takes: &[Go],
    dealt: Dealt,
    supplies: &[(Id, SupplyRecord)],
    accounts: &[Touched],
    balances: &[Option<Amount>],
) -> Rule<Writes> {
    let Dealt { left, advanced, rows: landed } = dealt;
    let mut writes = Writes::default();
    for (a, bal) in accounts.iter().zip(balances) {
        let topic = Topic::Account(a.owner);
        match bal {
            Some(amount) => {
                writes.rows.insert((topic, Table::Balances, a.resource_id.to_vec()), Balance { amount: *amount }.row());
            }
            None => writes.adds.entry(topic).or_default().push(Add::Money(a.resource_id, a.paid_in)),
        }
    }
    for (((source, r), left), adv) in deal.rows.iter().zip(lying).zip(&left).zip(&advanced) {
        if let (Source::Row { id }, Some(row)) = (source, r.lying_drawn(*left, adv.then_some(at_ms))) {
            writes.rows.insert((Topic::Row(*id), Table::Rows, Vec::new()), (*left > 0).then(|| encode(&row)));
        }
    }
    let mut lay = |id: Id, r: &Row, n: u128| {
        if let Some(row) = r.lying(n) {
            writes.adds.entry(Topic::Row(id)).or_default().push(Add::Row(Table::Rows, Vec::new(), encode(&row)));
        }
    };
    for (t, r) in all_takes.iter().zip(&landed) {
        match t.laid.as_ref().map(|laid| (laid.lanes, laid.terms.per)) {
            Some((Some(k), per)) => rows::lane_amounts(r.n, per, k).into_iter().for_each(|(lane, n)| lay(lane_row_id(tx_id, t.place, lane), r, n)),
            Some((None, _)) => lay(row_id(tx_id, t.place), r, r.n),
            None => {}
        }
    }
    for (id, d) in definitions.brought() {
        writes.put(Topic::Asset(*id), Table::Definitions, &[], &**d);
    }
    for (id, s) in supplies {
        writes.put(Topic::Supply(*id), Table::Supply, &[], s);
    }
    for of in all_takes.iter().filter_map(|t| t.mints) {
        if let Some(unit) = &of.unit {
            writes.mark(state, Topic::Supply(of.resource_id), &Mark::Unit { unit: *unit }, &Marked { tx_id: *tx_id })?;
        }
    }
    let (topic, mark) = deal.once.mark();
    writes.mark(state, topic, &mark, &Marked { tx_id: *tx_id })?;
    Ok(writes)
}
