//! The money book (Spec 07 §8, Spec 03 §2.2): two-phase `admit` (before contracts) and `settle` (after contracts).
//!
//! `admit` writes nothing: it validates form, domain, time, `once`, signatures, statements, definitions, gives,
//! that whoever gives has said so, and `brings`, then prepares `Question` (`all`) and per-contract `Mine` (`each`).
//! `settle` hears contracts' words, strikes the deal, computes supplies/balances/marks, reports
//! `BookToRules { left, freezes }` upward to `rules`, and produces `Writes` for book-owned topics only.
use crate::accounts::{self, Touched};
use crate::ask::{
    self, Agrees, Keep, Mine, Question, Word, ShownAsk, ShownDefinition, ShownRead, ShownStatement,
};
use crate::cbor::{decode, encode};
use crate::gives::{self, Give, Held, Source, To, Want};
use crate::ids::{asset_principal, can_freeze, Amount, Id};
use crate::imports::{self, ShownPart};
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
const TRANSIENT: [&str; 5] = [
    "bounds:not_yet",
    "once:too_far",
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

/// Output of `book` Phase 1 (`admit`): messages for contracts below (`all`, `each` sorted by topic UTF-8 bytes),
/// plus `tx_id` forwarded via `note` so `settle` skips redundant Deal CBOR re-encoding and SHA-256.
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

/// The most keys that Chronolog has ready for an entry.
const MAX_LOOKED_AT: usize = 64;
/// Maximum encoded `Word` answer size accepted from a contract (64 KiB, matching Lean `putQuestion`).
const MAX_ANSWER_BYTES: usize = 64 * 1024;

/// Check that a `Deal` + `BookInput` meets static bounds before `admit`.
/// Does not hash `Deal` (`tx_id`) so `bound` avoids redundant CBOR re-encoding and SHA-256.
pub fn check_bounds(input: &BookInput, input_bytes: usize, config: &BookConfig) -> Option<(Uses, u64)> {
    let deal = &input.deal;
    // The runner reads no longer list of uses
    if !signed::fits(deal) || deal.asks.len() != input.needs.len() || input.needs.iter().any(|n| n.uses.len() > MAX_NAMED) {
        return None;
    }
    let uses = Uses::of_input(input);
    let (topics, total) = (uses.count(), work::total_book_fuel(input, input_bytes));
    let fits = topics <= MAX_NAMED && work::looked_at(input).len() <= MAX_LOOKED_AT && total <= config.max_fuel && work::can_be_told(deal, input_bytes) && (!config.checkable || work::can_be_shown(topics, total, input_bytes));
    fits.then_some((uses, total))
}
/// What this book itself needs besides fuel: its topics, and whose keys. None: it takes no such deal.
pub fn needs(input: &BookInput, input_bytes: usize, config: &BookConfig) -> Option<NeedsBelow> {
    let (uses, _) = check_bounds(input, input_bytes, config).filter(|_| crate::ask::asks_once(&input.deal))?;
    let signers: BTreeSet<Id> = input.deal.signers.iter().chain(input.statements.iter().flat_map(|s| &s.core.signers)).copied().collect();
    Some(NeedsBelow { uses: uses.told().collect(), signers: signers.into_iter().collect() })
}
/// The same with all that the contracts it asks need, summed up as Chronolog's runner does it. The rules that name this book know it by this, so that an entry doesn't have to say it.
pub fn needs_in_all(input: &BookInput, input_bytes: usize, config: &BookConfig) -> Option<NeedsBelow> {
    let NeedsBelow { mut uses, mut signers } = needs(input, input_bytes, config)?;
    // What is asked comes after all that the book uses itself
    let after = 1 + uses.iter().map(|u| u.turn).max().unwrap_or(0);
    for (ask, below) in input.deal.asks.iter().zip(&input.needs) {
        let name = Topic::State(ask.at).name();
        let mut add = |name: Rc<str>, how: &str, turn: u64| match uses.iter_mut().find(|u| u.name == name) {
            Some(known) => (known.how, known.turn) = (if *known.how == *how { how } else { "write" }.into(), known.turn.max(turn)),
            None => uses.push(TopicUse { name, how: how.into(), turn }),
        };
        // Its own row
        add(name.as_str().into(), if ask.first.is_some() { "write" } else { "read" }, after);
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
    check_bounds(input, call.input_bytes, call.config).or_refuse("bounds:exceeded")?;

    signed::is_for(deal, &state)?;
    signed::in_time(deal, call.at_ms)?;
    require(imports::size(shown) <= deal.shows as usize, "bounds:shown")?;
    signed::is_formed(deal, &call.rules.signatures)?;
    gives::check_shapes(deal)?;
    ask::check_shapes(deal)?;
    signed::has_say(deal)?;
    let brings = ask::resolve_brings(deal, &input.brings)?;
    signed::is_new(deal, &state)?;

    *stage = 2;
    let tx_id = deal.tx_id(&input.told());
    let statements = signed::authenticate(deal, &tx_id, &call.rules.signatures, call.said_by(), &input.statements, host)?;

    *stage = 3;
    let definitions = open_definitions(&state, deal)?;
    gives::check_sources(&definitions, deal)?;
    check_givers(deal, &definitions)?;

    if deal.asks.is_empty() {
        return Ok(AdmittedBook { tx_id, all: None, each: Vec::new() });
    }

    let all = Question {
        tx: tx_id,
        log: deal.log_id,
        asks: deal
            .asks
            .iter()
            .map(|a| ShownAsk { at: a.at, first: a.first.clone(), input: a.input.clone(), program: a.program })
            .collect(),
        at_ms: call.at_ms,
        plan: deal.plan_id(&input.told()),
        from: deal.from.clone(),
        gives: deal.gives.clone(),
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
    for (a, bring) in deal.asks.iter().zip(brings) {
        let me = a.at;
        let mut reads = Vec::with_capacity(a.reads.len());
        for key in &a.reads {
            let value = state.state_row_of(&key.at, &key.key)?;
            reads.push(ShownRead { at: key.at, key: key.key.clone(), value });
        }
        let mine = Mine {
            me,
            reads,
            brings: bring,
            signers: a.for_signers.clone().unwrap_or_else(|| deal.signers.clone()),
        };
        each.push((Topic::State(me).name(), encode(&mine)));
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
    settle_with_tx_id(state, input, call, below, None)
}

/// Phase 2 (`settle`) reusing `tx_id` forwarded from `admit` via `note`.
pub fn settle_with_tx_id(
    state: State<'_>,
    input: &BookInput,
    call: &BookCall<'_>,
    below: &[(String, Option<Vec<u8>>)],
    admitted_tx_id: Option<Id>,
) -> Result<Result<SettledBook, Refusal>, Fault> {
    let mut stage = 4u8;
    match settle_inner(state, input, call, below, admitted_tx_id, &mut stage) {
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
    admitted_tx_id: Option<Id>,
    stage: &mut u8,
) -> Rule<SettledBook> {
    let deal = &input.deal;
    let tx_id = admitted_tx_id.unwrap_or_else(|| deal.tx_id(&input.told()));
    let definitions = Definitions::new(&deal.definitions, state);
    let held = gives::load(&state, &definitions, deal)?;

    let heard = if deal.asks.is_empty() {
        ask::Heard::default()
    } else {
        let uses = Uses::of_input(input);
        let by_topic: BTreeMap<&str, Option<&[u8]>> = below.iter().map(|(t, up)| (t.as_str(), up.as_deref())).collect();
        let mut words = Vec::with_capacity(deal.asks.len());
        for a in &deal.asks {
            let topic = Topic::State(a.at).name();
            let bytes = by_topic.get(topic.as_str()).and_then(|o| *o).or_refuse("ask:no_answer")?;
            require(bytes.len() <= MAX_ANSWER_BYTES, "ask:no_answer")?;
            let word: Word = decode(bytes).or_refuse("ask:no_answer")?;
            words.push(word);
        }
        ask::hear(deal, words, &held, &uses, &definitions)?
    };
    // Signed, or an account that agrees to the whole deal
    let decides = |id: &Id| deal.signed_by(id) || heard.agrees.iter().any(|(who, a)| who == id && *a == Agrees::Deal {});
    require(decides(&deal.once.at), "once:not_by_its_account")?;
    // To be asked is not to agree: an account is the issuer of a new asset only where it decides
    for (_, d) in definitions.brought() {
        require(decides(&d.issuer), "resource:issuer_unsigned")?;
    }

    *stage = 5;
    let combined_gives: Vec<Give>;
    let all_gives: &[Give] = if heard.gives.is_empty() {
        &deal.gives
    } else {
        combined_gives = deal.gives.iter().cloned().chain(heard.gives).collect();
        &combined_gives
    };
    let combined_wants: Vec<Want>;
    let all_wants: &[Want] = if heard.wants.is_empty() {
        &deal.wants
    } else {
        combined_wants = deal.wants.iter().cloned().chain(heard.wants).collect();
        &combined_wants
    };
    let left = gives::strike(&held, all_wants, all_gives)?;
    if !heard.keeps.is_empty() {
        check_keeps(deal, &heard.keeps, &left, &held, all_gives)?;
    }

    let supplies = supply::settle(&state, &definitions, &deal.from, all_gives)?;
    // Topic::Account(owner) is Write iff it is `once.at` or an account source in `deal.from` (otherwise Add).
    let is_written = |owner: &Id| {
        *owner == deal.once.at || deal.from.iter().any(|s| matches!(s, Source::Account { owner: o, .. } if o == owner))
    };
    let accounts = accounts::touched(&state, is_written, &deal.from, &held, all_gives)?;
    let balances = accounts.iter().map(Touched::left).collect::<Rule<Vec<_>>>()?;

    let left = compute_left_holders(deal, &held, all_gives);
    let freezes = check_freezes(&definitions, &call.rules.check_freezes, &decides)?;
    let changes = validate_changes(input, &call.rules.changes)?;

    let writes = build_writes(&state, deal, &tx_id, &definitions, all_gives, &supplies, &accounts, &balances)?;

    Ok(SettledBook { tx_id, writes, up: BookToRules { left, freezes: freezes.into() }, changes })
}

fn open_definitions<'a>(state: &State<'a>, deal: &'a Deal) -> Rule<Definitions<'a>> {
    let asked = |id: &Id| deal.asks.iter().any(|a| a.at == *id);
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

/// Each give of the signers' is out of an account that signs, or made by an issuer that does.
fn check_givers(deal: &Deal, definitions: &Definitions) -> Rule<()> {
    for g in &deal.gives {
        let source = deal.from.get(g.from as usize).or_refuse("deal:malformed")?;
        match source {
            Source::Supply { resource_id, unit } => {
                let of = Supply { resource_id: *resource_id, unit: *unit };
                definitions.may_mint(&of, &asset_principal(&of.resource_id), |id| deal.signed_by(id))?
            }
            Source::Account { owner, .. } => require(deal.signed_by(owner), "word:not_signed")?,
        }
    }
    Ok(())
}

/// What each keeps is there once all is through: what was there, less what was given, with what arrived.
fn check_keeps(deal: &Deal, keeps: &[(Id, Keep)], left: &[u128], held: &[Held], gives: &[Give]) -> Rule<()> {
    for (me, keep) in keeps {
        let is_it = |r: &Source| matches!(r, Source::Account { owner, resource_id } if owner == me && *resource_id == keep.of);
        let before = deal.from.iter().position(is_it).and_then(|i| left.get(i));
        let arrives = |g: &&Give| g.to == To::Account { owner: *me } && held.get(g.from as usize).is_some_and(|h| h.what == keep.of);
        // More than there can be of anything is enough for whatever is asked
        let after = gives.iter().filter(arrives).fold(*before.or_refuse("ask:beyond")?, |sum, g| sum.saturating_add(g.amount.low()));
        require(after >= keep.amount.low() && keep.amount.is_u128(), "deal:not_kept")?;
    }
    Ok(())
}

/// Each account and freezable asset in it from which something went to somebody else, each once (Spec 03 §2.2).
fn compute_left_holders(deal: &Deal, held: &[Held], gives: &[Give]) -> Vec<LeftHolder> {
    let mut out: Vec<LeftHolder> = Vec::new();
    for (i, (source, lot)) in deal.from.iter().zip(held).enumerate() {
        if source.supply().is_some() || !can_freeze(&lot.what) {
            continue;
        }
        let elsewhere = |g: &Give| g.from as usize == i && g.to != To::Account { owner: lot.owner };
        if gives.iter().any(elsewhere) {
            out.push(LeftHolder { at: lot.owner, of: lot.what });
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

/// Only pass through program changes whose target `state/<id>` was declared in `BookInput.changes`.
fn validate_changes(input: &BookInput, changes: &[ProgramChange]) -> Rule<Vec<ProgramChange>> {
    if changes.is_empty() {
        return Ok(Vec::new());
    }
    for c in changes {
        let topic = match c {
            ProgramChange::Next { topic, .. } | ProgramChange::Notice { topic, .. } | ProgramChange::Stays { topic } => topic.as_ref(),
        };
        let Some(Topic::State(id)) = Topic::read(topic) else {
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
    definitions: &Definitions,
    gives: &[Give],
    supplies: &[(Id, SupplyRecord)],
    accounts: &[Touched],
    balances: &[Option<Amount>],
) -> Rule<Writes> {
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
    for (id, d) in definitions.brought() {
        writes.put(Topic::Asset(*id), Table::Definitions, &[], &**d);
    }
    for (id, s) in supplies {
        writes.put(Topic::Supply(*id), Table::Supply, &[], s);
    }
    for of in gives.iter().filter_map(|g| deal.from.get(g.from as usize)?.supply()) {
        if let Some(unit) = &of.unit {
            writes.mark(state, Topic::Supply(of.resource_id), &Mark::Unit { unit: *unit }, &Marked { tx_id: *tx_id })?;
        }
    }
    let (topic, mark) = deal.once.mark();
    writes.mark(state, topic, &mark, &Marked { tx_id: *tx_id })?;
    Ok(writes)
}
