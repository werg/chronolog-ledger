//! Things and their programs (Spec 04). A thing is an account whose word is its program's. An entry asks it, the program answers with what it lets go,
//! what it must get and how its state changes, and the kernel carries out all answers at once or none.
//!
//! These are the words that the kernel and a program share, so whoever writes one in Rust uses this very file (`crates/contract`).
use crate::admission;
use crate::cbor::{decode, encode, place};
use crate::ids::{asset_principal, laws_id, thing_id, Amount, DomainId, Id};
use crate::imports::ShownPart;
use crate::rows::{fixed, standing_ok, Go, Goes, Laid, Row, Source, Terms, To, Want, MAX_TAKES, MAX_WANTS};
use crate::state::{refuse, require, Fault, Host, Module, OrRefuse, Rule, State, Stop, Topic};
use crate::supply::{strictly_sorted, Definitions, Supply};
use crate::topics::{How, Uses};
use crate::types::{Definition, IntentBody, StatementCore};
use crate::{choice, record};
use alloc::{collections::BTreeMap, format, rc::Rc, vec::Vec};

/// How many things an entry may ask, each once.
pub const MAX_ASKS: usize = 16;
/// How many rows all asks of an entry may name together, so that nothing which is refused by its form names more topics than a host takes.
pub const MAX_ASKED_ROWS: usize = 64;
/// The same for one ask, of each kind.
pub const MAX_OF_ASK: usize = 16;
pub const MAX_INPUT_BYTES: usize = 16 * 1024;
pub const MAX_KEY_BYTES: usize = 64;
pub const MAX_VALUE_BYTES: usize = 4096;
pub const MAX_PROGRAM_BYTES: usize = 256 * 1024;
pub const MAX_ANSWER_BYTES: usize = 128 * 1024;

record! {
    /// A row of a thing's state. `at`: whose. None: its own.
    StateKey { at: Option<Id> = "at", key: Rc<[u8]> = "key", }
}
record! {
    /// An account that the answer may pay in this asset. None: the thing itself.
    Pays { of: Id = "of", to: Option<Id> = "to", }
}
record! {
    /// Per-asset spend ceiling for an ask (Spec 18 §6).
    GivesCap { of: Id = "of", max: Amount = "max", }
}
record! {
    /// `program`: what the thing has, which was convicted. `rest`: the hash of the laws without their way out, so that the bytes show which one they name.
    Instead { rest: Id = "rest", program: Id = "program", }
}
record! { Ask {
    /// Optional law bundle hash governing this thing; requires `admitted/<hash(laws, program)>` (Spec 17 §5).
    laws: Option<Id> = "laws",
    /// How many rows its answer may lay.
    lays: u32 = "lays",
    pays: Vec<Pays> = "pays",
    /// What is wanted of it, in its program's own words.
    input: Rc<[u8]> = "input",
    /// The rows of state that it is shown, and of which it may write its own.
    reads: Vec<StateKey> = "reads",
    /// None: a new one begins here.
    thing: Option<Id> = "thing",
    /// The most work it may take, all of which is paid for.
    units: u32 = "units",
    /// The thing's own program was convicted, and the way out that its laws name (`program`) answers for it, in this ask alone (Spec 17 §6).
    instead: Option<Instead> = "instead",
    /// The one its asker has agreed to.
    program: Id = "program",
    /// Optional per-asset spend ceiling (Spec 18 §6): when present, this ask's program may move at most `cap.max` of each listed asset and zero of any unlisted asset.
    max_gives: Option<Vec<GivesCap>> = "maxGives",
    /// The laws that it may go over to here, if its answer says so. They stand in the entry since its bytes show which admissions are looked at (Spec 17 §8).
    next_laws: Option<Id> = "nextLaws",
    /// Optional signer scope (Spec 18 §6): when present, only these signers (strictly sorted subset of `body.signers`) are shown in `Question.signers` to this ask.
    for_signers: Option<Vec<Id>> = "forSigners",
} }

impl Ask {
    /// The program that the thing has, whichever answers.
    pub fn own_program(&self) -> Id {
        self.instead.as_ref().map_or(self.program, |own| own.program)
    }
}

record! { ShownRow { laid: Option<Laid> = "laid", owner: Id = "owner", amount: Amount = "amount", resource_id: Id = "resourceId", } }
record! {
    /// What a signer lets go.
    ShownTake { by: Id = "by", to: Goes = "to", row: u32 = "row", laid: Option<Laid> = "laid", amount: Amount = "amount", }
}
record! {
    /// A row of state that the ask named, with what stands there. Whoever asks chooses which these are, so a program has to go by the name.
    ShownState { at: Option<Id> = "at", key: Rc<[u8]> = "key", value: Option<Rc<[u8]>> = "value", }
}
record! { ShownStatement { id: Id = "id", core: StatementCore = "core", } }
record! { ShownAsk { input: Rc<[u8]> = "input", thing: Id = "thing", program: Id = "program", } }
record! { ShownDefinition { id: Id = "id", definition: Definition = "definition", } }
record! {
    /// All that a program is told. It is the same for every thing that is asked, but for `me` and `state`.
    Question {
        me: Id = "me",
        tx: Id = "tx",
        log: Id = "log",
        asks: Vec<ShownAsk> = "asks",
        at_ms: u64 = "atMs",
        plan: Id = "plan",
        rows: Vec<ShownRow> = "rows",
        /// What the entry showed of other logs, already checked by Chronolog (`docs/SHOWN.md`).
        shown: Vec<ShownPart> = "shown",
        /// The rows of state it asked for, in that order.
        state: Vec<ShownState> = "state",
        takes: Vec<ShownTake> = "takes",
        wants: Vec<Want> = "wants",
        domain: DomainId = "domain",
        defined: Vec<ShownDefinition> = "defined",
        signers: Vec<Id> = "signers",
        statements: Vec<ShownStatement> = "statements",
    }
}

record! {
    /// So much of a row goes to somebody, by the thing's word.
    Gives { to: Goes = "to", row: u32 = "row", laid: Option<Laid> = "laid", amount: Amount = "amount", }
}
record! {
    /// What the thing must get from others in all.
    Gets { of: Id = "of", form: Option<Terms> = "form", amount: Amount = "amount", }
}
record! {
    /// A row of its state by the place among those it asked for, and what stands there from now on.
    Puts { at: u32 = "at", value: Option<Rc<[u8]>> = "value", }
}
choice! { Answer {
    /// The number is the program's own.
    No = "no" { number: u32 = "number" },
    Yes = "yes" {
        /// The laws it is under from now on, which the ask has to name.
        laws: Option<Id> = "laws",
        /// The mark of what this entry carries out may lie with it (Spec 14 §3). Whoever may do anything at all with a thing could otherwise use up an id
        /// that somebody can guess, such as a bill's number.
        once: bool = "once",
        /// It is no thing any more.
        over: bool = "over",
        state: Vec<Puts> = "state",
        takes: Vec<Gives> = "takes",
        wants: Vec<Gets> = "wants",
        /// The program it has from now on, which the entry brings.
        becomes: Option<Id> = "becomes"
    },
} }

impl Question {
    /// What the entry tells whoever is asked now.
    pub fn input(&self) -> &[u8] {
        self.asks.iter().find(|a| a.thing == self.me).map_or(&[], |a| &a.input)
    }
}
impl ShownRow {
    pub fn of(r: &Row) -> Self {
        Self { laid: r.laid.clone(), owner: r.owner, amount: Amount::from_u128(r.n), resource_id: r.what }
    }
}
impl ShownTake {
    pub fn of(t: &Go) -> Self {
        let to = match t.to {
            To::One(id) => Goes::One { id },
            To::Supply(Supply { resource_id, unit }) => Goes::Supply { unit, resource_id },
        };
        Self { by: t.by, to, row: place(t.row), laid: t.laid.clone(), amount: Amount::from_u128(t.n) }
    }
}

/// The thing that ask `i` is for. One that begins here is called by the transaction and its place.
pub fn thing_of(ask: &Ask, tx: &Id, i: usize) -> Id {
    ask.thing.unwrap_or_else(|| thing_id(tx, place(i)))
}
/// The number that the `j`th row which ask `i` lays has among all of the transaction.
pub fn laid_place(i: usize, j: usize) -> u32 {
    place(MAX_TAKES + MAX_OF_ASK * i + j)
}

/// Stage 1.
pub fn check_shapes(b: &IntentBody) -> Rule<()> {
    let once = |x: &Ask, key: &StateKey, before: &[StateKey]| {
        (1..=MAX_KEY_BYTES).contains(&key.key.len()) && key.at.is_none_or(|at| Some(at) != x.thing) && !before.contains(key)
    };
    let formed = |(i, x): (usize, &Ask)| {
        x.input.len() <= MAX_INPUT_BYTES
            && x.lays as usize <= MAX_OF_ASK
            && x.pays.len() <= MAX_OF_ASK
            && x.reads.len() <= MAX_OF_ASK
            && x.reads.iter().enumerate().all(|(j, key)| once(x, key, &x.reads[..j]))
            && (x.thing.is_none() || !b.asks[..i].iter().any(|y| y.thing == x.thing))
            && x.instead.as_ref().is_none_or(|own| x.thing.is_some() && x.laws == Some(laws_id(&x.program, &own.rest)))
            && x.next_laws.is_none_or(|next| x.thing.is_some() && x.laws != Some(next))
            && x.max_gives.as_ref().is_none_or(|caps| {
                caps.len() <= MAX_OF_ASK
                    && caps.windows(2).all(|w| w[0].of < w[1].of)
                    && caps.iter().all(|c| c.max.is_u128())
            })
            && x.for_signers.as_ref().is_none_or(|fs| strictly_sorted(fs) && fs.iter().all(|id| b.signers.contains(id)))
    };
    let rows: usize = b.asks.iter().map(|x| x.lays as usize + x.pays.len() + x.reads.len()).sum();
    require(b.asks.len() <= MAX_ASKS && b.asks.iter().enumerate().all(formed) && rows <= MAX_ASKED_ROWS, "ask:malformed")
}

/// A thing that is asked.
pub struct Thing<'a> {
    pub id: Id,
    pub ask: &'a Ask,
    pub state: Vec<ShownState>,
}
/// The things an entry asks, as they are.
pub fn things<'a>(state: &State, b: &'a IntentBody, tx: &Id) -> Rule<Vec<Thing<'a>>> {
    let thing = |(i, ask): (usize, &'a Ask)| {
        let id = thing_of(ask, tx, i);
        if ask.thing.is_some() {
            let (program, laws) = state.thing_meta(&id)?.or_refuse("ask:absent")?;
            require(program == ask.own_program(), "ask:other_program")?;
            require(laws == ask.laws, "ask:other_laws")?;
        }
        if let Some(laws) = &ask.laws {
            match &ask.instead {
                None => admission::require_admitted(state, laws, &ask.program)?,
                Some(own) => admission::require_convicted(state, laws, &own.program)?,
            }
        }
        let rows = ask.reads.iter().map(|k| Ok(ShownState { at: k.at, key: k.key.clone(), value: state.said(&k.at.unwrap_or(id), &k.key)? })).collect::<Rule<_>>()?;
        Ok(Thing { id, ask, state: rows })
    };
    b.asks.iter().enumerate().map(thing).collect()
}

/// What all answers come to.
#[derive(Default)]
pub struct Heard {
    pub takes: Vec<Go>,
    pub wants: Vec<Want>,
    /// By the place of the ask.
    pub said: Vec<Said>,
}
pub struct Said {
    pub once: bool,
    pub over: bool,
    pub state: Vec<Puts>,
    pub becomes: Option<Id>,
    pub laws: Option<Id>,
}
/// Puts its question to every thing. Whoever runs this is told of all that are not answered yet before it stops.
pub fn put(things: &[Thing], all: &Question, program: &dyn Fn(&Id) -> Rule<Option<Rc<[u8]>>>, host: &impl Host) -> Rule<Vec<Answer>> {
    let mut answers = Vec::with_capacity(things.len());
    let mut waits = false;
    for thing in things {
        let bytes = program(&thing.ask.program)?.or_refuse("ask:unknown_program")?;
        let signers = thing.ask.for_signers.clone().unwrap_or_else(|| all.signers.clone());
        let question = Question { me: thing.id, state: thing.state.clone(), signers, ..all.clone() };
        match host.ask(&Module::Held { id: thing.ask.program, bytes, units: thing.ask.units }, &encode(&question)) {
            Err(Stop::Fault(Fault::Asked)) => waits = true,
            Err(stop) => return Err(stop),
            Ok(said) => answers.push(said.filter(|b| b.len() <= MAX_ANSWER_BYTES).and_then(|b| decode::<Answer>(&b).ok())),
        }
    }
    if waits {
        return Err(Stop::Fault(Fault::Asked));
    }
    answers.into_iter().map(|a| a.or_refuse("ask:no_answer")).collect()
}

/// Whether it is an answer at all, whatever the entry named.
fn is_formed(over: bool, becomes: &Option<Id>, laws: &Option<Id>, state: &[Puts], takes: &[Gives], wants: &[Gets]) -> bool {
    let some = |n: &Amount| *n > Amount::ZERO && n.is_u128();
    let laid = |l: &Laid| fixed(&l.terms) && l.form.as_ref().is_none_or(fixed) && l.lanes.is_none() && l.standing.as_ref().is_none_or(standing_ok);
    let goes = |t: &Gives| match &t.to {
        Goes::One { .. } => true,
        Goes::Supply { .. } => t.laid.is_none(),
        Goes::Ask { .. } => false,
    };
    !(over && (becomes.is_some() || laws.is_some()))
        && state.windows(2).all(|w| w[0].at < w[1].at)
        && state.iter().all(|p| p.value.as_ref().is_none_or(|v| (1..=MAX_VALUE_BYTES).contains(&v.len())))
        && takes.len() <= MAX_TAKES
        && takes.iter().all(|t| some(&t.amount) && goes(t) && t.laid.as_ref().is_none_or(laid))
        && wants.len() <= MAX_WANTS
        && wants.iter().all(|w| some(&w.amount) && w.form.as_ref().is_none_or(fixed))
}
/// What the answers say, if they keep to what the entry named: who may be paid, how many rows are laid, whose state is written.
pub fn hear(state: &State, b: &IntentBody, things: &[Thing], answers: Vec<Answer>, rows: &[Row], uses: &Uses, definitions: &Definitions, brought: &[Id]) -> Rule<Heard> {
    let mut heard = Heard::default();
    for (i, (thing, answer)) in things.iter().zip(answers).enumerate() {
        let (once, over, state_puts, takes, wants, becomes, next) = match answer {
            Answer::No { number } => return Err(Stop::Refused(format!("ask:no({number})").into())),
            Answer::Yes { laws, once, over, state, takes, wants, becomes } => (once, over, state, takes, wants, becomes, laws),
        };
        require(is_formed(over, &becomes, &next, &state_puts, &takes, &wants), "ask:no_answer")?;
        let own = |at: &Puts| thing.ask.reads.get(at.at as usize).is_some_and(|key| key.at.is_none());
        require(state_puts.iter().all(own) && becomes.is_none_or(|id| brought.contains(&id)) && (next.is_none() || next == thing.ask.next_laws), "ask:beyond")?;
        if let (true, Some(laws)) = (becomes.is_some() || next.is_some(), next.or(thing.ask.laws)) {
            admission::require_admitted(state, &laws, &becomes.unwrap_or(thing.ask.own_program()))?;
        }
        let mut lays = 0;
        let start = heard.takes.len();
        for t in takes {
            let row = rows.get(t.row as usize).or_refuse("ask:beyond")?;
            let mints = b.rows.get(t.row as usize).and_then(Source::supply);
            let by = match &mints {
                Some(of) => {
                    let by = asset_principal(&of.resource_id);
                    definitions.may_mint(of, &by, |issuer| *issuer == thing.id)?;
                    by
                }
                None => thing.id,
            };
            let to = match &t.to {
                Goes::One { id } => {
                    let named = |p: &Pays| p.of == row.what && p.to.unwrap_or(thing.id) == *id;
                    require(t.laid.is_some() || thing.ask.pays.iter().any(named), "ask:beyond")?;
                    To::One(*id)
                }
                Goes::Supply { unit, resource_id } => {
                    let of = Supply { resource_id: *resource_id, unit: *unit };
                    require(uses.how(&Topic::Supply(*resource_id)) == Some(How::Write) && mints.is_none(), "ask:beyond")?;
                    require(row.what == of.what(), "supply:wrong_asset")?;
                    To::Supply(of)
                }
                Goes::Ask { .. } => return refuse("ask:no_answer"),
            };
            let place = laid_place(i, lays);
            if t.laid.is_some() {
                require(lays < thing.ask.lays as usize, "ask:beyond")?;
                lays += 1;
            }
            heard.takes.push(Go { by, to, row: t.row as usize, n: t.amount.low(), laid: t.laid, mints, place });
        }
        if let Some(caps) = &thing.ask.max_gives {
            let mut given: BTreeMap<Id, u128> = BTreeMap::new();
            for g in &heard.takes[start..] {
                let asset = rows[g.row].what;
                let cap = caps.iter().find(|c| c.of == asset).or_refuse("ask:exceeded_cap")?;
                let entry = given.entry(asset).or_insert(0);
                *entry = entry.checked_add(g.n).filter(|total| *total <= cap.max.low()).or_refuse("ask:exceeded_cap")?;
            }
        }
        heard.wants.extend(wants.into_iter().map(|w| Want { of: w.of, to: thing.id, form: w.form, n: w.amount }));
        heard.said.push(Said { once, over, state: state_puts, becomes, laws: next });
    }
    Ok(heard)
}
