//! The money book (Spec 07 §8): what people have, and that nothing of it is made, lost or moved without its owner's word. It asks the contracts and hears them, strikes
//! the deal, and writes down what comes of it.
//!
//! The rules around it (`crates/ledger`, `kernel.rs`: who may enter what, freezing, which programs are let in, what it costs) look on between its steps and can refuse. **They can't
//! change a deal:** they are lent what the book found and hand nothing back but a refusal, and what they write themselves lies in tables of their own (`beside`).
use crate::accounts::{self, Touched};
use crate::ask::{self, Heard, Question, ShownAsk, ShownDefinition, ShownRow, ShownStatement, ShownTake, Thing};
use crate::cbor::encode;
use crate::ids::{lane_row_id, row_id, Amount, Id};
use crate::imports::ShownPart;
use crate::rows::{self, Dealt, Go, Row, Source, Want};
use crate::state::{require, Add, Balance, Fault, Host, Rule, State, Stop, Table, Topic, Writes};
use crate::supply::{self, check_descriptor, Definitions};
use crate::topics::Named;
use crate::types::{Mark, Marked, Order, StatementCore, SupplyRecord};
use alloc::vec::Vec;

/// The tables that the rules keep. All others are the book's or a contract's.
const OF_THE_RULES: [Table; 2] = [Table::Admitted, Table::Frozen];

/// One transaction as the book sees it: what it names, as it is.
pub struct Book<'a> {
    state: State<'a>,
    b: Order<'a>,
    named: &'a Named,
    at_ms: u64,
    things: Vec<Thing<'a>>,
    pub definitions: Definitions<'a>,
    /// What its signers let go.
    takes: Vec<Go>,
    /// The rows it takes from, in its order.
    pub lying: Vec<Row>,
}
/// What the signers and the things said, as one deal in which everybody gets what is due to them.
pub struct Deal {
    pub takes: Vec<Go>,
    heard: Heard,
    dealt: Dealt,
}
/// What it leaves of supplies and balances, and that all of that is there.
pub struct Settled {
    deal: Deal,
    supplies: Vec<(Id, SupplyRecord)>,
    accounts: Vec<Touched>,
    balances: Vec<Option<Amount>>,
}

impl<'a> Book<'a> {
    /// Whatever is defined here is so by its issuer's word, and whatever is taken from by its owner's.
    pub fn open(state: State<'a>, b: Order<'a>, named: &'a Named, things: Vec<Thing<'a>>, at_ms: u64) -> Rule<Self> {
        let asked = |id: &Id| things.iter().any(|t| t.id == *id);
        let definitions = Definitions::new(b.definitions, state);
        for (i, (id, d)) in definitions.brought().iter().enumerate() {
            require(d.origin_log_id == *b.log_id && d.origin_domain_id == *b.domain_id, "resource:invalid_descriptor")?;
            check_descriptor(d)?;
            require(b.signed_by(&d.issuer) || asked(&d.issuer), "resource:issuer_unsigned")?;
            let twice = definitions.brought()[..i].iter().any(|(x, _)| x == id);
            require(!state.has(Topic::Asset(*id), Table::Definitions, &[])? && !twice, "resource:already_defined")?;
        }
        let takes = rows::takes(&b, &named.tx_id);
        let lying = rows::load(&state, &definitions, &b, &takes)?;
        for t in &takes {
            match &t.mints {
                Some(of) => definitions.may_mint(of, &t.by, |id| b.signed_by(id))?,
                None => require(b.signed_by(&t.by), "row:not_signed")?,
            }
        }
        Ok(Self { state, b, named, at_ms, things, definitions, takes, lying })
    }
    /// Asks every contract. What it is told of the deal comes from here and from nowhere else.
    /// `plan`: what all of the transition is called without its signers. `joins`: the rules' say in a contract that goes over to another program or other laws.
    pub fn ask(&self, plan: &dyn Fn() -> Id, shown: &[ShownPart], statements: &[(Id, &StatementCore)], joins: &dyn Fn(&Id, &Id) -> Rule<()>, host: &impl Host) -> Rule<Heard> {
        let Self { state, b, named, things, definitions, takes, lying, .. } = self;
        let mut heard = Heard::default();
        if !things.is_empty() {
            let all = Question {
                me: named.tx_id,
                tx: named.tx_id,
                log: *b.log_id,
                asks: things.iter().map(|t| ShownAsk { input: t.ask.input.clone(), thing: t.id, program: t.ask.program }).collect(),
                at_ms: self.at_ms,
                plan: plan(),
                rows: lying.iter().map(ShownRow::of).collect(),
                shown: shown.to_vec(),
                state: Vec::new(),
                takes: takes.iter().map(ShownTake::of).collect(),
                wants: b.wants.to_vec(),
                domain: b.domain_id.clone(),
                defined: definitions.brought().iter().map(|(id, d)| ShownDefinition { id: *id, definition: (**d).clone() }).collect(),
                signers: b.signers.to_vec(),
                statements: statements.iter().map(|(id, core)| ShownStatement { id: *id, core: (*core).clone() }).collect(),
            };
            // What the transition brings, then what the ledger has
            let program = |id: &Id| match named.programs.iter().zip(b.programs).find(|(x, _)| *x == id) {
                Some((_, p)) => Ok(Some(p.clone())),
                None => state.program(id),
            };
            let answers = ask::put(things, &all, &program, host)?;
            heard = ask::hear(b, things, answers, lying, &named.uses, definitions, &named.programs, joins)?;
        }
        // Nobody can use up what somebody else may want to carry out
        require(self.decides(&heard, &b.once.at), "once:not_by_its_account")?;
        Ok(heard)
    }
    /// Whether this account stands behind all of it: it signs, or it is a thing whose answer says so.
    fn decides(&self, heard: &Heard, id: &Id) -> bool {
        self.b.signed_by(id) || self.things.iter().zip(&heard.said).any(|(t, said)| t.id == *id && said.once)
    }
    /// What the signers said and what the things answered is one deal.
    pub fn deal(&self, mut heard: Heard) -> Rule<Deal> {
        let takes: Vec<Go> = self.takes.iter().cloned().chain(core::mem::take(&mut heard.takes)).collect();
        let wants: Vec<Want> = self.b.wants.iter().cloned().chain(core::mem::take(&mut heard.wants)).collect();
        let dealt = rows::deal(self.at_ms, &self.lying, &wants, &takes)?;
        Ok(Deal { takes, heard, dealt })
    }
    pub fn stands_behind(&self, deal: &Deal, id: &Id) -> bool {
        self.decides(&deal.heard, id)
    }
    pub fn settle(&self, deal: Deal) -> Rule<Settled> {
        let supplies = supply::settle(&self.state, &self.definitions, &deal.takes)?;
        let accounts = accounts::touched(&self.state, &self.named.uses, &self.lying, &deal.takes)?;
        let balances = accounts.iter().map(Touched::left).collect::<Rule<Vec<_>>>()?;
        Ok(Settled { deal, supplies, accounts, balances })
    }
    pub fn write(&self, settled: Settled) -> Rule<Writes> {
        let Self { state, b, named, things, definitions, lying, .. } = self;
        let Settled { deal: Deal { takes, heard, dealt }, supplies, accounts, balances } = settled;
        let (tx_id, Dealt { left, advanced, rows: landed }) = (named.tx_id, dealt);
        let mut writes = Writes::default();
        for (id, p) in named.programs.iter().zip(b.programs) {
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
        for (((source, r), left), adv) in b.rows.iter().zip(lying).zip(&left).zip(&advanced) {
            if let (Source::Row { id }, Some(row)) = (source, r.lying_drawn(*left, adv.then_some(self.at_ms))) {
                writes.rows.insert((Topic::Row(*id), Table::Rows, Vec::new()), (*left > 0).then(|| encode(&row)));
            }
        }
        let mut lay = |id: Id, r: &Row, n: u128| {
            if let Some(row) = r.lying(n) {
                writes.adds.entry(Topic::Row(id)).or_default().push(Add::Row(Table::Rows, Vec::new(), encode(&row)));
            }
        };
        for (t, r) in takes.iter().zip(&landed) {
            match t.laid.as_ref().map(|laid| (laid.lanes, laid.terms.per)) {
                Some((Some(k), per)) => rows::lane_amounts(r.n, per, k).into_iter().for_each(|(lane, n)| lay(lane_row_id(&tx_id, t.place, lane), r, n)),
                Some((None, _)) => lay(row_id(&tx_id, t.place), r, r.n),
                None => {}
            }
        }
        for (id, d) in definitions.brought() {
            writes.put(Topic::Asset(*id), Table::Definitions, &[], &**d);
        }
        for (id, s) in &supplies {
            writes.put(Topic::Supply(*id), Table::Supply, &[], s);
        }
        for of in takes.iter().filter_map(|t| t.mints) {
            if let Some(unit) = &of.unit {
                writes.mark(state, Topic::Supply(of.resource_id), &Mark::Unit { unit: *unit }, &Marked { tx_id })?;
            }
        }
        let (topic, mark) = b.once.mark();
        writes.mark(state, topic, &mark, &Marked { tx_id })?;
        for (t, said) in things.iter().zip(&heard.said) {
            t.write(said, &mut writes);
        }
        Ok(writes)
    }
}
impl Thing<'_> {
    /// Its state by its own word. Under no key: which program it has (32 bytes), and the laws it is under if there are any (64 bytes).
    fn write(&self, said: &ask::Said, writes: &mut Writes) {
        let mut set = |key: &[u8], value: Option<Vec<u8>>| writes.rows.insert((Topic::Account(self.id), Table::State, key.to_vec()), value);
        if said.over {
            set(&[], None);
        } else if let Some(program) = said.becomes.or((self.ask.thing.is_none() || said.laws.is_some()).then_some(self.ask.own_program())) {
            let laws = said.laws.or(self.ask.laws);
            set(&[], Some([&program[..], laws.as_ref().map_or(&[], |id| &id[..])].concat()));
        }
        for put in &said.state {
            if let Some(key) = self.ask.reads.get(put.at as usize) {
                set(&key.key, put.value.as_ref().map(|v| v.to_vec()));
            }
        }
    }
}

/// What the rules write beside what the book does. That they reach into what somebody has would be a fault of theirs, and then nothing is decided.
pub fn beside(mut book: Writes, rules: Writes) -> Rule<Writes> {
    let own = |table: &Table| OF_THE_RULES.contains(table);
    if !rules.adds.is_empty() || !rules.emptied.is_empty() || !rules.rows.keys().all(|(_, table, _)| own(table)) {
        return Err(Stop::Fault(Fault::State("rules")));
    }
    book.rows.extend(rules.rows);
    Ok(book)
}
