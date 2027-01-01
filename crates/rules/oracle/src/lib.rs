//! All three layers of a ledger (rules, money book, contracts) in plain Rust on rows in memory, as Chronolog's runner and the model in Lean are compared with them.
pub mod contracts;
pub mod tree;

use book::ask::Told;
use book::cbor::{decode, encode, head, whole, write_bytes, write_text, Cbor, Malformed, Read, Reader};
use book::deal::{self, BookCall, ACCEPTED};
use book::genesis::{self, Place};
use book::ids::{hex, sha256, signed_payload, DomainId, Id, SIGNATURE_BYTES};
use book::imports::ShownPart;
use book::state::{Add, Balance, Host, Rule, State, Stop, Table, Topic, Writes};
use book::types::{BookConfig, Deal, SignedStatement};
use rules::config::{rules_hash, Home, RulesConfig, RulesConfigFormat};
use rules::freezing::{self, FrozenState};
use rules::kernel::{self, OpenEntry, RulesContext};
use book::work::ask_fuel;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use contracts::{run_contract, ContractOutcome};
use tree::{LedgerTopic, ProgramRow, Roots, StateRows};

#[derive(Clone, Copy)]
pub struct Suite {
    pub verify: fn(&Id, &[u8], &[u8]) -> bool,
    pub verdict: fn(&Id, &[u8]) -> Option<Vec<u8>>,
}
impl Host for Suite {
    fn verify(&self, by: &Id, message: &[u8], signature: &[u8]) -> Rule<bool> {
        Ok((self.verify)(by, message, signature))
    }
}

pub const DOUBLE: Suite = Suite { verify: |by, message, signature| sign(by, message) == signature, verdict: |_, _| None };
pub fn sign(by: &Id, message: &[u8]) -> Vec<u8> {
    let mut signature = sha256(&[&by[..], message].concat()).to_vec();
    signature.resize(SIGNATURE_BYTES, 0);
    signature
}

struct FrozenMap<'a>(&'a BTreeMap<Id, Vec<u8>>);
impl FrozenState for FrozenMap<'_> {
    fn is_frozen(&self, id: &Id) -> Rule<bool> {
        Ok(self.0.contains_key(id))
    }
}

/// What a contract said when it was asked this, or the word with which it or the runner refused.
pub struct Asked {
    program: Id,
    fuel: u32,
    all: Vec<u8>,
    each: Vec<u8>,
    said: Result<Vec<u8>, String>,
}
/// All that the rules and the book were told in a step beside its bytes, for a model that has no signatures and runs no programs.
#[derive(Default)]
pub struct Found {
    /// `(by, message, signature)` of those that hold.
    signed: Vec<[Vec<u8>; 3]>,
    asked: Vec<Asked>,
    /// What contracts wrote, or dropped, in their own topics.
    wrote: Vec<(Id, Vec<u8>, Option<Vec<u8>>)>,
    /// Child topics whose program row was reclaimed via `judged.over = true` (C11).
    ended: Vec<Id>,
}
struct Noting<'a>(&'a Suite, RefCell<Vec<[Vec<u8>; 3]>>);
impl Host for Noting<'_> {
    fn verify(&self, by: &Id, message: &[u8], signature: &[u8]) -> Rule<bool> {
        let holds = self.0.verify(by, message, signature)?;
        if holds {
            self.1.borrow_mut().push([by.to_vec(), message.to_vec(), signature.to_vec()]);
        }
        Ok(holds)
    }
}

/// The programs that entries may declare, by the names under which they are asked.
pub type Modules = BTreeMap<Id, Rc<[u8]>>;

/// A ledger as it stands.
pub struct Ledger {
    pub log_id: Id,
    pub domain_id: DomainId,
    pub state: StateRows,
    pub modules: Modules,
    roots: Roots,
}
impl Clone for Ledger {
    fn clone(&self) -> Self {
        Self { modules: self.modules.clone(), ..Self::new(self.log_id, self.domain_id.clone(), self.state.clone()) }
    }
}

pub struct Ran {
    pub code: String,
    pub stage: u8,
    pub fuel: u64,
    pub lasts: bool,
    pub uses: Vec<(String, String, u64)>,
    pub found: Found,
}

impl Ledger {
    pub fn new(log_id: Id, domain_id: DomainId, state: StateRows) -> Self {
        let roots = Roots::of(&domain_id, &state);
        Self { log_id, domain_id, state, modules: Modules::new(), roots }
    }
    pub fn root(&self) -> Id {
        self.roots.root()
    }
    pub fn book_root(&self) -> Id {
        self.roots.book_root()
    }
    /// `id`: how whoever hands it over names it.
    pub fn declare(&mut self, id: Id, bytes: Rc<[u8]>) {
        self.modules.insert(id, bytes);
    }
    /// One entry, as the runner takes it: `admit` from the rules down, `run` in the contracts, `settle` back up. `None`: a config or a state that is none.
    #[allow(clippy::too_many_arguments)]
    pub fn run(
        &mut self,
        rules_module: Id,
        config_bytes: &[u8],
        at_ms: u64,
        fact_id: Id,
        author: Option<&Id>,
        payload_bytes: &[u8],
        shown: &[ShownPart],
        declared: &[Id],
        host: &Suite,
    ) -> Option<Ran> {
        let config = RulesConfig::of(config_bytes).ok()?;
        let book_config = BookConfig::of(&config.book_config).ok()?;
        let mut ran = Ran { code: ACCEPTED.into(), stage: 6, fuel: rules::work::of_bytes(payload_bytes.len()), lasts: false, uses: Vec::new(), found: Found::default() };
        let refused = |mut ran: Ran, code: &str, stage: u8| {
            ran.lasts = deal::lasts(code, stage);
            (ran.code, ran.stage) = (code.into(), stage);
            Some(ran)
        };
        let entry = kernel::open_entry(payload_bytes);
        if let Some(entry) = &entry {
            let own_count = freezing::topic_uses(&entry.own, &entry.book_input).len() + usize::from(entry.own.book);
            let all = rules::work::rules_fuel(payload_bytes.len(), entry.book_input.deal.shows, entry.own.looked_up()).saturating_add(u64::from(entry.payload.book.fuel));
            if all <= config.max_fuel && own_count <= book::topics::MAX_NAMED {
                ran.fuel = all;
                ran.uses = uses_of(entry, &book_config);
            }
        }
        let ctx = RulesContext { log_id: self.log_id, domain_id: &self.domain_id, module: rules_module, config: &config, config_bytes };
        let (to_book, own_note) = match kernel::admit(&ctx, payload_bytes, shown) {
            Ok(out) => out,
            Err(r) => return refused(ran, &r.code, r.stage),
        };
        let entry = entry?;
        let input = &entry.book_input;

        let state = State { log_id: &self.log_id, domain_id: &self.domain_id, tables: &self.state.book };
        let bytes = entry.payload.book.input.len();
        let call = BookCall { at_ms, author, config: &book_config, input_bytes: bytes, rules: &to_book };
        let noting = Noting(host, RefCell::default());
        let admitted = deal::admit(state, input, &call, shown, &noting).ok()?;
        ran.found.signed = noting.1.into_inner();
        let admitted = match admitted {
            Ok(admitted) => admitted,
            Err(r) => return refused(ran, &r.code, r.stage),
        };

        // Who is asked has to be there before anybody runs
        let mut asks: Vec<_> = input.deal.asks.iter().map(|ask| (ask.at, ask)).collect();
        // The runner asks in the order of the topics' names, so where several say no, the no of the first of those is heard
        asks.sort_by_key(|(at, _)| *at);
        let admitted_tx_id = admitted.tx_id;
        let all = admitted.all.unwrap_or_default();
        let each: BTreeMap<String, Vec<u8>> = admitted.each.into_iter().collect();
        let absent = asks.iter().find_map(|(me, ask)| {
            let stands = self.state.programs.get(&Some(*me));
            match &ask.first {
                Some(_) if stands.is_some() => Some("program:begun"),
                None if stands.is_none_or(|row| row.program != ask.program) => Some("program:other"),
                _ if !self.modules.contains_key(&ask.program) => Some("program:none"),
                _ => None,
            }
        });
        let mut below = Vec::new();
        let mut kept = Vec::new();
        for (me, ask) in &asks {
            let topic = Topic::State(*me).name();
            let mine = each.get(&topic).cloned().unwrap_or_default();
            let came = match absent {
                Some(code) => ContractOutcome::Refused { code: code.into() },
                None => run_contract(&self.modules[&ask.program], &ask.program, &self.log_id, &self.domain_id, at_ms, &fact_id, &encode(&Told { first: ask.first.as_ref().map(|f| f.input.clone()), input: ask.input.clone() }), shown, &all, &mine, ask_fuel(ask.fuel, bytes, input.deal.shows), self.kept_by(me), declared, host.verdict),
            };
            let said = match came {
                ContractOutcome::Accepted { up, rows, over } => {
                    if over && !rows.is_empty() {
                        Err("program:work_limit".into())
                    } else {
                        kept.push((*me, rows, over));
                        Ok(up)
                    }
                }
                ContractOutcome::Refused { code } => Err(code),
                ContractOutcome::Failed => Err("program:work_limit".into()),
            };
            ran.found.asked.push(Asked { program: ask.program, fuel: ask.fuel, all: all.clone(), each: mine, said: said.clone() });
            match said {
                Ok(up) => below.push((topic, Some(up))),
                Err(code) => return refused(ran, &code, 4),
            }
        }

        let settled = match deal::settle_with_tx_id(state, input, &call, &below, Some(admitted_tx_id)).ok()? {
            Ok(settled) => settled,
            Err(r) => return refused(ran, &r.code, r.stage),
        };
        let (frozen, _) = match kernel::settle(&FrozenMap(&self.state.frozen), own_note.as_deref(), &encode(&settled.up), at_ms) {
            Ok(out) => out,
            Err(r) => return refused(ran, &r.code, r.stage),
        };

        // Nobody said no: all of it counts
        let mut dirty = BTreeSet::new();
        self.apply_book_writes(settled.writes, &mut dirty);
        let mut ended = Vec::new();
        for (me, rows, over) in kept {
            let was = self.kept_by(&me);
            for key in was.keys().filter(|key| !rows.contains_key(*key)) {
                self.state.book.remove(&(Topic::State(me), Table::State, key.clone()));
                ran.found.wrote.push((me, key.clone(), None));
            }
            for (key, row) in rows.into_iter().filter(|(key, row)| was.get(key) != Some(row)) {
                ran.found.wrote.push((me, key.clone(), Some(row.clone())));
                self.state.book.insert((Topic::State(me), Table::State, key), row);
            }
            if over {
                ended.push(me);
            }
            dirty.insert(LedgerTopic::Book(Topic::State(me)));
        }
        for (me, ask) in asks.iter().filter(|(_, ask)| ask.first.is_some()) {
            self.state.programs.insert(Some(*me), ProgramRow { config: [].into(), notice: book_config.notice_ms, program: ask.program });
        }
        for me in ended {
            self.state.programs.remove(&Some(me));
            ran.found.ended.push(me);
        }
        for (id, row) in frozen {
            match row {
                Some(row) => self.state.frozen.insert(id, encode(&row)),
                None => self.state.frozen.remove(&id),
            };
            dirty.insert(LedgerTopic::Frozen(id));
        }
        self.roots.renew(&self.state, dirty);
        Some(ran)
    }

    /// What a contract keeps in its own topic.
    fn kept_by(&self, me: &Id) -> BTreeMap<Vec<u8>, Vec<u8>> {
        let from = (Topic::State(*me), Table::State, Vec::new());
        self.state.book.range(from..).take_while(|((topic, table, _), _)| *topic == Topic::State(*me) && *table == Table::State).map(|((.., key), row)| (key.clone(), row.clone())).collect()
    }

    fn apply_book_writes(&mut self, writes: Writes, dirty: &mut BTreeSet<LedgerTopic>) {
        for topic in writes.topics() {
            dirty.insert(LedgerTopic::Book(*topic));
        }
        let Writes { emptied, rows, adds } = writes;
        self.state.book.retain(|(topic, table, _), _| !emptied.contains(&(*topic, *table)));
        for (key, row) in rows {
            match row {
                Some(r) => { self.state.book.insert(key, r); }
                None => { self.state.book.remove(&key); }
            }
        }
        for (topic, add) in adds.into_iter().flat_map(|(topic, all)| all.into_iter().map(move |a| (topic, a))) {
            match add {
                Add::Row(table, key, row) => {
                    self.state.book.insert((topic, table, key), row);
                }
                Add::Money(asset, amount) => {
                    let key = (topic, Table::Balances, asset.to_vec());
                    let has = Balance::read(self.state.book.get(&key).map(|r| r.as_slice()))
                        .ok()
                        .and_then(|b| b.amount.plus(amount))
                        .expect("balance fits");
                    if let Some(row) = (Balance { amount: has }).row() {
                        self.state.book.insert(key, row);
                    }
                }
            }
        }
    }
}

/// All topics of an entry, by name, with what it does there and in which turn.
fn uses_of(OpenEntry { own, book_input: input, payload, .. }: &OpenEntry, config: &BookConfig) -> Vec<(String, String, u64)> {
    // Each layer comes after all that the one above it uses, as Chronolog's runner has it
    let mut uses: BTreeMap<String, (String, u64)> = own
        .book
        .then(|| ("book".to_string(), ("write".to_string(), 0)))
        .into_iter()
        .chain(freezing::topic_uses(own, input).into_iter().map(|(id, how)| (freezing::topic_name(&id), (how.into(), 0))))
        .collect();
    // A deal that the book can't take asks nobody
    if let Some((of_book, _)) = deal::check_bounds(input, payload.book.input.len(), config).filter(|_| book::ask::asks_once(&input.deal)) {
        uses.extend(of_book.told().map(|t| (format!("book/{}", t.name), (t.how.to_string(), 1 + t.turn))));
        let after = 2 + of_book.told().map(|t| t.turn).max().unwrap_or(0);
        uses.extend(input.deal.asks.iter().map(|ask| (format!("book/{}", Topic::State(ask.at).name()), ("write".into(), after))));
    }
    // What names more than anything can is told to nobody
    if uses.len() > book::topics::MAX_NAMED {
        return Vec::new();
    }
    uses.into_iter().map(|(name, (how, turn))| (name, how, turn)).collect()
}

// ---- what the suites and Lean are asked with ----

fn list<T>(r: &mut Reader, mut read: impl FnMut(&mut Reader) -> Read<T>) -> Read<Vec<T>> {
    (0..r.array()?).map(|_| read(r)).collect()
}
/// `[topic, table, key]`: where a row lies.
struct At {
    topic: LedgerTopic,
    table: String,
    key: Vec<u8>,
}
fn at(r: &mut Reader) -> Read<At> {
    let topic = LedgerTopic::read(r.text()?).ok_or(Malformed)?;
    Ok(At { topic, table: r.text()?.into(), key: r.bytes()?.to_vec() })
}
impl StateRows {
    /// `[topic, table, key, row]`
    fn take(&mut self, r: &mut Reader) -> Read<()> {
        r.tuple(4)?;
        let (At { topic, table, key }, row) = (at(r)?, r.bytes()?.to_vec());
        match (topic, &*table) {
            (LedgerTopic::TheBook, "program") => drop(self.programs.insert(None, decode(&row)?)),
            (LedgerTopic::Book(Topic::State(id)), "program") => drop(self.programs.insert(Some(id), decode(&row)?)),
            (LedgerTopic::Frozen(id), "frozen") => drop(self.frozen.insert(id, row)),
            (LedgerTopic::Book(topic), table) => drop(self.book.insert((topic, Table::read(table).ok_or(Malformed)?, key), row)),
            _ => return Err(Malformed),
        }
        Ok(())
    }
    fn give(&self, At { topic, table, key }: At) -> Option<Vec<u8>> {
        match (topic, &*table) {
            (LedgerTopic::TheBook, "program") => self.programs.get(&None).map(encode),
            (LedgerTopic::Book(Topic::State(id)), "program") => self.programs.get(&Some(id)).map(encode),
            (LedgerTopic::Frozen(id), "frozen") => self.frozen.get(&id).cloned(),
            (LedgerTopic::Book(topic), table) => self.book.get(&(topic, Table::read(table)?, key)).cloned(),
            _ => None,
        }
    }
}

/// `[payload, author, atMs, id, maxFuel, bookFrom, shown, declared]`: an entry with the programs that it declares, of which alone a contract can ask a verdict, and what the rules' config says at that time beside what the book's own row says.
struct Step {
    payload: Rc<[u8]>,
    author: Option<Id>,
    at_ms: u64,
    id: Id,
    max_fuel: u64,
    book_from: Option<u64>,
    shown: Vec<ShownPart>,
    declared: Vec<Id>,
}
fn step(r: &mut Reader) -> Read<Step> {
    r.tuple(8)?;
    Ok(Step {
        payload: Cbor::read(r)?,
        author: Cbor::read(r)?,
        at_ms: Cbor::read(r)?,
        id: Cbor::read(r)?,
        max_fuel: Cbor::read(r)?,
        book_from: Cbor::read(r)?,
        shown: Cbor::read(r)?,
        declared: Cbor::read(r)?,
    })
}
/// `[log, domain, module, its home if others check it, rows, steps]`
struct Request {
    ledger: Ledger,
    module: Id,
    /// Where others check its steps, if they do.
    home: Option<Home>,
    steps: Vec<Step>,
}
fn request(r: &mut Reader, modules: &Modules) -> Read<Request> {
    r.tuple(6)?;
    let (log_id, domain_id, module, home): (Id, DomainId, Id, Option<Home>) = (Cbor::read(r)?, Cbor::read(r)?, Cbor::read(r)?, Cbor::read(r)?);
    let mut state = StateRows::default();
    list(r, |r| state.take(r))?;
    let ledger = Ledger { modules: modules.clone(), ..Ledger::new(log_id, domain_id, state) };
    Ok(Request { ledger, module, home, steps: list(r, step)? })
}
impl Request {
    fn config(&self, s: &Step) -> Option<Vec<u8>> {
        let ProgramRow { config, notice, program } = self.ledger.state.programs.get(&None)?.clone();
        Some(encode(&RulesConfig {
            book: program,
            home: self.home.clone(),
            format: RulesConfigFormat::V1,
            max_fuel: s.max_fuel,
            notice_ms: notice,
            book_config: config,
            book_from: s.book_from,
        }))
    }
    fn run(&mut self, s: &Step, host: &Suite) -> Option<Ran> {
        let config = self.config(s)?;
        self.ledger.run(self.module, &config, s.at_ms, s.id, s.author.as_ref(), &s.payload, &s.shown, &s.declared, host)
    }
    fn written(&self, r: &Ran) -> String {
        let uses: Vec<String> = r.uses.iter().map(|(name, how, turn)| format!("[\"{name}\",\"{how}\",{turn}]")).collect();
        let Ran { code, stage, fuel, lasts, .. } = r;
        let (root, book) = (hex(&self.ledger.root()), hex(&self.ledger.book_root()));
        format!("{{\"code\":\"{code}\",\"stage\":{stage},\"fuel\":{fuel},\"lasts\":{lasts},\"uses\":[{}],\"root\":\"{root}\",\"bookRoot\":\"{book}\"}}", uses.join(","))
    }
}

fn answer_run(raw: &[u8], modules: &Modules, host: &Suite) -> Option<String> {
    let mut all = whole(raw, |r| request(r, modules)).ok()?;
    let steps = std::mem::take(&mut all.steps);
    let rows: Option<Vec<String>> = steps.iter().map(|s| all.run(s, host).map(|ran| all.written(&ran))).collect();
    Some(format!("[{}]", rows?.join(",")))
}
/// The request as the model in Lean gets it, with one part more: what was found out in each step, `[[[by, message, signature], ..], [[program, fuel, all, each,
/// what it said or the code of its no], ..], [[thing, key, row or none], ..], rules]`, where `rules` is what the rules are known by.
fn answer_given(raw: &[u8], modules: &Modules, host: &Suite) -> Option<Vec<u8>> {
    let mut all = whole(raw, |r| request(r, modules)).ok()?;
    let mut out = [&[0x87], raw.strip_prefix(&[0x86])?].concat();
    let steps = std::mem::take(&mut all.steps);
    head(&mut out, 4, steps.len() as u64);
    for s in &steps {
        let rules = rules_hash(all.ledger.log_id, &all.ledger.domain_id, all.module, &all.config(s)?);
        let Found { signed, asked, wrote, ended } = all.run(s, host)?.found;
        head(&mut out, 4, 5);
        head(&mut out, 4, signed.len() as u64);
        for parts in &signed {
            head(&mut out, 4, 3);
            parts.iter().for_each(|part| write_bytes(&mut out, part));
        }
        head(&mut out, 4, asked.len() as u64);
        for a in &asked {
            head(&mut out, 4, 5);
            write_bytes(&mut out, &a.program);
            head(&mut out, 0, u64::from(a.fuel));
            write_bytes(&mut out, &a.all);
            write_bytes(&mut out, &a.each);
            match &a.said {
                Ok(up) => write_bytes(&mut out, up),
                Err(code) => write_text(&mut out, code),
            }
        }
        head(&mut out, 4, wrote.len() as u64);
        for (thing, key, row) in &wrote {
            head(&mut out, 4, 3);
            write_bytes(&mut out, thing);
            write_bytes(&mut out, key);
            match row {
                Some(row) => write_bytes(&mut out, row),
                None => out.push(0xf6),
            }
        }
        write_bytes(&mut out, &rules);
        head(&mut out, 4, ended.len() as u64);
        for id in &ended {
            write_bytes(&mut out, id);
        }
    }
    Some(out)
}
/// What a ledger starts from, or why its genesis is refused. Asked with `[log, domain, creator, the row that says which program the book is, genesis]`.
fn answer_genesis(raw: &[u8]) -> Option<String> {
    let (place, row, raw): (Place, Rc<[u8]>, Rc<[u8]>) = whole(raw, |r| {
        r.tuple(5)?;
        Ok((Place { log_id: Cbor::read(r)?, domain_id: Cbor::read(r)?, creator: Cbor::read(r)? }, Cbor::read(r)?, Cbor::read(r)?))
    }).ok()?;
    let row: ProgramRow = decode(&row).ok()?;
    match genesis::start(&place, &raw) {
        Ok(rows) => {
            let state = StateRows { book: rows, programs: BTreeMap::from([(None, row)]), ..StateRows::default() };
            let roots = Roots::of(&place.domain_id, &state);
            Some(format!("{{\"code\":\"{ACCEPTED}\",\"root\":\"{}\",\"bookRoot\":\"{}\"}}", hex(&roots.root()), hex(&roots.book_root())))
        }
        Err(Stop::Refused(code)) => Some(format!("{{\"code\":\"{code}\"}}")),
        Err(Stop::Fault(_)) => None,
    }
}
/// A deal and what the rules' own part of its entry is called, encoded again, with every id derived from them.
fn answer_tx(raw: &[u8]) -> Option<String> {
    let (deal, own): (Deal, Id) = whole(raw, |r| {
        r.tuple(2)?;
        Ok((Cbor::read(r)?, Cbor::read(r)?))
    }).ok()?;
    let tx = deal.tx_id(&own);
    let signed = signed_payload(&deal.log_id, &deal.domain_id, &tx);
    Some(format!("{{\"cbor\":\"{}\",\"txId\":\"{}\",\"planId\":\"{}\",\"sigPayload\":\"{}\"}}", hex(&encode(&deal)), hex(&tx), hex(&deal.plan_id(&own)), hex(&signed)))
}
fn answer_statement(raw: &[u8]) -> Option<String> {
    let s: SignedStatement = decode(raw).ok()?;
    Some(format!("{{\"digest\":\"{}\"}}", hex(&s.core.digest())))
}
/// The answer to a request, in the words of the Lean oracle but for `given`; none for what is no request.
pub fn answer(command: &str, raw: &[u8], modules: &Modules, host: &Suite) -> Option<Vec<u8>> {
    match command {
        "run" => answer_run(raw, modules, host),
        "genesis" => answer_genesis(raw),
        "tx" => answer_tx(raw),
        "statement" => answer_statement(raw),
        "given" => return answer_given(raw, modules, host),
        _ => None,
    }.map(String::into_bytes)
}

/// A ledger that takes one step after another, for whoever makes up the next one from what the last one left.
pub struct Session(Request);
impl Session {
    /// Asked with a request, as `run` is.
    pub fn open(raw: &[u8], modules: &Modules) -> Option<Self> {
        whole(raw, |r| request(r, modules)).ok().map(Self)
    }
    /// One step more.
    pub fn step(&mut self, raw: &[u8], host: &Suite) -> Option<String> {
        let ran = self.0.run(&whole(raw, step).ok()?, host)?;
        Some(self.0.written(&ran))
    }
    /// The row at `[topic, table, key]`.
    pub fn row(&self, raw: &[u8]) -> Option<Vec<u8>> {
        let at = whole(raw, |r| {
            r.tuple(3)?;
            at(r)
        }).ok()?;
        self.0.ledger.state.give(at)
    }
}
