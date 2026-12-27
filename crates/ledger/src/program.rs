//! The ledger as a batch program (Spec 11): messages in, messages out. An instance keeps nothing that matters. It may be thrown away at any time, and a
//! new one gives the same answers.
use crate::admission::AdmissionPolicy;
use crate::cbor::{decode, decode_part, encode, ensure, Malformed, Read, MAX_PART_BYTES};
use crate::fees::{self, Entered, Fees, Pays};
use crate::findings::{looked_up, rules_hash, signers, Home, LedgerRules, Transaction};
use crate::genesis::{start, Place};
use crate::ids::{sha256, signed_payload, DomainId, Id};
use crate::imports::{parse_tree_row, read_shown_parts};
use crate::judge::{finding_holds, Fact, CHECKABLE_FUEL};
use crate::kernel::{lasts, syntax, Call, Findings, Programs, MAX_STATEMENTS};
use crate::held::{keys_hash, read_add, within, write_add, Given, StepKeys, Topics};
use crate::messages::{fault, outcome, read_evidence, stage, verdict, write_evidence, write_nodes, write_roots, Fields, Map, NewNode};
use crate::state::{added, Add, Fault, Host, Key, Module, Rule, State, Stop, Table, Tables, Topic, Verdict, Writes};
use crate::topics::{How, Named, Uses};
use crate::tree::{StateKeys, Tree};
use crate::{names, query, record, size, work};
use alloc::{boxed::Box, collections::{BTreeMap, BTreeSet}, rc::Rc, vec::Vec};
use chronolog_tree::{layout, EditKeys, Limits};
use core::cell::{Cell, RefCell};

/// The instructions of the metered module for each unit that the rules count (`conformance/work.test.ts`).
pub const GUARD: u64 = 2_000;
/// Nodes that may be asked for at once.
const MAX_NEEDS: usize = 1024;
/// Parts of all trees that an instance keeps between calls.
const MAX_KEPT: usize = 300_000;
const INTERFACES: [&str; 3] = [query::READ, query::ROWS, "ledger/transaction/1"];
/// Earlier modules whose state this one adopts. Only one whose stored rows this module reads as they are may be entered here.
pub const ADOPTS: [(Id, &str); 0] = [];

names! { ConfigFormat { V1 = "chronolog-ledger/config/1", } }
record! { Checkable { home: Home = "home", } }
record! {
    /// What a binding says of its ledger (Spec 05 §5).
    Config {
        /// What work costs, where it costs anything (Spec 20 §2.5).
        fees: Option<Fees> = "fees",
        format: ConfigFormat = "format",
        max_fuel: u64 = "maxFuel",
        programs: Programs = "programs",
        /// The proof checkers of the ledger and how many of them may lie, where programs are let in under a law (Spec 17 §5-6).
        admission: Option<AdmissionPolicy> = "admission",
        /// Whether its steps can be shown to another ledger, which holds its money.
        checkable: Option<Checkable> = "checkable",
    }
}
impl Config {
    pub fn of(bytes: &[u8]) -> Read<Self> {
        let c: Self = decode(bytes)?;
        ensure(c.max_fuel >= 1 && (c.checkable.is_none() || c.max_fuel <= CHECKABLE_FUEL))?;
        ensure(c.admission.as_ref().is_none_or(AdmissionPolicy::is_valid))?;
        // What a step elsewhere rests on is judged without what the log says of its people
        ensure(c.fees.as_ref().is_none_or(|f| f.is_valid(c.max_fuel) && c.checkable.is_none()))?;
        Ok(c)
    }
}
record! {
    /// What a fact brings: how it pays, where work costs something; a transaction, whose bytes a step commits to; and what shows the findings among its
    /// statements.
    Payload { pays: Option<Pays> = "pays", evidence: Vec<Rc<[u8]>> = "evidence", transaction: Rc<[u8]> = "transaction", }
}

/// A payload that is worth judging.
pub struct Brought {
    pub pays: Option<Pays>,
    pub transaction: Transaction,
    pub evidence: Vec<Rc<[u8]>>,
    pub named: Named,
    /// What it counts.
    pub fuel: u64,
    /// Of the transaction.
    pub bytes: usize,
}
/// What costs too much by its bytes alone is not decoded, and what does not decode costs its bytes.
pub fn open_payload(max_fuel: u64, fees: Option<&Fees>, payload: &[u8]) -> Result<Brought, (&'static str, u64)> {
    let raw = decode(payload).and_then(|p: Payload| p.pays.as_ref().map_or(Ok(()), Pays::is_formed).map(|()| p));
    let weight = raw.as_ref().map_or(work::of_bytes(payload.len(), &[]), |p| work::of_bytes(p.transaction.len(), &p.evidence));
    if weight > max_fuel {
        return Err(("bounds:exceeded", weight));
    }
    let decoded = raw.and_then(|Payload { pays, evidence, transaction }| {
        ensure(evidence.len() <= MAX_STATEMENTS && evidence.iter().all(|e| e.len() <= MAX_PART_BYTES))?;
        let (bytes, transaction) = (transaction.len(), decode_part::<Transaction>(&transaction)?);
        let named = Named::of(&transaction.intent.body, looked_up(&transaction.intent.body, &evidence), fees.zip(pays.as_ref()));
        let fuel = work::count(&transaction.intent.body, bytes, &evidence) + pays.as_ref().map_or(0, Pays::work);
        Ok(Brought { pays, named, fuel, transaction, evidence, bytes })
    });
    decoded.map_err(|_| ("codec:invalid_cbor", weight))
}
/// What follows from a payload alone, whatever its bytes are.
pub struct Bound {
    /// The most it can count.
    pub fuel: u64,
    /// The most memory it can take, in bytes, with every node it may need.
    pub room: u64,
    /// The topics it can reach.
    pub uses: Uses,
    /// Whose signatures it holds beside its author's.
    pub signers: BTreeSet<Id>,
}
pub fn bound(max_fuel: u64, fees: Option<&Fees>, payload: &[u8]) -> Bound {
    match open_payload(max_fuel, fees, payload) {
        Err((_, fuel)) => Bound { fuel, room: size::room(payload.len() as u64, 0), uses: Uses::default(), signers: BTreeSet::new() },
        Ok(x) => {
            let b = &x.transaction.intent.body;
            Bound {
                fuel: x.fuel,
                room: size::room(work::brings(b, payload.len()), size::most_rows(b, x.named.looks.len()) + if x.pays.is_some() { fees::ROWS } else { 0 }),
                uses: x.named.uses,
                signers: signers(&x.transaction, &x.evidence).into_iter().chain(x.pays.iter().filter_map(|p| p.agreed.as_ref()).map(|a| a.by)).collect(),
            }
        }
    }
}
fn uses_of(x: &Result<Brought, (&'static str, u64)>) -> Uses {
    x.as_ref().map_or_else(|_| Uses::default(), |x| x.named.uses.clone())
}

/// What a fact comes to.
struct Judged {
    code: crate::state::Code,
    stage: u8,
    fuel: u64,
    /// The hash of the transaction's body, for its author.
    answer: Vec<u8>,
    /// Whether it is refused for good.
    lasts: bool,
    writes: Writes,
}
fn refused(code: &'static str, stage: u8, fuel: u64) -> Judged {
    Judged { lasts: lasts(code, stage), code: code.into(), stage, fuel, answer: Vec::new(), writes: Writes::default() }
}

/// A ledger at its place, with its rules.
struct Ledger {
    place: Place,
    config: Config,
    /// What these rules are known by.
    rules: Id,
}
impl Ledger {
    fn state<'a>(&'a self, tables: &'a dyn Tables) -> State<'a> {
        State { log_id: &self.place.log_id, domain_id: &self.place.domain_id, tables }
    }
    fn call<'a>(&'a self, x: &'a Brought, fact: &'a Fact, findings: Option<Findings<'a>>) -> Call<'a> {
        let t = &x.transaction;
        Call {
            effective_time_ms: fact.at_ms,
            author: fact.author.as_ref(),
            rules: &self.rules,
            programs: self.config.programs,
            max_fuel: self.config.max_fuel,
            statements: &t.statements,
            shown: &fact.shown,
            findings,
            named: &x.named,
            bytes: x.bytes,
            checkable: self.config.checkable.is_some(),
            admission: self.config.admission.as_ref(),
            fuel: x.fuel,
        }
    }
    /// Judges one fact on these tables. The same for a replica and for whoever is shown the step.
    fn judge(&self, tables: &dyn Tables, x: &Result<Brought, (&'static str, u64)>, fact: &Fact, host: &impl Host) -> Rule<Judged> {
        let x = match x {
            Ok(x) => x,
            Err((code, fuel)) => return Ok(refused(code, 0, *fuel)),
        };
        if let Some(Checkable { home }) = &self.config.checkable {
            let fuel = x.fuel;
            // No finding stands there: a transaction that rests on one could not be judged elsewhere without its evidence
            if !x.evidence.is_empty() {
                return Ok(refused("finding:mismatch", 1, fuel));
            }
            // And of its home nothing is taken that the home could not look up later
            let bad_home_row = fact.shown.iter().filter(|p| home.matches(&p.of)).flat_map(|p| &p.rows).any(|row| {
                row.value.is_none() || !matches!(parse_tree_row(&row.path), Some((Topic::Account(_), Table::State, _)))
            });
            if bad_home_row {
                return Ok(refused("import:not_checkable", 1, fuel));
            }
        }
        let holds = |finding: &[u8], evidence: &[u8], here: &State| finding_holds(finding, evidence, here, host);
        let findings = self.config.checkable.is_none().then_some(Findings { evidence: &x.evidence, holds: &holds });
        let (intent, call) = (&x.transaction.intent, self.call(x, fact, findings));
        let Entered { code, stage, fuel, tx_id, lasts, writes } =
            fees::enter(&self.state(tables), intent, &call, self.config.fees.as_ref(), x.pays.as_ref(), fact.right.as_ref(), host).map_err(Stop::Fault)?;
        Ok(Judged { code, stage, fuel, answer: tx_id.map_or_else(Vec::new, |id| id.to_vec()), lasts, writes })
    }
    /// Asks for all that judging a fact is known to need. False if there may be more to ask for once it came.
    fn gather(&self, topics: &Topics, x: &Brought, fact: &Fact, asked: &Asked) -> Rule<bool> {
        let t = &x.transaction;
        // What is refused by its form reads nothing
        match syntax(&self.state(topics), &t.intent, &self.call(x, fact, None)) {
            Ok(_) => {}
            Err(Stop::Refused(_)) => return Ok(true),
            Err(stop) => return Err(stop),
        }
        let uses = &x.named.uses;
        let seen = Seen { topics, wanted: RefCell::new(BTreeSet::new()) };
        let state = self.state(&seen);
        let mut rows = size::named_rows(&state, &t.intent.body, &x.named);
        if let Some((fees, pays)) = self.config.fees.as_ref().zip(x.pays.as_ref()) {
            rows.extend(fees::rows(fees, pays, uses));
        }
        // Where nobody looks what is there, nothing is needed either
        for key in rows.iter().filter(|(topic, ..)| uses.sees(topic) || topics.sees(topic)) {
            seen.there(key)?;
        }
        self.signatures(x, &x.named.tx_id, asked)?;
        // Signatures come all at once, but behind a node there may be another
        let lacking = seen.wanted.into_inner();
        let there = lacking.is_empty();
        asked.wanted.borrow_mut().nodes.extend(lacking);
        Ok(there)
    }
    /// Asks for every signature that the transaction relies on, right or not.
    fn signatures(&self, x: &Brought, tx: &Id, asked: &Asked) -> Rule<()> {
        let t = &x.transaction;
        let ask = |by: &Id, message: &[u8], signature: &[u8]| match asked.verify(by, message, signature) {
            Ok(_) | Err(Stop::Fault(Fault::Asked)) => Ok(()),
            Err(stop) => Err(stop),
        };
        let b = &t.intent.body;
        let own = signed_payload(&b.log_id, &b.domain_id, tx);
        for (who, signature) in b.signers.iter().zip(&t.intent.signatures) {
            if let Some(signature) = signature {
                ask(who, &own, signature)?;
            }
        }
        let statements = t.statements.iter().map(|s| (s.core.digest(), &s.core.signers, &s.signatures)).filter(|(digest, ..)| b.statements.contains(digest));
        for (message, signers, signatures) in statements {
            for (who, signature) in signers.iter().zip(signatures) {
                ask(who, &message, signature)?;
            }
        }
        if let Some((pays, agreed)) = x.pays.as_ref().and_then(|p| Some((p, p.agreed.as_ref()?))) {
            ask(&agreed.by, &agreed.message(&self.place.log_id, &self.place.domain_id, tx, pays), &agreed.signature)?;
        }
        Ok(())
    }
}
/// Topics of which not everything is there yet: what is not counts as nothing, and is noted.
struct Seen<'a> {
    topics: &'a Topics,
    wanted: RefCell<BTreeSet<(Topic, Id)>>,
}
impl Seen<'_> {
    fn there(&self, (topic, table, key): &Key) -> Rule<bool> {
        let lacking = self.topics.tree(topic)?.lacking(*table, key)?;
        let there = lacking.is_empty();
        self.wanted.borrow_mut().extend(lacking.into_iter().map(|digest| (*topic, digest)));
        Ok(there)
    }
}
impl Tables for Seen<'_> {
    fn get(&self, key: &Key) -> Rule<Option<Vec<u8>>> {
        if self.there(key)? { self.topics.get(key) } else { Ok(None) }
    }
    fn size_of(&self, key: &Key) -> Rule<Option<usize>> {
        if self.there(key)? { self.topics.size_of(key) } else { Ok(None) }
    }
}

struct Signed {
    by: Id,
    message: Vec<u8>,
    signature: Vec<u8>,
}
/// A question to another module. `held`: its bytes and the most work it may take, for the program of a thing.
struct Put {
    module: Id,
    held: Option<(Rc<[u8]>, u32)>,
    message: Vec<u8>,
}
impl Put {
    /// What it is known by.
    fn id(module: &Id, units: Option<u32>, message: &[u8]) -> Id {
        sha256(&[&module[..], &encode(&units), message].concat())
    }
}
/// What the host is asked for next.
#[derive(Default)]
struct Wanted {
    nodes: BTreeSet<(Topic, Id)>,
    signatures: Vec<Signed>,
    /// With the number of the fact that asks: other ledgers' rules it may ask only if it declares them.
    asks: Vec<(usize, Put)>,
}
impl Wanted {
    fn len(&self) -> usize {
        self.nodes.len() + self.signatures.len() + self.asks.len()
    }
}
/// What the host has said in this call, and what it is still to say.
#[derive(Default)]
struct Asked {
    signatures: BTreeMap<Vec<u8>, Vec<(Signed, bool)>>,
    answers: BTreeMap<Id, Option<Vec<u8>>>,
    /// The programs of things that the host has by now. It keeps them until the call ends.
    given: BTreeSet<Id>,
    /// The fact that is judged now, by its number in the call.
    fact: Cell<usize>,
    wanted: RefCell<Wanted>,
    /// What was given for them was not these nodes.
    wrong: BTreeSet<(Topic, Id)>,
}
impl Host for Asked {
    fn verify(&self, by: &Id, message: &[u8], signature: &[u8]) -> Rule<bool> {
        let same = |s: &Signed| s.message == message && s.by == *by && s.signature == signature;
        if let Some((_, good)) = self.signatures.get(message).into_iter().flatten().find(|(s, _)| same(s)) {
            return Ok(*good);
        }
        let wanted = &mut self.wanted.borrow_mut().signatures;
        if !wanted.iter().any(same) {
            wanted.push(Signed { by: *by, message: message.into(), signature: signature.into() });
        }
        Err(Stop::Fault(Fault::Asked))
    }
    fn ask(&self, module: &Module, message: &[u8]) -> Rule<Option<Vec<u8>>> {
        let (id, held) = match module {
            Module::Rules(id) => (*id, None),
            Module::Held { id, bytes, units } => (*id, Some((bytes.clone(), *units))),
        };
        if let Some(said) = self.answers.get(&Put::id(&id, held.as_ref().map(|(_, units)| *units), message)) {
            return Ok(said.clone());
        }
        self.wanted.borrow_mut().asks.push((self.fact.get(), Put { module: id, held, message: message.into() }));
        Err(Stop::Fault(Fault::Asked))
    }
}

names! { Trace { Edits = "edits", Evidence = "evidence", } }
/// What one fact did to its topics, for whoever signs that or shows it.
struct Traced {
    keys: Option<Vec<u8>>,
    evidence: Option<Vec<u8>>,
}
struct Run {
    facts: Vec<(Fact, Result<Brought, (&'static str, u64)>)>,
    /// How many are judged, and how many of the others are known to have what they need.
    at: usize,
    loaded: usize,
    trace: Option<Trace>,
    neighbours: bool,
    /// Whether the states after each fact are wanted, so that each makes edits of its own.
    each: bool,
    /// The topics of the fact whose edits are still to come, with those it wrote and did not only add to.
    pending: Option<Uses>,
    /// By fact.
    adds: Vec<Vec<(usize, Vec<u8>)>>,
    roots: Vec<Vec<(usize, Option<Id>)>>,
    traced: Vec<Traced>,
}
impl Run {
    fn singly(&self) -> bool {
        self.each || self.trace.is_some()
    }
}
/// What a call is about, until it ends.
enum Open {
    Run(Box<Ledger>, Run),
    /// The adds that go into its one topic.
    Merge(Vec<Add>),
    /// The first states are written, and their nodes are to be given.
    Start,
    Judge(Box<Judging>),
    Query(Box<Ledger>, Vec<query::Question>),
    Changes(query::Following),
}
struct Judging {
    ledger: Ledger,
    fact: Fact,
    brought: Result<Brought, (&'static str, u64)>,
    names: Vec<Topic>,
    topics: Topics,
    keys: Option<StepKeys>,
    /// Ready to be judged, once it is asked.
    ready: bool,
}

/// The program. One instance is for one set of keys at a time.
#[derive(Default)]
pub struct Program {
    topics: Topics,
    /// Those of the open call, in the order of the host, which knows each by its number.
    given: Vec<Given>,
    /// The nodes that this call made so far.
    nodes: Vec<NewNode>,
    /// The topics that the edit which is being made has reached, with its keys there.
    edited: BTreeMap<Topic, Option<EditKeys>>,
    open: Option<Open>,
    asked: Asked,
}
/// Why there is no answer yet, or none at all.
enum No {
    Message,
    Config,
    Interface,
    Stop(Stop),
}
impl From<Malformed> for No {
    fn from(_: Malformed) -> Self {
        Self::Message
    }
}
impl From<Stop> for No {
    fn from(stop: Stop) -> Self {
        Self::Stop(stop)
    }
}
type Answer = Result<Vec<u8>, No>;

fn place_and_module(f: &mut Fields) -> Read<(Place, Id)> {
    f.map("place", |p| {
        let place = Place { log_id: p.get("log")?, domain_id: p.get::<DomainId>("domain")?, creator: p.get("creator")? };
        let module = p.get::<Id>("module")?;
        Ok((place, module))
    })
}
fn ledger_of(f: &mut Fields) -> Result<Ledger, No> {
    let ((place, module), written) = (place_and_module(f)?, f.bytes("config")?);
    let config = Config::of(written).map_err(|_| No::Config)?;
    let rules = rules_hash(&encode(&LedgerRules { log_id: place.log_id, config: written.into(), module, domain_id: place.domain_id.clone() }));
    Ok(Ledger { place, config, rules })
}
/// The number of the key that a call writes with, if the state is private.
fn key_of(f: &mut Fields) -> Read<Option<u32>> {
    f.some("stateKey")
}
/// A topic as a call names it. `write`: the number of the key to write with, for a call that writes.
fn topic_of(f: &mut Fields, write: Option<Option<u32>>) -> Read<Given> {
    let topic = Topic::read(f.text("name")?).ok_or(Malformed)?;
    let unseen = f.some("unseen")?.unwrap_or(false);
    let root = f.some("root")?;
    let all = f.maps("keys", |k| Ok((k.get::<u32>("number")?, layout::Key { secret: k.get("secret")?, inside: k.get("inside")? })))?;
    ensure(all.windows(2).all(|w| w[0].0 < w[1].0) && !(unseen && (root.is_some() || !all.is_empty())))?;
    let write = write.unwrap_or_else(|| all.last().map(|(n, _)| *n));
    ensure(unseen || all.is_empty() == write.is_none())?;
    let keys = write.filter(|_| !unseen).map(|write| StateKeys { all, write });
    Ok(Given { topic, root, keys, unseen })
}
fn topics_of(f: &mut Fields, write: Option<Option<u32>>) -> Read<Vec<Given>> {
    let all = f.maps("topics", |t| topic_of(t, write))?;
    ensure(all.iter().map(|g| g.topic).collect::<BTreeSet<_>>().len() == all.len())?;
    Ok(all)
}
fn fact_of(f: &mut Fields, max_fuel: u64, fees: Option<&Fees>) -> Read<(Fact, Result<Brought, (&'static str, u64)>)> {
    let (id, at_ms, author, (shown, right)) = (f.get("id")?, f.get("atMs")?, f.some("author")?, read_shown_parts(f)?);
    let fact = Fact { at_ms, id, author, shown, right };
    // What its author declares. The host gives no verdict of another module, and this program asks for what is shown and lets the host say so
    f.raw("content");
    Ok((fact, payload_of(f, max_fuel, fees)?))
}
/// Nothing that this program takes is proved beside its payload.
fn payload_of(f: &mut Fields, max_fuel: u64, fees: Option<&Fees>) -> Read<Result<Brought, (&'static str, u64)>> {
    let (payload, seal) = (f.bytes("payload")?, f.bytes("seal")?);
    Ok(if seal.is_empty() { open_payload(max_fuel, fees, payload) } else { Err(("codec:invalid_cbor", work::of_bytes(payload.len() + seal.len(), &[]))) })
}

fn require_time(last: u64, now: u64) -> Rule<()> {
    if now < last { Err(Stop::Fault(Fault::Time)) } else { Ok(()) }
}

impl Program {
    /// Answers one message.
    pub fn call(&mut self, message: &[u8]) -> Vec<u8> {
        let named = |code| Map::of("fault").text("code", code).encode();
        match self.take(message) {
            Ok(answer) => answer,
            Err(No::Stop(Stop::Refused(code))) => {
                self.open = None;
                Map::of("refused").text("code", &code).encode()
            }
            Err(no) => {
                // Nobody can tell what is left of it
                *self = Self::default();
                match no {
                    No::Config => named("config"),
                    No::Interface => named("interface"),
                    No::Stop(Stop::Fault(f)) => fault(&f),
                    _ => named("message"),
                }
            }
        }
    }
    fn take(&mut self, message: &[u8]) -> Answer {
        let mut f = Fields::open(message)?;
        let kind = f.text("kind")?;
        if kind != "more" && kind != "next" {
            self.open = None;
            self.given.clear();
            self.nodes.clear();
            self.edited.clear();
            self.asked = Asked::default();
            if self.topics.size() > MAX_KEPT {
                self.topics = Topics::default();
            }
        }
        match kind {
            "about" => {
                f.end()?;
                let texts = |t: &&str, out: &mut Vec<u8>| crate::cbor::write_text(out, t);
                let adopt = |(module, how): &(Id, &str), out: &mut Vec<u8>| Map::new().bytes("module", module).text("how", how).write(out);
                Ok(Map::of("about").list("interfaces", &INTERFACES, texts).list("adopts", &ADOPTS, adopt).number("guard", GUARD).value("approves", &true).encode())
            }
            "adopt" => {
                let ((_place, current_module), new_config_bytes) = (place_and_module(&mut f)?, f.bytes("config")?);
                let write = key_of(&mut f)?;
                let from: Id = f.get("from")?;
                let was_config_bytes = f.bytes("was")?;
                let given = f.map("topic", |t| topic_of(t, Some(write)))?;
                let so = f.raw("so");
                let trace: Option<Trace> = f.some("trace")?;
                f.end()?;
                ensure(!given.unseen)?;
                let adopted = from == current_module || ADOPTS.iter().any(|(m, how)| *m == from && *how == "same");
                if !adopted || so.is_some() {
                    return Err(Stop::Refused("PROGRAM_NOT_ADOPTED".into()).into());
                }
                let Ok(new_cfg) = Config::of(new_config_bytes) else {
                    return Err(Stop::Refused("PROGRAM_NOT_ADOPTED".into()).into());
                };
                let Ok(was_cfg) = Config::of(was_config_bytes) else {
                    return Err(Stop::Refused("PROGRAM_NOT_ADOPTED".into()).into());
                };
                if was_cfg.checkable != new_cfg.checkable {
                    return Err(Stop::Refused("PROGRAM_NOT_ADOPTED".into()).into());
                }
                // For `same` adoption, the topic's state root passes through unchanged.
                let roots = [(0usize, given.root)];
                let answer = Map::of("done")
                    .put("topics", |out| write_roots(&roots, out))
                    .put("nodes", |out| write_nodes(&[], out));
                let answer = if let Some(trace) = trace {
                    let evidence = (trace == Trace::Evidence).then(|| write_evidence(&[(None, Vec::new())]));
                    let one = |_: &(), out: &mut Vec<u8>| Map::new().maybe("witness", evidence.as_deref()).write(out);
                    answer.list("trace", &[()], one)
                } else {
                    answer
                };
                Ok(answer.encode())
            }
            "bound" => {
                let ledger = ledger_of(&mut f)?;
                let max = ledger.config.max_fuel;
                let fees = ledger.config.fees.as_ref();
                let facts = f.maps("facts", |f| {
                    let (payload, seal) = (f.bytes("payload")?, f.bytes("seal")?);
                    let bytes = payload.len() + seal.len();
                    Ok(if seal.is_empty() { bound(max, fees, payload) } else { Bound { fuel: work::of_bytes(bytes, &[]), room: size::room(bytes as u64, 0), uses: Uses::default(), signers: BTreeSet::new() } })
                })?;
                f.end()?;
                let one = |Bound { fuel, room, uses, signers }: &Bound, out: &mut Vec<u8>| {
                    let uses: Vec<_> = uses.told().collect();
                    let uses = Map::new().number("fuel", *fuel).number("room", *room).list("uses", &uses, |used, out| {
                        crate::cbor::head(out, 4, if used.turn > 0 { 3 } else { 2 });
                        crate::cbor::write_text(out, &used.name);
                        crate::cbor::write_text(out, used.how);
                        if used.turn > 0 {
                            crate::cbor::head(out, 0, used.turn);
                        }
                    });
                    let signers: Vec<&Id> = signers.iter().collect();
                    uses.list("signers", &signers, |id, out| crate::cbor::write_bytes(out, *id)).write(out);
                };
                Ok(Map::of("bounds").list("facts", &facts, one).encode())
            }
            "start" => {
                let ledger = ledger_of(&mut f)?;
                let (genesis, write) = (f.bytes("genesis")?, key_of(&mut f)?);
                let asks = !f.has("topics");
                let given = topics_of(&mut f, Some(write))?;
                f.end()?;
                let rows = start(&ledger.place, genesis)?;
                let names: BTreeSet<Topic> = rows.keys().map(|(topic, ..)| *topic).collect();
                if asks {
                    let names: Vec<Topic> = names.into_iter().collect();
                    return Ok(Map::of("topics").list("names", &names, |topic, out| crate::cbor::write_text(out, &topic.name())).encode());
                }
                ensure(given.iter().map(|g| g.topic).eq(names) && given.iter().all(|g| g.root.is_none() && !g.unseen))?;
                self.go(given)?;
                self.topics.write(Writes { rows: rows.into_iter().map(|(key, row)| (key, Some(row))).collect(), ..Writes::default() })?;
                self.open = Some(Open::Start);
                self.on()
            }
            "run" => {
                let ledger = Box::new(ledger_of(&mut f)?);
                let write = key_of(&mut f)?;
                let given = topics_of(&mut f, Some(write))?;
                let facts = f.maps("facts", |f| fact_of(f, ledger.config.max_fuel, ledger.config.fees.as_ref()))?;
                // Else what has run out could be used again
                let mut last = f.get("sinceMs")?;
                for (fact, _) in &facts {
                    require_time(last, fact.at_ms)?;
                    last = fact.at_ms;
                }
                let (each, trace, neighbours) = (f.get("each")?, f.some("trace")?, f.some("neighbours")?.unwrap_or(false));
                f.end()?;
                // What only gets something without anybody looking has no root that a step could tell
                if let Some(g) = given.iter().find(|g| g.unseen && trace.is_some()) {
                    return Err(Stop::Fault(Fault::Topic(g.topic.name())).into());
                }
                self.go(given)?;
                let run = Run {
                    facts, at: 0, loaded: 0, trace, neighbours, each, pending: None, adds: Vec::new(), roots: Vec::new(), traced: Vec::new(),
                };
                self.open = Some(Open::Run(ledger, run));
                self.on()
            }
            "merge" => {
                ledger_of(&mut f)?;
                let write = key_of(&mut f)?;
                let given = f.map("topic", |t| topic_of(t, Some(write)))?;
                let adds = f.list("adds", |r| read_add(r.bytes()?))?;
                f.end()?;
                ensure(!given.unseen)?;
                self.go(Vec::from([given]))?;
                self.open = Some(Open::Merge(adds));
                self.on()
            }
            "judge" => {
                let ledger = ledger_of(&mut f)?;
                let given = topics_of(&mut f, None)?;
                let (fact, brought) = f.map("fact", |f| fact_of(f, ledger.config.max_fuel, ledger.config.fees.as_ref()))?;
                let (evidence, keys, committed) = (f.bytes("evidence")?, f.maybe_bytes("editKeys")?, f.some::<Id>("committed")?);
                f.end()?;
                ensure(given.iter().all(|g| !g.unseen && g.keys.is_none()))?;
                let none = || Ok(verdict(&Verdict::None));
                let names: Vec<Topic> = given.iter().map(|g| g.topic).collect();
                let Ok(shown) = read_evidence(evidence) else { return none() };
                // Only what the fact itself names, each with what is shown of it
                if shown.len() != names.len() || !uses_of(&brought).iter().map(|(topic, _)| *topic).eq(names.iter().copied()) {
                    return none();
                }
                // Whoever signed the step committed to these keys, or this says nothing about them
                let keys = match keys.map(StepKeys::read).transpose() {
                    Ok(read) if keys.map(keys_hash) == committed => read,
                    _ => return none(),
                };
                let mut trees = Vec::with_capacity(names.len());
                for (g, (witness, long)) in given.iter().zip(shown) {
                    // Every part of a witness takes a byte at least
                    let most = witness.map_or(0, <[u8]>::len);
                    let Some(tree) = Tree::shown(g.root.as_ref(), witness, long, Limits { bytes: most, nodes: most })? else { return none() };
                    trees.push((g.topic, tree));
                }
                let topics = Topics::shown(trees);
                self.open = Some(Open::Judge(Box::new(Judging { ledger, fact, brought, names, topics, keys, ready: false })));
                self.on()
            }
            "query" => {
                let ledger = Box::new(ledger_of(&mut f)?);
                let given = topics_of(&mut f, None)?;
                if f.text("interface")? != query::READ {
                    return Err(No::Interface);
                }
                let asked = decode(f.bytes("ask")?).map_err(|_| No::Interface)?;
                f.end()?;
                ensure(given.iter().all(|g| !g.unseen))?;
                self.go(given)?;
                self.open = Some(Open::Query(ledger, asked));
                self.on()
            }
            "changes" => {
                ledger_of(&mut f)?;
                let (from, given) = (f.some("from")?, f.map("topic", |t| topic_of(t, None))?);
                if f.text("interface")? != query::ROWS {
                    return Err(No::Interface);
                }
                f.end()?;
                ensure(!given.unseen)?;
                let following = query::Following::new(given.topic, from, given.root);
                self.go(Vec::from([given]))?;
                self.open = Some(Open::Changes(following));
                self.on()
            }
            "more" => {
                self.heard(&mut f)?;
                f.end()?;
                self.on()
            }
            "next" => {
                f.end()?;
                self.next()
            }
            _ => Err(No::Message),
        }
    }

    /// Goes to the states of these topics, on what is here of them if the keys are the same.
    fn go(&mut self, given: Vec<Given>) -> Rule<()> {
        self.given = given;
        self.topics.go(&self.given)
    }
    /// The number that the host knows a topic by.
    fn number(&self, topic: &Topic) -> Rule<usize> {
        self.given.iter().position(|g| g.topic == *topic).ok_or_else(|| Stop::Fault(Fault::Topic(topic.name())))
    }

    /// Takes in what was asked for, each list in its order.
    fn heard(&mut self, f: &mut Fields) -> Result<(), No> {
        let wanted = self.asked.wanted.take();
        ensure(self.open.is_some() && wanted.len() > 0)?;
        // No row of this ledger names a content of its own, so a node that is given with some is not the one that was asked for
        let nodes = f.maps("nodes", |n| Ok((n.bytes("bytes")?, n.raw("content").is_none())))?;
        let signatures = f.list("signatures", |r| r.boolean())?;
        let asks = f.list("asks", |r| Ok(if r.some() { Some(r.bytes()?.to_vec()) } else { None }))?;
        ensure(nodes.len() == wanted.nodes.len() && signatures.len() == wanted.signatures.len() && asks.len() == wanted.asks.len())?;
        self.asked.wrong.clear();
        for ((topic, digest), (bytes, bare)) in wanted.nodes.into_iter().zip(nodes) {
            if !bare || !self.topics.tree_mut(&topic)?.load(&digest, bytes)? {
                self.asked.wrong.insert((topic, digest));
            }
        }
        for (signed, good) in wanted.signatures.into_iter().zip(signatures) {
            self.asked.signatures.entry(signed.message.clone()).or_default().push((signed, good));
        }
        for ((_, Put { module, held, message }), said) in wanted.asks.into_iter().zip(asks) {
            self.asked.answers.insert(Put::id(&module, held.map(|(_, units)| units), &message), said);
        }
        Ok(())
    }
    /// Asks for what is still wanted.
    fn needs(&mut self) -> Answer {
        let wrong = core::mem::take(&mut self.asked.wrong);
        let mut wanted = self.asked.wanted.borrow_mut();
        while wanted.nodes.len() > MAX_NEEDS {
            wanted.nodes.pop_last();
        }
        ensure(wanted.len() > 0)?;
        let mut nodes = Vec::with_capacity(wanted.nodes.len());
        for (topic, digest) in &wanted.nodes {
            nodes.push((self.number(topic)?, *digest, self.topics.tree(topic)?.place_of(digest), wrong.contains(&(*topic, *digest))));
        }
        let answer = Map::of("needs").some("nodes", &nodes, |(topic, digest, place, wrong), out| {
            let need = Map::new().number("topic", *topic as u64).bytes("digest", digest);
            let need = if let Some((from, at)) = place { need.bytes("from", from).number("at", u64::from(*at)) } else { need };
            if *wrong { need.value("wrong", &true) } else { need }.write(out);
        });
        let answer = answer.some("signatures", &wanted.signatures, |s, out| {
            Map::new().bytes("by", &s.by).bytes("message", &s.message).bytes("signature", &s.signature).write(out);
        });
        let mut modules = Vec::new();
        for (_, Put { module, held, .. }) in &wanted.asks {
            modules.extend(held.as_ref().filter(|_| self.asked.given.insert(*module)).map(|(bytes, _)| bytes));
        }
        let answer = answer.some("modules", &modules, |bytes, out| crate::cbor::write_bytes(out, bytes));
        Ok(answer.some("asks", &wanted.asks, |(fact, Put { module, held, message }), out| {
            let ask = Map::new().number("fact", *fact as u64).bytes("module", module).bytes("message", message);
            if let Some((_, units)) = held { ask.number("instructions", u64::from(*units) * work::UNIT) } else { ask }.write(out);
        }).encode())
    }
    /// An answer, or what it takes to give one.
    fn or_needs<T>(&mut self, x: Rule<T>) -> Result<Result<T, Vec<u8>>, No> {
        match x {
            Ok(x) => Ok(Ok(x)),
            Err(Stop::Fault(Fault::Missing(Some(topic), digest))) => {
                self.asked.wanted.borrow_mut().nodes.insert((topic, digest));
                self.needs().map(Err)
            }
            Err(Stop::Fault(Fault::Asked)) => self.needs().map(Err),
            Err(stop) => Err(No::Stop(stop)),
        }
    }

    /// Goes on with the open call as far as it gets without judging.
    fn on(&mut self) -> Answer {
        let mut open = self.open.take().ok_or(No::Message)?;
        let answer = match &mut open {
            Open::Run(ledger, run) => {
                // While a step is noted nothing else may be looked at
                if run.pending.is_none() {
                    self.load(ledger, run)?;
                }
                if self.asked.wanted.borrow().len() > 0 { self.needs() } else { Ok(Map::of("ready").encode()) }
            }
            Open::Merge(adds) => {
                let topic = self.given.first().ok_or(No::Message)?.topic;
                let lacking = self.lacking(&topic, adds)?;
                if lacking.is_empty() {
                    let rows = added(&self.topics, &topic, adds)?;
                    self.topics.write(Writes { rows, ..Writes::default() })?;
                    self.open = Some(Open::Start);
                    return self.on();
                }
                self.asked.wanted.borrow_mut().nodes = lacking;
                self.needs()
            }
            Open::Start => {
                let committed = self.commit(false);
                match self.or_needs(committed)? {
                    Ok(_) => return Ok(self.made().encode()),
                    Err(needs) => Ok(needs),
                }
            }
            Open::Judge(j) => {
                if !j.ready {
                    if let Ok(x) = &j.brought {
                        // It has all of the state it will get
                        j.ledger.gather(&j.topics, x, &j.fact, &self.asked).or_else(shown_too_little)?;
                        self.asked.wanted.borrow_mut().nodes.clear();
                    }
                    j.ready = true;
                }
                if self.asked.wanted.borrow().len() > 0 { self.needs() } else { Ok(Map::of("ready").encode()) }
            }
            Open::Query(ledger, questions) => {
                let seen = Seen { topics: &self.topics, wanted: RefCell::new(BTreeSet::new()) };
                let answers = query::answers(&ledger.state(&seen), &ledger.config, questions)?;
                let lacking = seen.wanted.into_inner();
                if lacking.is_empty() {
                    return Ok(Map::of("answer").bytes("bytes", &answers).encode());
                }
                self.asked.wanted.borrow_mut().nodes = lacking;
                self.needs()
            }
            Open::Changes(following) => {
                match following.part(self.topics.tree_mut(&following.topic)?)? {
                    Ok(part) => Ok(part),
                    Err(lacking) => {
                        self.asked.wanted.borrow_mut().nodes = lacking.into_iter().map(|digest| (following.topic, digest)).collect();
                        self.needs()
                    }
                }
            }
        }?;
        self.open = Some(open);
        Ok(answer)
    }
    /// What has to be loaded to put these into a topic.
    fn lacking(&self, topic: &Topic, adds: &[Add]) -> Rule<BTreeSet<(Topic, Id)>> {
        let seen = Seen { topics: &self.topics, wanted: RefCell::new(BTreeSet::new()) };
        for add in adds {
            let (table, key) = match add {
                Add::Row(table, key, _) => (*table, key.clone()),
                Add::Money(asset, _) => (Table::Balances, asset.to_vec()),
            };
            seen.there(&(*topic, table, key))?;
        }
        Ok(seen.wanted.into_inner())
    }
    /// Makes one edit in each topic that was written to, takes in the new nodes, and gives the keys of the edits if they are asked for. If parts are missing, this can be
    /// done again once they are there: what is already edited stays so.
    fn commit(&mut self, keys_too: bool) -> Rule<BTreeMap<Topic, Option<EditKeys>>> {
        let mut missing = None;
        for (at, g) in self.given.iter().enumerate() {
            let Ok(tree) = self.topics.tree_mut(&g.topic) else { continue };
            if !tree.has_changed() && !tree.owes_nodes() {
                continue;
            }
            let mut commit = || {
                let keys = if tree.has_changed() { Some(tree.commit(keys_too)?) } else { None };
                Ok((keys, tree.nodes()))
            };
            let nodes = within(&g.topic, commit()).and_then(|(keys, nodes)| {
                self.edited.extend(keys.map(|keys| (g.topic, keys)));
                within(&g.topic, nodes)
            });
            match nodes {
                Err(stop @ Stop::Fault(Fault::Missing(Some(topic), digest))) => {
                    self.asked.wanted.borrow_mut().nodes.insert((topic, digest));
                    missing = Some(stop);
                }
                nodes => {
                    let before = self.nodes.len();
                    self.nodes.extend(nodes?.into_iter().map(|node| NewNode { topic: at, before, node }));
                }
            }
        }
        missing.map_or_else(|| Ok(core::mem::take(&mut self.edited)), Err)
    }
    /// What this call made of its topics.
    fn made(&self) -> Map {
        let seen = self.given.iter().enumerate().filter_map(|(at, g)| Some((at, self.topics.tree(&g.topic).ok()?.root())));
        let roots: Vec<(usize, Option<Id>)> = seen.collect();
        Map::of("done").put("topics", |out| write_roots(&roots, out)).put("nodes", |out| write_nodes(&self.nodes, out))
    }
    /// Collects what the facts that are not judged yet are known to need.
    fn load(&mut self, ledger: &Ledger, run: &mut Run) -> Result<(), No> {
        run.loaded = run.loaded.max(run.at);
        let mut whole = true;
        for (fact, x) in &run.facts[run.loaded..] {
            let there = match x {
                Ok(x) => ledger.gather(&self.topics, x, fact, &self.asked)?,
                Err(_) => true,
            };
            whole &= there;
            if whole {
                run.loaded += 1;
            }
        }
        Ok(())
    }

    fn next(&mut self) -> Answer {
        ensure(self.asked.wanted.borrow().len() == 0)?;
        let mut open = self.open.take().ok_or(No::Message)?;
        let answer = match &mut open {
            Open::Run(ledger, run) => match self.step(ledger, run)? {
                Some(answer) => answer,
                None => return Ok(self.done(run)),
            },
            Open::Judge(j) => match self.verdict(j)? {
                Ok(v) => return Ok(verdict(&v)),
                Err(needs) => needs,
            },
            Open::Changes(following) if !following.is_done() => {
                // A long list may need more of the state than an instance has room for
                if self.topics.size() > MAX_KEPT {
                    self.topics = Topics::default();
                    self.topics.go(&self.given)?;
                }
                self.open = Some(open);
                return self.on();
            }
            _ => return Err(No::Message),
        };
        self.open = Some(open);
        Ok(answer)
    }
    /// Judges the next fact. None after the last one, when the states are ready to be given.
    fn step(&mut self, ledger: &Ledger, run: &mut Run) -> Result<Option<Vec<u8>>, No> {
        if let Some(uses) = &run.pending {
            let committed = self.commit(run.trace.is_some());
            let mut keys = match self.or_needs(committed)? {
                Ok(keys) => keys,
                Err(needs) => return Ok(Some(needs)),
            };
            let mut roots = Vec::new();
            for topic in keys.keys().filter(|topic| run.trace.is_some() || uses.how(topic) == Some(How::Write)) {
                roots.push((self.number(topic)?, self.topics.tree(topic)?.root()));
            }
            roots.sort_unstable_by_key(|(at, _)| *at);
            run.roots.push(roots);
            if let Some(trace) = run.trace {
                let of = |(at, (topic, _)): (usize, (&Topic, How))| Some((u32::try_from(at).ok()?, keys.remove(topic)??));
                let keys = StepKeys(uses.iter().enumerate().filter_map(of).collect());
                let mut shown = Vec::new();
                if trace == Trace::Evidence {
                    for (topic, _) in uses.iter() {
                        shown.push(self.topics.tree_mut(topic)?.witness(run.neighbours)?);
                    }
                }
                let evidence = (trace == Trace::Evidence).then(|| write_evidence(&shown));
                run.traced.push(Traced { keys: (!keys.0.is_empty()).then(|| keys.bytes()), evidence });
            }
            run.pending = None;
        }
        let Some((fact, x)) = run.facts.get(run.at) else {
            let committed = self.commit(false);
            return Ok(self.or_needs(committed)?.err());
        };
        let noted = run.trace == Some(Trace::Evidence);
        let uses = uses_of(x);
        if noted {
            for (topic, _) in uses.iter() {
                self.topics.tree_mut(topic)?.record();
            }
        }
        self.asked.fact.set(run.at);
        let topics = &mut self.topics;
        let judged = ledger.judge(topics, x, fact, &self.asked).and_then(|mut j| {
            let writes = core::mem::take(&mut j.writes);
            let mut adds = Vec::new();
            for (topic, all) in &writes.adds {
                let at = self.given.iter().position(|g| g.topic == *topic).ok_or_else(|| Stop::Fault(Fault::Topic(topic.name())))?;
                adds.extend(all.iter().map(|add| (at, write_add(add))));
            }
            topics.write(writes)?;
            Ok((j, adds))
        });
        if judged.is_err() {
            if noted {
                for (topic, _) in uses.iter() {
                    self.topics.tree_mut(topic)?.forget();
                }
            }
            // All that is known by now to be missing, and not one thing after the other
            if let Ok(x) = x {
                ledger.gather(&self.topics, x, fact, &self.asked)?;
            }
        }
        Ok(Some(match self.or_needs(judged)? {
            Err(needs) => needs,
            Ok((j, adds)) => {
                run.at += 1;
                run.adds.push(adds);
                run.pending = run.singly().then_some(uses);
                outcome(&j.code, j.stage, j.fuel, &j.answer, j.lasts)
            }
        }))
    }
    fn done(&self, run: &Run) -> Vec<u8> {
        let add = |(at, add): &(usize, Vec<u8>), out: &mut Vec<u8>| Map::new().number("at", *at as u64).bytes("add", add).write(out);
        let answer = self.made().list("adds", &run.adds, |adds, out| {
            crate::cbor::head(out, 4, adds.len() as u64);
            adds.iter().for_each(|a| add(a, out));
        });
        let answer = if run.each { answer.list("each", &run.roots, |roots, out| write_roots(roots, out)) } else { answer };
        if run.trace.is_none() {
            return answer.encode();
        }
        let trace = |t: &Traced, out: &mut Vec<u8>| {
            let hash = t.keys.as_deref().map(keys_hash);
            let entry = Map::new().maybe("editKeys", hash.as_ref().map(|h| &h[..])).maybe("witness", t.evidence.as_deref());
            entry.maybe("keys", t.keys.as_deref().filter(|_| t.evidence.is_some())).write(out);
        };
        answer.list("trace", &run.traced, trace).encode()
    }

    fn verdict(&mut self, j: &mut Judging) -> Result<Result<Verdict, Vec<u8>>, No> {
        let Judging { ledger, fact, brought, names, topics, keys, .. } = j;
        let judged = ledger.judge(topics, brought, fact, &self.asked).and_then(|mut judged| {
            topics.write(core::mem::take(&mut judged.writes))?;
            let mut roots = Vec::with_capacity(names.len());
            // Nobody signed that a step of a private ledger was taken who committed to no keys. Where all of its topics are new, only whoever has the roots of
            // all others can tell that it is one (judge.rs)
            let private = names.iter().any(|topic| topics.tree(topic).is_ok_and(Tree::is_private));
            for (at, topic) in names.iter().enumerate() {
                let tree = topics.tree_mut(topic)?;
                if tree.has_changed() {
                    let own = keys.as_ref().and_then(|keys| keys.of(at));
                    if private && keys.is_none() {
                        return Ok(Verdict::None);
                    }
                    if keys.is_some() && own.is_none() || !tree.commit_with(own)? {
                        return Ok(Verdict::Keys);
                    }
                }
                roots.push(tree.root());
            }
            Ok(Verdict::Outcome { code: judged.code.into(), stage: stage(judged.stage).into(), fuel: judged.fuel, answer: judged.answer, roots })
        });
        match judged {
            Err(Stop::Fault(Fault::Missing(..))) => Ok(Ok(Verdict::Short)),
            // Rows that no program wrote are no state of a ledger
            Err(Stop::Fault(Fault::State(_) | Fault::Topic(_))) => Ok(Ok(Verdict::None)),
            judged => self.or_needs(judged),
        }
    }
}
/// What a witness lacks shows when it is judged.
fn shown_too_little(stop: Stop) -> Rule<bool> {
    match stop {
        Stop::Fault(Fault::Missing(..) | Fault::State(_) | Fault::Topic(_)) => Ok(true),
        stop => Err(stop),
    }
}
