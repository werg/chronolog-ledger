//! The ledger as a batch program (Spec 11): messages in, messages out. An instance keeps nothing that matters. It may be thrown away at any time, and a
//! new one gives the same answers.
use crate::cbor::{decode, decode_part, encode, ensure, Malformed, Read, MAX_PART_BYTES};
use crate::findings::{Home, Transaction};
use crate::genesis::{start, Place};
use crate::ids::{effect_id, principal_id, sha256, signed_payload, DomainId, Id};
use crate::imports::{ImportSource, ImportedRow, LedgerImport};
use crate::judge::{finding_holds, Fact, ACCEPTED, CHECKABLE_FUEL};
use crate::kernel::{consumption_slot, syntax, transition, Authority, Call, Findings, Outcome, Programs, MAX_STATEMENTS};
use crate::messages::{fault, outcome, read_evidence, read_verdict, stage, verdict, write_evidence, write_nodes, Fields, Map};
use crate::state::{Fault, Host, Rule, State, Stop, Table, Tables, Verdict, Writes};
use crate::tree::{StateKeys, Tree};
use crate::types::ReadOnlyRef;
use crate::{names, quorum, query, record, size, work};
use alloc::{boxed::Box, collections::{BTreeMap, BTreeSet}, rc::Rc, vec::Vec};
use chronolog_tree::{layout, EditKeys, Limits};
use core::cell::RefCell;

/// The instructions of the metered module for each unit that the rules count (`conformance/work.test.ts`).
pub const GUARD: u64 = 2_000;
/// Nodes that may be asked for at once.
const MAX_NEEDS: usize = 1024;
/// Parts of the tree that an instance keeps between calls.
const MAX_KEPT: usize = 300_000;
const INTERFACES: [&str; 3] = [query::READ, query::ROWS, "ledger/transaction/1"];

names! { ConfigFormat { V1 = "chronolog-ledger/config/1", } }
record! { Checkable { home: Home = "home", } }
record! {
    /// What a binding says of its ledger (Spec 05 §5).
    Config {
        format: ConfigFormat = "format",
        max_fuel: u64 = "maxFuel",
        sources: Vec<ImportSource> = "sources",
        programs: Programs = "programs",
        /// Whether its steps can be shown to another ledger, which holds its money.
        checkable: Option<Checkable> = "checkable",
    }
}
impl Config {
    pub fn read_for(bytes: &[u8], place: &Place) -> Read<Self> {
        let c: Self = decode(bytes)?;
        ensure(c.max_fuel >= 1 && (c.checkable.is_none() || c.max_fuel <= CHECKABLE_FUEL))?;
        ensure(c.sources.windows(2).all(|w| encode(&w[0]) < encode(&w[1])))?;
        ensure(!c.sources.iter().any(|s| s.log_id == place.log_id && s.domain_id == place.domain_id))?;
        Ok(c)
    }
}
record! {
    /// What a fact brings: a transaction, whose bytes a step commits to, and what shows the findings among its statements.
    Payload { evidence: Vec<Rc<[u8]>> = "evidence", transaction: Rc<[u8]> = "transaction", }
}

/// A payload that is worth judging.
pub struct Brought {
    pub transaction: Transaction,
    pub evidence: Vec<Rc<[u8]>>,
    /// Of the transaction.
    pub bytes: usize,
}
/// What costs too much by its bytes alone is not decoded, and what does not decode costs its bytes.
pub fn open_payload(max_fuel: u64, payload: &[u8]) -> Result<Brought, (&'static str, u64)> {
    let raw: Read<Payload> = decode(payload);
    let weight = raw.as_ref().map_or(work::of_bytes(payload.len(), &[]), |p| work::of_bytes(p.transaction.len(), &p.evidence));
    if weight > max_fuel {
        return Err(("bounds:exceeded", weight));
    }
    let decoded = raw.and_then(|Payload { evidence, transaction }| {
        ensure(evidence.len() <= MAX_STATEMENTS && evidence.iter().all(|e| e.len() <= MAX_PART_BYTES))?;
        Ok(Brought { transaction: decode_part(&transaction)?, evidence, bytes: transaction.len() })
    });
    decoded.map_err(|_| ("codec:invalid_cbor", weight))
}
/// The most that a payload can count, whatever its bytes are.
pub fn bound(max_fuel: u64, payload: &[u8]) -> u64 {
    match open_payload(max_fuel, payload) {
        Err((_, weight)) => weight,
        Ok(x) => {
            let b = &x.transaction.intent.body;
            u64::try_from(u128::from(work::count(b, x.bytes, &x.evidence)) + work::steps(b)).unwrap_or(u64::MAX)
        }
    }
}

/// What a fact comes to.
struct Judged {
    code: crate::state::Code,
    stage: u8,
    fuel: u64,
    /// The hash of the transaction's body, for its author.
    answer: Vec<u8>,
    /// None if it was refused.
    writes: Option<Writes>,
}
fn refused(code: &'static str, stage: u8, fuel: u64) -> Judged {
    Judged { code: code.into(), stage, fuel, answer: Vec::new(), writes: None }
}

/// A ledger at its place, with its rules.
struct Ledger {
    place: Place,
    config: Config,
}
impl Ledger {
    fn state<'a>(&'a self, tables: &'a dyn Tables) -> State<'a> {
        State { log_id: &self.place.log_id, domain_id: &self.place.domain_id, tables }
    }
    fn call<'a>(&'a self, x: &'a Brought, fact: &'a Fact, effect: &'a dyn Fn(&str) -> Id, findings: Option<Findings<'a>>) -> Call<'a> {
        let t = &x.transaction;
        Call {
            effective_time_ms: fact.at_ms,
            fact_id: fact.id,
            // Nothing about the log's own authority stands in a ledger
            authority: Authority {
                cut_ms: 0,
                keys: &t.keys,
                revoked: &[],
                roles: &[],
                programs: self.config.programs,
                sources: &self.config.sources,
                max_fuel: self.config.max_fuel,
            },
            effect_id: effect,
            statements: &t.statements,
            imports: &t.imports,
            findings,
            bytes: x.bytes,
            checkable: self.config.checkable.is_some(),
            vouches: None,
        }
    }
    /// Judges one fact on these tables. The same for a replica and for whoever is shown the step.
    fn judge(&self, tables: &dyn Tables, x: &Result<Brought, (&'static str, u64)>, fact: &Fact, host: &impl Host) -> Rule<Judged> {
        let x = match x {
            Ok(x) => x,
            Err((code, fuel)) => return Ok(refused(code, 0, *fuel)),
        };
        let b = &x.transaction.intent.body;
        if let Some(Checkable { home }) = &self.config.checkable {
            let fuel = work::count(b, x.bytes, &x.evidence);
            // No finding stands there: a transaction that rests on one could not be judged elsewhere without its evidence
            if !x.evidence.is_empty() {
                return Ok(refused("finding:mismatch", 1, fuel));
            }
            // And of its home nothing is taken that the home could not look up later
            let of_home = |i: &LedgerImport| i.attestation.log_id == home.log_id && i.attestation.domain_id == home.domain_id;
            if x.transaction.imports.iter().any(|i| !matches!(i.row, ImportedRow::Object { .. }) && of_home(i)) {
                return Ok(refused("import:not_checkable", 1, fuel));
            }
        }
        let holds = |finding: &[u8], evidence: &[u8], here: &State| finding_holds(finding, evidence, here, host);
        let findings = self.config.checkable.is_none().then_some(Findings { evidence: &x.evidence, holds: &holds });
        let effect = |slot: &str| effect_id(&fact.request, slot);
        Ok(match transition(&self.state(tables), &x.transaction.intent, &self.call(x, fact, &effect, findings), host).map_err(Stop::Fault)? {
            Outcome::Refused { code, stage, fuel } => Judged { code, stage, fuel, answer: Vec::new(), writes: None },
            Outcome::Accepted(a) => Judged { code: ACCEPTED.into(), stage: 6, fuel: a.fuel, answer: a.tx_id.to_vec(), writes: Some(a.writes) },
        })
    }
    /// Asks for all that judging a fact is known to need. True if that is there.
    fn gather(&self, tree: &Tree, x: &Brought, fact: &Fact, asked: &Asked) -> Rule<bool> {
        let none = |_: &str| fact.id;
        let t = &x.transaction;
        // What is refused by its form reads nothing
        let shape = match syntax(&self.state(tree), &t.intent, &self.call(x, fact, &none, None), work::count(&t.intent.body, x.bytes, &x.evidence)) {
            Ok(shape) => shape,
            Err(Stop::Refused(_)) => return Ok(true),
            Err(stop) => return Err(stop),
        };
        let before = asked.wanted.borrow().len();
        let seen = Seen { tree, wanted: RefCell::new(BTreeSet::new()) };
        let state = self.state(&seen);
        let mut rows = size::named_rows(&state, &t.intent.body, &shape.tx_id);
        for r in &t.intent.body.inputs {
            if state.object(&r.object_id)?.is_some_and(|o| o.ownership.program().is_some()) {
                rows.push((Table::Intentions, effect_id(&fact.request, &consumption_slot(r)).to_vec()));
            }
        }
        for (table, key) in rows {
            seen.wanted.borrow_mut().extend(tree.lacking(table, &key)?);
        }
        asked.wanted.borrow_mut().nodes.extend(seen.wanted.into_inner());
        self.signatures(x, &shape.tx_id, asked)?;
        Ok(asked.wanted.borrow().len() == before)
    }
    /// Asks for every signature that the transaction relies on, right or not.
    fn signatures(&self, x: &Brought, tx: &Id, asked: &Asked) -> Rule<()> {
        let t = &x.transaction;
        let keys: BTreeMap<Id, &[u8]> = t.keys.iter().map(|k| (principal_id(k), &k[..])).collect();
        let ask = |key: &[u8], message: &Id, signature: &[u8]| match asked.verify(key, message, signature) {
            Ok(_) | Err(Stop::Fault(Fault::Asked)) => Ok(()),
            Err(stop) => Err(stop),
        };
        let b = &t.intent.body;
        let own = (signed_payload(&b.log_id, &b.domain_id, tx), &b.signers, &t.intent.signatures);
        let named: BTreeSet<&Id> = b.refs.iter().filter_map(|r| if let ReadOnlyRef::Statement { digest } = r { Some(digest) } else { None }).collect();
        let statements = t.statements.iter().map(|s| (s.core.digest(), &s.core.signers, &s.signatures)).filter(|(digest, ..)| named.contains(digest));
        for (message, signers, signatures) in core::iter::once(own).chain(statements) {
            for (who, signature) in signers.iter().zip(signatures) {
                if let Some(key) = keys.get(who) {
                    ask(key, &message, signature)?;
                }
            }
        }
        for i in &t.imports {
            let message = quorum::message(&i.attestation);
            for (m, signature) in quorum::signing(&i.attestation, &i.certificate, &i.committee).unwrap_or_default().iter().zip(&i.certificate.signatures) {
                ask(&m.key, &message, signature)?;
            }
        }
        Ok(())
    }
}
/// A tree of which not everything is there yet: what is not counts as nothing, and is noted.
struct Seen<'a> {
    tree: &'a Tree,
    wanted: RefCell<BTreeSet<Id>>,
}
impl Seen<'_> {
    fn there(&self, table: Table, key: &[u8]) -> Rule<bool> {
        let lacking = self.tree.lacking(table, key)?;
        let there = lacking.is_empty();
        self.wanted.borrow_mut().extend(lacking);
        Ok(there)
    }
}
impl Tables for Seen<'_> {
    fn get(&self, table: Table, key: &[u8]) -> Rule<Option<Vec<u8>>> {
        if self.there(table, key)? { self.tree.get(table, key) } else { Ok(None) }
    }
    fn size_of(&self, table: Table, key: &[u8]) -> Rule<Option<usize>> {
        if self.there(table, key)? { self.tree.size_of(table, key) } else { Ok(None) }
    }
}

struct Signed {
    key: Vec<u8>,
    message: Id,
    signature: Vec<u8>,
}
/// What the host is asked for next.
#[derive(Default)]
struct Wanted {
    nodes: BTreeSet<Id>,
    signatures: Vec<Signed>,
    judges: Vec<(Id, Vec<u8>)>,
}
impl Wanted {
    fn len(&self) -> usize {
        self.nodes.len() + self.signatures.len() + self.judges.len()
    }
}
/// What the host has said in this call, and what it is still to say.
#[derive(Default)]
struct Asked {
    signatures: BTreeMap<Id, Vec<(Signed, bool)>>,
    verdicts: BTreeMap<Id, Option<Verdict>>,
    wanted: RefCell<Wanted>,
    /// What was given for them was not these nodes.
    wrong: BTreeSet<Id>,
}
/// What a question to another program is known by.
fn question(module: &Id, message: &[u8]) -> Id {
    sha256(&[&module[..], message].concat())
}
impl Host for Asked {
    fn verify(&self, key: &[u8], message: &Id, signature: &[u8]) -> Rule<bool> {
        let same = |s: &Signed| s.message == *message && s.key == key && s.signature == signature;
        if let Some((_, good)) = self.signatures.get(message).into_iter().flatten().find(|(s, _)| same(s)) {
            return Ok(*good);
        }
        let wanted = &mut self.wanted.borrow_mut().signatures;
        if !wanted.iter().any(same) {
            wanted.push(Signed { key: key.into(), message: *message, signature: signature.into() });
        }
        Err(Stop::Fault(Fault::Asked))
    }
    fn judge(&self, module: &Id, message: &[u8]) -> Rule<Option<Verdict>> {
        if let Some(verdict) = self.verdicts.get(&question(module, message)) {
            return Ok(verdict.clone());
        }
        self.wanted.borrow_mut().judges.push((*module, message.into()));
        Err(Stop::Fault(Fault::Asked))
    }
}

names! { Trace { None = "none", Roots = "roots", Evidence = "evidence", } }
struct Traced {
    root: Id,
    keys: Option<EditKeys>,
    evidence: Option<Vec<u8>>,
}
struct Run {
    facts: Vec<(Fact, Result<Brought, (&'static str, u64)>)>,
    /// How many are judged, and how many of the others are known to have what they need.
    at: usize,
    loaded: usize,
    trace: Trace,
    neighbours: bool,
    /// With a trace each fact makes an edit of its own: the state before the one whose edit is still to come.
    pending: Option<chronolog_tree::Id>,
    traced: Vec<Traced>,
}
/// What a call is about, until it ends.
enum Open {
    Run(Ledger, Run),
    Judge(Box<Judging>),
    Query(Ledger, Vec<query::Question>),
    Changes(query::Following),
}
struct Judging {
    ledger: Ledger,
    fact: Fact,
    brought: Result<Brought, (&'static str, u64)>,
    root: Id,
    tree: Tree,
    keys: Option<EditKeys>,
    /// Ready to be judged, once it is asked.
    ready: bool,
}

/// The program. One instance is for one set of keys at a time.
#[derive(Default)]
pub struct Program {
    held: Option<(Option<StateKeys>, Tree)>,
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

fn place_of(f: &mut Fields) -> Read<Place> {
    f.map("place", |p| {
        let place = Place { log_id: p.get("log")?, domain_id: p.get::<DomainId>("domain")?, creator: principal_id(p.bytes("creator")?) };
        p.get::<Id>("module")?;
        Ok(place)
    })
}
fn ledger_of(f: &mut Fields) -> Result<Ledger, No> {
    let place = place_of(f)?;
    let config = Config::read_for(f.bytes("config")?, &place).map_err(|_| No::Config)?;
    Ok(Ledger { place, config })
}
/// `writes`: whether the call has to say which key it writes with.
fn keys_of(f: &mut Fields, writes: bool) -> Read<Option<StateKeys>> {
    let all = f.maps("keys", |k| Ok((k.get::<u32>("number")?, layout::Key { secret: k.get("secret")?, inside: k.get("inside")? })))?;
    let write: Option<u32> = if writes { f.some("stateKey")? } else { all.last().map(|(n, _)| *n) };
    ensure(all.windows(2).all(|w| w[0].0 < w[1].0) && all.is_empty() == write.is_none())?;
    Ok(write.map(|write| StateKeys { all, write }))
}
fn fact_of(f: &mut Fields, max_fuel: u64) -> Read<(Fact, Result<Brought, (&'static str, u64)>)> {
    let fact = Fact { id: f.get("id")?, request: f.get("request")?, at_ms: f.get("atMs")? };
    f.maybe_bytes("author")?;
    Ok((fact, open_payload(max_fuel, f.bytes("payload")?)))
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
            self.asked = Asked::default();
            if self.held.as_ref().is_some_and(|(_, tree)| tree.size() > MAX_KEPT) {
                self.held = None;
            }
        }
        match kind {
            "about" => {
                f.end()?;
                let texts = |t: &&str, out: &mut Vec<u8>| crate::cbor::write_text(out, t);
                Ok(Map::of("about").list("interfaces", &INTERFACES, texts).list("adopts", &[], texts).number("guard", GUARD).encode())
            }
            "bound" => {
                // Whoever orders asks this before anybody knows where the ledger is
                let config: Config = decode(f.bytes("config")?).map_err(|_| No::Config)?;
                let fuel = f.list("payloads", |r| Ok(bound(config.max_fuel, r.bytes()?)))?;
                f.end()?;
                Ok(Map::of("bounds").value("fuel", &fuel).encode())
            }
            "start" => {
                let ledger = ledger_of(&mut f)?;
                let (keys, genesis) = (keys_of(&mut f, true)?, f.bytes("genesis")?);
                f.end()?;
                let mut tree = Tree::of(&start(&ledger.place, genesis)?, keys.as_ref())?;
                let nodes = tree.nodes()?;
                let answer = Map::of("done").bytes("root", &tree.root()).put("nodes", |out| write_nodes(&nodes, out)).encode();
                self.held = Some((keys, tree));
                Ok(answer)
            }
            "run" => {
                let ledger = ledger_of(&mut f)?;
                let (keys, root) = (keys_of(&mut f, true)?, f.get("root")?);
                let facts = f.maps("facts", |f| fact_of(f, ledger.config.max_fuel))?;
                // Else what has run out could be used again
                let mut last = f.get("sinceMs")?;
                for (fact, _) in &facts {
                    require_time(last, fact.at_ms)?;
                    last = fact.at_ms;
                }
                let (trace, neighbours) = (f.get("trace")?, f.some("neighbours")?.unwrap_or(false));
                f.end()?;
                self.go(keys, &root)?;
                self.open = Some(Open::Run(ledger, Run { facts, at: 0, loaded: 0, trace, neighbours, pending: None, traced: Vec::new() }));
                self.on()
            }
            "judge" => {
                let ledger = ledger_of(&mut f)?;
                let root = f.get("root")?;
                let (fact, brought) = f.map("fact", |f| fact_of(f, ledger.config.max_fuel))?;
                let (evidence, keys, committed) = (f.bytes("evidence")?, f.maybe_bytes("editKeys")?, f.some::<Id>("committed")?);
                f.end()?;
                let none = || Ok(verdict(&Verdict::None));
                let Ok((witness, long)) = read_evidence(evidence) else { return none() };
                // Whoever signed the step committed to these keys, or this says nothing about them
                let keys = match keys.map(EditKeys::read).transpose() {
                    Ok(keys) if keys.as_ref().map(EditKeys::hash) == committed => keys,
                    _ => return none(),
                };
                // Every part of a witness takes a byte at least
                let limits = Limits { bytes: witness.len(), nodes: witness.len() };
                let Some(tree) = Tree::shown(&root, witness, long, limits)? else { return none() };
                self.open = Some(Open::Judge(Box::new(Judging { ledger, fact, brought, root, tree, keys, ready: false })));
                self.on()
            }
            "query" => {
                let ledger = ledger_of(&mut f)?;
                let (keys, root) = (keys_of(&mut f, false)?, f.get("root")?);
                if f.text("interface")? != query::READ {
                    return Err(No::Interface);
                }
                let asked = decode(f.bytes("ask")?).map_err(|_| No::Interface)?;
                f.end()?;
                self.go(keys, &root)?;
                self.open = Some(Open::Query(ledger, asked));
                self.on()
            }
            "changes" => {
                ledger_of(&mut f)?;
                let (keys, from, to) = (keys_of(&mut f, false)?, f.some("from")?, f.get("to")?);
                if f.text("interface")? != query::ROWS {
                    return Err(No::Interface);
                }
                f.end()?;
                self.go(keys, &to)?;
                self.open = Some(Open::Changes(query::Following::new(from, to)));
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

    /// Goes to a state, on the instance as it is if its keys are the same.
    fn go(&mut self, keys: Option<StateKeys>, root: &Id) -> Rule<()> {
        match &mut self.held {
            Some((held, tree)) if *held == keys => tree.go(root),
            _ => {
                let tree = Tree::open(root, keys.as_ref())?;
                self.held = Some((keys, tree));
                Ok(())
            }
        }
    }
    fn tree(&mut self) -> Result<&mut Tree, No> {
        self.held.as_mut().map(|(_, tree)| tree).ok_or(No::Message)
    }

    /// Takes in what was asked for, each list in its order.
    fn heard(&mut self, f: &mut Fields) -> Result<(), No> {
        let wanted = self.asked.wanted.take();
        ensure(self.open.is_some() && wanted.len() > 0)?;
        let (nodes, signatures) = (f.list("nodes", |r| r.bytes())?, f.list("signatures", |r| r.boolean())?);
        let judges = f.list("judges", |r| Ok(if r.some() { Some(r.bytes()?) } else { None }))?;
        ensure(nodes.len() == wanted.nodes.len() && signatures.len() == wanted.signatures.len() && judges.len() == wanted.judges.len())?;
        self.asked.wrong.clear();
        for (digest, bytes) in wanted.nodes.into_iter().zip(nodes) {
            if !self.tree()?.load(&digest, bytes)? {
                self.asked.wrong.insert(digest);
            }
        }
        for (signed, good) in wanted.signatures.into_iter().zip(signatures) {
            self.asked.signatures.entry(signed.message).or_default().push((signed, good));
        }
        for ((module, message), said) in wanted.judges.into_iter().zip(judges) {
            // What is no verdict counts as none
            self.asked.verdicts.insert(question(&module, &message), said.and_then(|v| read_verdict(v).ok()));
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
        let tree = self.held.as_ref().map(|(_, tree)| tree);
        let nodes: Vec<(Id, Option<(Id, u32)>)> = wanted.nodes.iter().map(|d| (*d, tree.and_then(|t| t.place_of(d)))).collect();
        let answer = Map::of("needs").some("nodes", &nodes, |(digest, place), out| {
            let need = Map::new().bytes("digest", digest);
            let need = if let Some((from, at)) = place { need.bytes("from", from).number("at", u64::from(*at)) } else { need };
            if wrong.contains(digest) { need.value("wrong", &true) } else { need }.write(out);
        });
        let answer = answer.some("signatures", &wanted.signatures, |s, out| {
            Map::new().bytes("key", &s.key).bytes("message", &s.message).bytes("signature", &s.signature).write(out);
        });
        Ok(answer.some("judges", &wanted.judges, |(module, message), out| Map::new().bytes("module", module).bytes("message", message).write(out)).encode())
    }
    /// An answer, or what it takes to give one.
    fn or_needs<T>(&mut self, x: Rule<T>) -> Result<Result<T, Vec<u8>>, No> {
        match x {
            Ok(x) => Ok(Ok(x)),
            Err(Stop::Fault(Fault::Missing(digest))) => {
                self.asked.wanted.borrow_mut().nodes.insert(digest);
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
            Open::Judge(j) => {
                if !j.ready {
                    if let Ok(x) = &j.brought {
                        // It has all of the state it will get
                        j.ledger.gather(&j.tree, x, &j.fact, &self.asked).or_else(shown_too_little)?;
                        self.asked.wanted.borrow_mut().nodes.clear();
                    }
                    j.ready = true;
                }
                if self.asked.wanted.borrow().len() > 0 { self.needs() } else { Ok(Map::of("ready").encode()) }
            }
            Open::Query(ledger, questions) => {
                let (_, tree) = self.held.as_ref().ok_or(No::Message)?;
                let seen = Seen { tree, wanted: RefCell::new(BTreeSet::new()) };
                let answers = query::answers(&ledger.state(&seen), &ledger.config, questions)?;
                let lacking = seen.wanted.into_inner();
                if lacking.is_empty() {
                    return Ok(Map::of("answer").bytes("bytes", &answers).encode());
                }
                self.asked.wanted.borrow_mut().nodes = lacking;
                self.needs()
            }
            Open::Changes(following) => {
                match following.part(self.tree()?)? {
                    Ok(part) => Ok(part),
                    Err(lacking) => {
                        self.asked.wanted.borrow_mut().nodes = lacking.into_iter().collect();
                        self.needs()
                    }
                }
            }
        }?;
        self.open = Some(open);
        Ok(answer)
    }
    /// Collects what the facts that are not judged yet are known to need.
    fn load(&mut self, ledger: &Ledger, run: &mut Run) -> Result<(), No> {
        let (_, tree) = self.held.as_ref().ok_or(No::Message)?;
        run.loaded = run.loaded.max(run.at);
        let mut whole = true;
        for (fact, x) in &run.facts[run.loaded..] {
            let there = match x {
                Ok(x) => ledger.gather(tree, x, fact, &self.asked)?,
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
                None => match self.done(run)? {
                    Ok(done) => return Ok(done),
                    Err(needs) => needs,
                },
            },
            Open::Judge(j) => match self.verdict(j)? {
                Ok(v) => return Ok(verdict(&v)),
                Err(needs) => needs,
            },
            Open::Changes(following) if !following.is_done() => {
                // A long list may need more of the state than an instance has room for
                if self.tree()?.size() > MAX_KEPT {
                    let keys = self.held.take().and_then(|(keys, _)| keys);
                    self.go(keys, &following.to)?;
                }
                self.open = Some(open);
                return self.on();
            }
            _ => return Err(No::Message),
        };
        self.open = Some(open);
        Ok(answer)
    }
    /// Judges the next fact. None after the last one, when the state is ready to be written.
    fn step(&mut self, ledger: &Ledger, run: &mut Run) -> Result<Option<Vec<u8>>, No> {
        if let Some(before) = run.pending {
            let committed = self.tree()?.commit(run.trace != Trace::None);
            let keys = match self.or_needs(committed)? {
                Ok(keys) => keys,
                Err(needs) => return Ok(Some(needs)),
            };
            let (trace, neighbours, tree) = (run.trace, run.neighbours, self.tree()?);
            let evidence = if trace == Trace::Evidence {
                let (witness, long) = tree.witness(before, neighbours)?;
                Some(write_evidence(&witness, &long))
            } else {
                None
            };
            run.traced.push(Traced { root: tree.root(), keys, evidence });
            run.pending = None;
        }
        let Some((fact, x)) = run.facts.get(run.at) else {
            let committed = self.tree()?.commit(false);
            return Ok(self.or_needs(committed)?.err());
        };
        let noted = run.trace == Trace::Evidence;
        let tree = self.tree()?;
        let before = tree.at();
        if noted {
            tree.record();
        }
        let (asked, (_, tree)) = (&self.asked, self.held.as_mut().ok_or(No::Message)?);
        let judged = ledger.judge(tree, x, fact, asked).and_then(|mut j| {
            if let Some(writes) = j.writes.take() {
                tree.write(writes)?;
            }
            Ok(j)
        });
        if judged.is_err() {
            if noted {
                tree.forget();
            }
            // All that is known by now to be missing, and not one thing after the other
            if let Ok(x) = x {
                ledger.gather(tree, x, fact, asked)?;
            }
        }
        Ok(Some(match self.or_needs(judged)? {
            Err(needs) => needs,
            Ok(j) => {
                run.at += 1;
                run.pending = (run.trace != Trace::None).then_some(before);
                outcome(&j.code, j.stage, j.fuel, &j.answer)
            }
        }))
    }
    fn done(&mut self, run: &mut Run) -> Result<Result<Vec<u8>, Vec<u8>>, No> {
        let nodes = self.tree()?.nodes();
        let nodes = match self.or_needs(nodes)? {
            Ok(nodes) => nodes,
            Err(needs) => return Ok(Err(needs)),
        };
        let answer = Map::of("done").bytes("root", &self.tree()?.root()).put("nodes", |out| write_nodes(&nodes, out));
        let answer = if run.trace == Trace::None {
            answer
        } else {
            answer.list("trace", &run.traced, |t, out| {
                let hash = t.keys.as_ref().map(EditKeys::hash);
                let entry = Map::new().bytes("root", &t.root).maybe("editKeys", hash.as_ref().map(|h| &h[..])).maybe("witness", t.evidence.as_deref());
                entry.maybe("keys", t.keys.as_ref().filter(|_| t.evidence.is_some()).map(EditKeys::bytes).as_deref()).write(out);
            })
        };
        Ok(Ok(answer.encode()))
    }

    fn verdict(&mut self, j: &mut Judging) -> Result<Result<Verdict, Vec<u8>>, No> {
        let Judging { ledger, fact, brought, root, tree, keys, .. } = j;
        let judged = ledger.judge(tree, brought, fact, &self.asked).and_then(|mut judged| {
            let mut after = Some(*root);
            if let Some(writes) = judged.writes.take() {
                tree.write(writes)?;
                // Nobody signed that a step of a private ledger was taken who committed to no keys
                if keys.is_none() && tree.is_private() {
                    return Ok(Verdict::None);
                }
                after = tree.commit_with(keys.as_ref())?.then(|| tree.root());
            }
            Ok(after.map_or(Verdict::Keys, |root| Verdict::Outcome { code: judged.code.into(), stage: stage(judged.stage).into(), fuel: judged.fuel, root }))
        });
        match judged {
            Err(Stop::Fault(Fault::Missing(_))) => Ok(Ok(Verdict::Short)),
            // Rows that no program wrote are no state of a ledger
            Err(Stop::Fault(Fault::State(_))) => Ok(Ok(Verdict::None)),
            judged => self.or_needs(judged),
        }
    }
}
/// What a witness lacks shows when it is judged.
fn shown_too_little(stop: Stop) -> Rule<bool> {
    match stop {
        Stop::Fault(Fault::Missing(_) | Fault::State(_)) => Ok(true),
        stop => Err(stop),
    }
}
