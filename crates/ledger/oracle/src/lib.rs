//! What the Lean oracle answers (`formal/lean/Oracle/Main.lean`), answered by the ledger's rules in Rust, in
//! the same words: the suites give both the same lines and compare the answers.
use ledger::admission::AdmissionPolicy;
use ledger::cbor::{decode, decode_part, encode, head, whole, write_bytes, write_text, Cbor, Malformed, Read, Reader};
use ledger::findings::{rules_hash, Home, LedgerRules, TopicRoot, Transaction};
use ledger::genesis::{start, Place};
use ledger::ids::{hex, sha256, signed_payload, DomainId, Id, SIGNATURE_BYTES};
use ledger::fees::{enter, Fees};
use ledger::imports::Right;
use ledger::judge::{finding_holds, Fact};
use ledger::kernel::{lasts, Call, Findings, Programs};
use ledger::messages::{judge_message, read_verdict, stage, Shown};
use ledger::program::{bound, Bound, open_payload, Checkable, Config, ConfigFormat, Payload};
use ledger::topics::Told;
use ledger::size::{most_rows, named_rows, BOUND};
use ledger::held::{Given, Topics};
use ledger::state::{Host, Key, Module, Rows, Rule, State, Stop, Table, Tables, Topic, Verdict, Writes};
use ledger::types::{IntentBody, SignedStatement};
use chronolog_tree::{layout, Edit, Store, What};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

pub mod entries;
pub mod host;
pub mod things;
pub mod world;

/// The suites' double of a signature, the same relation as Lean's: they have no keys to sign with, and go by ids.
pub struct Double;
pub fn sign(by: &[u8], message: &[u8]) -> Vec<u8> {
    let mut signature = sha256(&[by, message].concat()).to_vec();
    signature.resize(SIGNATURE_BYTES, 0);
    signature
}
pub fn double(by: &[u8], message: &[u8], signature: &[u8]) -> bool {
    sign(by, message) == signature
}
impl Host for Double {
    fn verify(&self, by: &Id, message: &[u8], signature: &[u8]) -> Rule<bool> {
        Ok(double(by, message, signature))
    }
    fn ask(&self, module: &Module, message: &[u8]) -> Rule<Option<Vec<u8>>> {
        Ok(match module {
            Module::Rules(id) => Some(message).filter(|_| *id == host::MODULE).and_then(|m| host::other(double, m)),
            Module::Held { bytes, units, .. } => things::run(bytes, *units, message),
        })
    }
}

/// What was found out for a step beside its bytes and the state: what the programs of things said, and whether its findings hold. The model in Lean gets
/// both as given, and has to ask for the same.
#[derive(Default)]
struct Found {
    asked: Vec<(Id, u32, Vec<u8>, Option<Vec<u8>>)>,
    held: Vec<(Vec<u8>, Vec<u8>, Result<bool, String>)>,
}
#[derive(Default)]
struct Noting(RefCell<Found>);
impl Host for Noting {
    fn verify(&self, by: &Id, message: &[u8], signature: &[u8]) -> Rule<bool> {
        Double.verify(by, message, signature)
    }
    fn ask(&self, module: &Module, message: &[u8]) -> Rule<Option<Vec<u8>>> {
        let said = Double.ask(module, message)?;
        if let Module::Held { id, units, .. } = module {
            self.0.borrow_mut().asked.push((*id, *units, message.to_vec(), said.clone()));
        }
        Ok(said)
    }
}

struct Step {
    payload: Rc<[u8]>,
    fact: Fact,
    open: bool,
    max_fuel: u64,
    admission: Option<AdmissionPolicy>,
    fees: Option<Fees>,
}
/// The public state of a ledger, with the tree of all its topics.
pub struct Whole {
    topics: Topics,
    roots: BTreeMap<Topic, Id>,
    store: Store,
    tree: chronolog_tree::Id,
}
impl Whole {
    pub fn of(rows: Rows) -> Rule<Self> {
        let mut store = Store::new();
        let tree = store.build(&[0xa0], None).expect("an empty map");
        let mut whole = Self { topics: Topics::default(), roots: BTreeMap::new(), store, tree };
        whole.open(rows.keys().map(|(topic, ..)| *topic))?;
        whole.write(Writes { rows: rows.into_iter().map(|(key, row)| (key, Some(row))).collect(), ..Writes::default() })?;
        Ok(whole)
    }
    /// Opens these topics, and no others.
    fn open(&mut self, topics: impl Iterator<Item = Topic>) -> Rule<()> {
        let given: Vec<Given> = topics.map(|topic| Given { topic, root: self.roots.get(&topic).copied(), keys: None, unseen: false }).collect();
        self.topics.go(&given)
    }
    fn write(&mut self, writes: Writes) -> Rule<()> {
        let mut named: Vec<Topic> = writes.topics().copied().collect();
        named.sort();
        named.dedup();
        self.topics.write(writes)?;
        for topic in named {
            let tree = self.topics.tree_mut(&topic)?;
            tree.commit(false)?;
            let root = tree.root();
            let path = [layout::text(&topic.name())];
            let what = root.as_ref().map_or(What::Gone, |root| What::Known { root, private: false });
            if root != self.roots.get(&topic).copied() {
                self.tree = self.store.edit(self.tree, &[Edit { path: &path, what }], None).expect("a topic");
            }
            match root {
                Some(root) => self.roots.insert(topic, root),
                None => self.roots.remove(&topic),
            };
        }
        Ok(())
    }
    pub fn root(&self) -> Id {
        self.store.digest(self.tree)
    }
    fn get(&mut self, key: &Key) -> Rule<Option<Vec<u8>>> {
        self.open([key.0].into_iter())?;
        self.topics.get(key)
    }
}
struct Request {
    log_id: Id,
    domain_id: DomainId,
    /// Where others check its steps, if they do: a ledger that nothing in the suites is shown of.
    home: Option<Home>,
    state: Whole,
    steps: Vec<Step>,
}
impl Request {
    /// What decides about a step, on the ledger that `transcript` binds.
    fn rules(&self, s: &Step) -> LedgerRules {
        let checkable = self.home.clone().map(|home| Checkable { home });
        let programs = if s.open { Programs::Open } else { Programs::Genesis };
        let config = encode(&Config { format: ConfigFormat::V1, max_fuel: s.max_fuel, programs, admission: s.admission.clone(), checkable, fees: s.fees.clone() });
        LedgerRules { log_id: self.log_id, config: config.into(), module: host::MODULE, domain_id: self.domain_id.clone() }
    }
}
fn list<T>(r: &mut Reader, mut read: impl FnMut(&mut Reader) -> Read<T>) -> Read<Vec<T>> {
    (0..r.array()?).map(|_| read(r)).collect()
}
pub fn unhex(text: &[u8]) -> Option<Vec<u8>> {
    let digit = |c: u8| (c as char).to_digit(16).map(|d| d as u8);
    text.chunks(2).map(|two| Some(digit(two[0])? << 4 | digit(*two.get(1)?)?)).collect()
}
/// A row of a state by its place, or that there is none.
pub type Rowed = (Key, Option<Vec<u8>>);
/// `[topic, table, key]`
fn key_at(r: &mut Reader) -> Read<Key> {
    r.tuple(3)?;
    key(r)
}
fn key(r: &mut Reader) -> Read<Key> {
    let topic = Topic::read(r.text()?).ok_or(Malformed)?;
    let name = r.text()?;
    Ok((topic, *Table::ALL.iter().find(|t| t.name() == name).ok_or(Malformed)?, r.bytes()?.to_vec()))
}
/// What the log says of a member, `[throughMs, rows]`.
fn right(r: &mut Reader) -> Read<Right> {
    r.tuple(2)?;
    Ok(Right { through_ms: Cbor::read(r)?, rows: Cbor::read(r)? })
}
/// `[topic, table, key, row]`
fn row(r: &mut Reader) -> Read<(Key, Vec<u8>)> {
    r.tuple(4)?;
    Ok((key(r)?, r.bytes()?.to_vec()))
}
fn step(r: &mut Reader) -> Read<Step> {
    let n = r.array()?;
    if !(6..=8).contains(&n) && n != 10 {
        return Err(Malformed);
    }
    let payload = Cbor::read(r)?;
    let at_ms = Cbor::read(r)?;
    let id = Cbor::read(r)?;
    let author = Cbor::read(r)?;
    let open = Cbor::read(r)?;
    let max_fuel = Cbor::read(r)?;
    let shown = if n >= 7 { Cbor::read(r)? } else { Vec::new() };
    let admission = if n >= 8 { Cbor::read(r)? } else { None };
    let fees = if n == 10 { Cbor::read(r)? } else { None };
    let right = if n == 10 && r.some() { Some(right(r)?) } else { None };
    Ok(Step { payload, fact: Fact { at_ms, id, author, shown, right }, open, max_fuel, admission, fees })
}
fn request(r: &mut Reader) -> Read<Request> {
    r.tuple(5)?;
    let (log_id, domain_id, checkable): (Id, DomainId, bool) = (Cbor::read(r)?, Cbor::read(r)?, Cbor::read(r)?);
    let state = Whole::of(list(r, row)?.into_iter().collect()).map_err(|_| Malformed)?;
    let home = checkable.then(|| Home { log_id: [0; 32], source: None, domain_id: domain_id.clone() });
    Ok(Request { log_id, domain_id, home, state, steps: list(r, step)? })
}

struct Answer {
    code: String,
    stage: u8,
    fuel: u64,
    lasts: bool,
    /// What its bytes alone say: the most it can count, and the most memory it can take.
    most: (u64, u64),
    /// And what whoever puts entries in order is told of its topics.
    uses: Vec<Told>,
}
fn refused(code: &str, stage: u8, fuel: u64) -> Answer {
    Answer { code: code.into(), stage, fuel, lasts: lasts(code, stage), most: (0, 0), uses: vec![] }
}
/// Runs a step on the state and writes what it leaves; none for a fault, which no request of the suites causes, and
/// for a step that counts more than its bytes said.
fn run(q: &mut Request, s: &Step, noted: &Noting) -> Option<Answer> {
    let Bound { fuel: most, room, uses, .. } = bound(s.max_fuel, s.fees.as_ref(), &s.payload);
    q.state.open(uses.iter().map(|(topic, _)| *topic)).ok()?;
    if let Ok(x) = open_payload(s.max_fuel, s.fees.as_ref(), &s.payload) {
        let (state, b) = (State { log_id: &q.log_id, domain_id: &q.domain_id, tables: &q.state.topics }, &x.transaction.intent.body);
        assert!(named_rows(&state, b, &x.named).len() <= most_rows(b, x.named.looks.len()), "it reaches more rows than its bytes say");
    }
    let (mut answer, writes) = judge(q, s, noted)?;
    answer.most = (most, room);
    answer.uses = uses.told().collect();
    if answer.fuel > most {
        return None;
    }
    q.state.write(writes).ok()?;
    Some(answer)
}
/// What a step comes to, and what it would write.
fn judge(q: &Request, s: &Step, noted: &Noting) -> Option<(Answer, Writes)> {
    let x = match open_payload(s.max_fuel, s.fees.as_ref(), &s.payload) {
        Ok(x) => x,
        Err((code, fuel)) => return Some((refused(code, 0, fuel), Writes::default())),
    };
    let holds = |finding: &[u8], evidence: &[u8], here: &State| {
        let holds = finding_holds(finding, evidence, here, &Double);
        let held = match &holds {
            Ok(holds) => Ok(*holds),
            Err(Stop::Refused(code)) => Err(code.to_string()),
            Err(_) => return holds,
        };
        noted.0.borrow_mut().held.push((finding.to_vec(), evidence.to_vec(), held));
        holds
    };
    let rules = rules_hash(&encode(&q.rules(s)));
    let call = Call {
        effective_time_ms: s.fact.at_ms,
        author: s.fact.author.as_ref(),
        rules: &rules,
        programs: if s.open { Programs::Open } else { Programs::Genesis },
        max_fuel: s.max_fuel,
        statements: &x.transaction.statements,
        shown: &s.fact.shown,
        named: &x.named,
        bytes: x.bytes,
        home: q.home.as_ref(),
        admission: s.admission.as_ref(),
        fuel: x.fuel,
        findings: Some(Findings { evidence: &x.evidence, holds: &holds }),
    };
    let state = State { log_id: &q.log_id, domain_id: &q.domain_id, tables: &q.state.topics };
    let e = enter(&state, &x.transaction.intent, &call, s.fees.as_ref(), x.pays.as_ref(), s.fact.right.as_ref(), noted).ok()?;
    Some((Answer { code: e.code.into(), stage: e.stage, fuel: e.fuel, lasts: e.lasts, most: (0, 0), uses: vec![] }, e.writes))
}
fn written(q: &Request, a: &Answer) -> String {
    let uses: Vec<String> = a.uses.iter().map(|t| format!("[\"{}\",\"{}\",{}]", t.name, t.how, t.turn)).collect();
    format!("{{\"code\":\"{}\",\"stage\":{},\"fuel\":{},\"lasts\":{},\"most\":[{},{}],\"uses\":[{}],\"root\":\"{}\"}}", a.code, a.stage, a.fuel, a.lasts, a.most.0, a.most.1, uses.join(","), hex(&q.state.root()))
}
fn answer_run(raw: &[u8]) -> Option<String> {
    let mut q = whole(raw, request).ok()?;
    let steps = std::mem::take(&mut q.steps);
    let all: Option<Vec<String>> = steps.iter().map(|s| run(&mut q, s, &Noting::default()).map(|a| written(&q, &a))).collect();
    Some(format!("[{}]", all?.join(",")))
}
/// The request as the model in Lean gets it: with what was found out for each step, `[[program, units, question, answer], ..], [[finding, evidence,
/// holds or why not], ..], [thing, ..], rules]`: the things are those whose state the evidence rests on, and `rules` is what the rules are known by.
fn answer_given(raw: &[u8]) -> Option<String> {
    fn optional(out: &mut Vec<u8>, bytes: Option<&[u8]>) {
        match bytes {
            Some(b) => write_bytes(out, b),
            None => out.push(0xf6),
        }
    }
    let mut q = whole(raw, request).ok()?;
    let steps = std::mem::take(&mut q.steps);
    // One part more in the list
    let mut out = [&[0x86], raw.strip_prefix(&[0x85])?].concat();
    head(&mut out, 4, steps.len() as u64);
    for s in &steps {
        let noted = Noting::default();
        run(&mut q, s, &noted)?;
        let Found { asked, held } = noted.0.into_inner();
        head(&mut out, 4, 4);
        head(&mut out, 4, asked.len() as u64);
        for (id, units, question, answer) in &asked {
            head(&mut out, 4, 4);
            write_bytes(&mut out, id);
            head(&mut out, 0, u64::from(*units));
            write_bytes(&mut out, question);
            optional(&mut out, answer.as_deref());
        }
        head(&mut out, 4, held.len() as u64);
        for (finding, evidence, holds) in &held {
            head(&mut out, 4, 3);
            write_bytes(&mut out, finding);
            write_bytes(&mut out, evidence);
            match holds {
                Ok(holds) => out.push(0xf4 + u8::from(*holds)),
                Err(code) => write_text(&mut out, code),
            }
        }
        let looks = open_payload(s.max_fuel, s.fees.as_ref(), &s.payload).map_or(Vec::new(), |x| x.named.looks);
        head(&mut out, 4, looks.len() as u64);
        for (thing, _) in &looks {
            write_bytes(&mut out, thing);
        }
        write_bytes(&mut out, &rules_hash(&encode(&q.rules(s))));
    }
    Some(hex(&out))
}

/// A ledger that takes one step after another, for whoever makes up the next one from what the last one left.
pub struct Session(Request);
impl Session {
    /// Asked with a request, as `run` is.
    pub fn open(raw: &[u8]) -> Option<Self> {
        whole(raw, request).ok().map(Self)
    }
    /// One step more.
    pub fn step(&mut self, raw: &[u8]) -> Option<String> {
        let s = whole(raw, step).ok()?;
        let a = run(&mut self.0, &s, &Noting::default())?;
        Some(written(&self.0, &a))
    }
    pub fn row(&mut self, topic: &str, table: &str, key: &[u8]) -> Option<Vec<u8>> {
        let table = Table::ALL.iter().find(|t| t.name() == table)?;
        self.0.state.get(&(Topic::read(topic)?, *table, key.to_vec())).ok()?
    }
}

/// The same steps through the messages of the program, as a host sends them: for each step every message with its answer, in hex, and before the others the
/// one that asks what the step can count.
fn answer_transcript(raw: &[u8]) -> Option<String> {
    transcript(&mut host::Host::among_others(double), &mut host::Shelf::default(), raw, false)
}
/// The same of whoever is shown each step, accepted or not, and judges it by what is shown alone.
fn answer_shown(raw: &[u8]) -> Option<String> {
    transcript(&mut host::Host::among_others(double), &mut host::Shelf::default(), raw, true)
}
thread_local! {
    static KEPT: RefCell<(host::Host, host::Shelf)> = RefCell::new((host::Host::among_others(double), host::Shelf::default()));
}
/// The same from one host and one program for all requests, which keep what they learned from those before.
fn answer_company(raw: &[u8]) -> Option<String> {
    KEPT.with(|kept| {
        let (host, shelf) = &mut *kept.borrow_mut();
        transcript(host, shelf, raw, false)
    })
}
fn transcript(host: &mut host::Host, shelf: &mut host::Shelf, raw: &[u8], shown: bool) -> Option<String> {
    let mut q = whole(raw, request).ok()?;
    let steps = std::mem::take(&mut q.steps);
    // Before the program hears anything: what it kept of a talk that nobody gets would change the next one
    if steps.windows(2).any(|two| two[1].fact.at_ms < two[0].fact.at_ms) {
        return Some("[]".into());
    }
    let mut state = host::State::new();
    let topics: Vec<Topic> = q.state.roots.keys().copied().collect();
    // Anew, since what was made for the comparison has given its nodes to nobody
    for topic in &topics {
        host.put(shelf, &mut state, &topic.name(), q.state.topics.tree_mut(topic).ok()?);
    }
    let mut said = Vec::new();
    for s in &steps {
        let rules = q.rules(s);
        let place = host::Place { log: q.log_id, domain: q.domain_id.to_string(), creator: [0; 32], module: rules.module, config: rules.config.to_vec(), keys: vec![] };
        let fact = host::Fact { id: s.fact.id, at_ms: s.fact.at_ms, author: s.fact.author.as_ref().map(|key| key.to_vec()), payload: s.payload.to_vec(), shown: s.fact.shown.clone(), right: s.fact.right.clone() };
        host.said = Some(Vec::new());
        let most = host.bound(&place, &[&fact.payload])[0].fuel;
        let mut done = host.run(shelf, &place, &state, &[fact], host::Wants { trace: shown.then_some("evidence"), ..host::Wants::default() });
        let own = run(&mut q, s, &Noting::default())?;
        let judged = &done.judged[0];
        let same = judged.fuel <= most && judged.code == own.code && judged.stage == stage(own.stage) && judged.fuel == own.fuel && done.state == q.state.roots.iter().map(|(topic, root)| (topic.name(), *root)).collect::<host::State>();
        assert!(same, "the program says {judged:?} with {} topics, the rules {}", done.state.len(), written(&q, &own));
        let mut talk = host.said.take()?;
        if shown {
            let topics: Vec<TopicRoot> = done.topics.iter().map(|name| TopicRoot { name: name[..].into(), root: state.get(name).copied() }).collect();
            let witness = done.trace.remove(0).witness.unwrap_or_default();
            // What nobody would run at home: evidence, which no such step has, what is paid for, since a ledger that takes fees shows no steps, what cannot be read, and what is over the bound
            let brought = decode::<Payload>(&s.payload).ok().filter(|p| p.evidence.is_empty() && s.fees.is_none() && p.pays.is_none() && s.fact.right.is_none() && p.transaction.len() <= BOUND && witness.len() <= BOUND);
            talk = match brought.filter(|p| decode_part::<Transaction>(&p.transaction).is_ok()) {
                None => Vec::new(),
                Some(step) => {
                    let (mut other, nothing) = (host::Host::with(double), host::Shelf::default());
                    other.said = Some(Vec::new());
                    let mut answer = other.send(&nothing, &judge_message(&rules, &topics, &step.transaction, &s.fact, &Shown { witness: &witness, edit_keys: None, committed: None }));
                    if host::kind(&answer) == "ready" {
                        answer = other.next(&nothing);
                    }
                    let verdict = read_verdict(&answer).ok()?;
                    assert!(matches!(&verdict, Verdict::Outcome { code, fuel, answer, .. } if **code == *judged.code && *fuel == judged.fuel && **answer == *judged.answer), "shown as {verdict:?}, run as {judged:?}");
                    other.said?
                }
            };
        }
        state = done.state;
        let talk: Vec<String> = talk.iter().map(|(message, answer)| format!("[\"{}\",\"{}\"]", hex(message), hex(answer))).collect();
        said.push(format!("[{}]", talk.join(",")));
    }
    Some(format!("[{}]", said.join(",")))
}
/// The root of the state that a ledger starts from, or why its genesis is refused. Asked with the log's id, the
/// domain, the creator's principal and the genesis as it is written.
fn answer_genesis(raw: &[u8]) -> Option<String> {
    fn read(r: &mut Reader) -> Read<(Place, Rc<[u8]>)> {
        r.tuple(4)?;
        Ok((Place { log_id: Cbor::read(r)?, domain_id: Cbor::read(r)?, creator: Cbor::read(r)? }, Cbor::read(r)?))
    }
    let (place, genesis) = whole(raw, read).ok()?;
    match start(&place, &genesis) {
        Ok(rows) => Some(format!("{{\"code\":\"accepted\",\"root\":\"{}\"}}", hex(&Whole::of(rows).ok()?.root()))),
        Err(Stop::Refused(code)) => Some(format!("{{\"code\":\"{code}\"}}")),
        Err(Stop::Fault(_)) => None,
    }
}

/// The root of a state with these rows, and what shows each of these places in the tree of all topics, or that nothing is there.
fn answer_prove(raw: &[u8]) -> Option<String> {
    let (rows, keys) = whole(raw, |r| {
        r.tuple(2)?;
        let rows = list(r, row)?;
        let keys = list(r, key_at)?;
        Ok((rows, keys))
    }).ok()?;
    // As one tree, which has the same root as one with only the topics' roots
    let mut store = Store::new();
    let mut tree = store.build(&[0xa0], None).ok()?;
    let set = |store: &mut Store, tree: &mut chronolog_tree::Id, path: &[Vec<u8>], what: What| {
        *tree = store.edit(*tree, &[Edit { path, what }], None).ok()?;
        Some(())
    };
    let full = |(topic, table, key): &Key| [vec![layout::text(&topic.name())], ledger::tree::path(*table, key)].concat();
    for (key, row) in &rows {
        let path = full(key);
        for upto in 1..path.len() {
            if store.place(tree, &path[..upto]).ok()?.is_none() {
                set(&mut store, &mut tree, &path[..upto], What::Value(&[0xa0]))?;
            }
        }
        let mut value = Vec::new();
        write_bytes(&mut value, row);
        set(&mut store, &mut tree, &path, What::Value(&value))?;
    }
    let mut proofs = Vec::new();
    for key in &keys {
        store.start_recording();
        store.get(tree, &full(key)).ok()?;
        proofs.push(store.recorded(tree, false).ok()?);
    }
    let root = store.digest(tree);
    (root == Whole::of(rows.into_iter().collect()).ok()?.root()).then(|| format!("{{\"root\":\"{}\",\"proofs\":{}}}", hex(&root), hexes(proofs.into_iter())))
}

fn hexes<'a>(all: impl Iterator<Item = Vec<u8>> + 'a) -> String {
    format!("[{}]", all.map(|b| format!("\"{}\"", hex(&b))).collect::<Vec<_>>().join(","))
}
/// A decoded intent body, encoded again, with every id derived from it.
fn answer_tx(raw: &[u8]) -> Option<String> {
    let b: IntentBody = decode(raw).ok()?;
    let tx = b.tx_id();
    let signed = signed_payload(&b.log_id, &b.domain_id, &tx);
    Some(format!(
        "{{\"cbor\":\"{}\",\"txId\":\"{}\",\"planId\":\"{}\",\"sigPayload\":\"{}\"}}",
        hex(&encode(&b)),
        hex(&tx),
        hex(&b.plan_id()),
        hex(&signed),
    ))
}
fn answer_statement(raw: &[u8]) -> Option<String> {
    let s: SignedStatement = decode(raw).ok()?;
    Some(format!("{{\"digest\":\"{}\"}}", hex(&s.core.digest())))
}
/// One line's answer; none for a line that is no request.
pub fn answer(command: &str, line: &[u8]) -> Option<String> {
    let raw = unhex(line)?;
    match command {
        "run" => answer_run(&raw),
        "given" => answer_given(&raw),
        "transcript" => answer_transcript(&raw),
        "shown" => answer_shown(&raw),
        "company" => answer_company(&raw),
        "genesis" => answer_genesis(&raw),
        "prove" => answer_prove(&raw),
        "tx" => answer_tx(&raw),
        "statement" => answer_statement(&raw),
        _ => None,
    }
}
