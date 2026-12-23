//! What the Lean oracle answers (`formal/lean/Oracle/Main.lean`), answered by the ledger's rules in Rust, in
//! the same words: the suites give both the same lines and compare the answers.
use ledger::cbor::{decode, decode_part, encode, whole, Cbor, Malformed, Read, Reader};
use ledger::findings::{Home, LedgerRules, TopicRoot, Transaction};
use ledger::genesis::{start, Place};
use ledger::ids::{effect_id, hex, sha256, signed_payload, DomainId, Id};
use ledger::imports::ImportSource;
use ledger::judge::{finding_holds, Fact};
use ledger::kernel::{materialize, transition, Authority, Call, Findings, Intention, Outcome, Programs};
use ledger::messages::{judge_message, read_verdict, stage, Shown};
use ledger::program::{bound, Bound, open_payload, Checkable, Config, ConfigFormat, Payload};
use ledger::size::{most_rows, named_rows, BOUND};
use ledger::held::{Given, Topics};
use ledger::state::{Host, Key, Rows, Rule, State, Stop, Table, Tables, Topic, Verdict, Writes};
use ledger::types::{IntentBody, SignedStatement, VersionedObject};
use ledger::value::V;
use chronolog_tree::{layout, Edit, Store, What};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

pub mod host;
pub mod programs;
pub mod world;
#[cfg(target_arch = "wasm32")]
mod wasm;

/// The suites' double of a signature, the same relation as Lean's: they have no keys to sign with.
struct Double;
fn double(key: &[u8], message: &Id, signature: &[u8]) -> bool {
    let (hash, rest) = signature.split_at(32);
    hash == sha256(&[key, message].concat()) && rest.iter().all(|b| *b == 0)
}
impl Host for Double {
    fn verify(&self, key: &[u8], message: &Id, signature: &[u8]) -> Rule<bool> {
        Ok(double(key, message, signature))
    }
    fn judge(&self, module: &Id, message: &[u8]) -> Rule<Option<Verdict>> {
        Ok(Some(message).filter(|_| *module == host::MODULE).and_then(|m| host::other(double, m)).and_then(|said| read_verdict(&said).ok()))
    }
}

struct Step {
    payload: Rc<[u8]>,
    fact: Fact,
    cut_ms: u64,
    revoked: Vec<Id>,
    roles: Vec<(Id, Rc<[u8]>)>,
    open: bool,
    max_fuel: u64,
    sources: Vec<ImportSource>,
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
    /// Whether its steps can be shown to others.
    checkable: bool,
    state: Whole,
    steps: Vec<Step>,
}
fn list<T>(r: &mut Reader, mut read: impl FnMut(&mut Reader) -> Read<T>) -> Read<Vec<T>> {
    (0..r.array()?).map(|_| read(r)).collect()
}
fn source(r: &mut Reader) -> Read<ImportSource> {
    r.tuple(3)?;
    Ok(ImportSource { log_id: Cbor::read(r)?, domain_id: Cbor::read(r)?, committee: Cbor::read(r)? })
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
/// `[topic, table, key, row]`
fn row(r: &mut Reader) -> Read<(Key, Vec<u8>)> {
    r.tuple(4)?;
    Ok((key(r)?, r.bytes()?.to_vec()))
}
fn step(r: &mut Reader) -> Read<Step> {
    r.tuple(11)?;
    let role = |r: &mut Reader| {
        r.tuple(2)?;
        Ok((Cbor::read(r)?, Cbor::read(r)?))
    };
    Ok(Step {
        payload: Cbor::read(r)?,
        fact: Fact { at_ms: Cbor::read(r)?, id: Cbor::read(r)?, request: Cbor::read(r)?, author: Cbor::read(r)? },
        cut_ms: Cbor::read(r)?,
        revoked: Cbor::read(r)?,
        roles: list(r, role)?,
        open: Cbor::read(r)?,
        max_fuel: Cbor::read(r)?,
        sources: list(r, source)?,
    })
}
fn request(r: &mut Reader) -> Read<Request> {
    r.tuple(5)?;
    let (log_id, domain_id, checkable) = (Cbor::read(r)?, Cbor::read(r)?, Cbor::read(r)?);
    let state = Whole::of(list(r, row)?.into_iter().collect()).map_err(|_| Malformed)?;
    Ok(Request { log_id, domain_id, checkable, state, steps: list(r, step)? })
}

struct Answer {
    code: String,
    stage: u8,
    fuel: u64,
    effects: Vec<Intention>,
    outputs: Vec<VersionedObject>,
}
fn refused(code: &str, stage: u8, fuel: u64) -> Answer {
    Answer { code: code.into(), stage, fuel, effects: vec![], outputs: vec![] }
}
/// Runs a step on the state and writes what it leaves; none for a fault, which no request of the suites causes, and
/// for a step that counts more than its bytes said.
fn run(q: &mut Request, s: &Step) -> Option<Answer> {
    let Bound { fuel: most, uses, .. } = bound(s.max_fuel, &s.payload);
    q.state.open(uses.iter().map(|(topic, _)| *topic)).ok()?;
    if let Ok(x) = open_payload(s.max_fuel, &s.payload) {
        let (state, b) = (State { log_id: &q.log_id, domain_id: &q.domain_id, tables: &q.state.topics }, &x.transaction.intent.body);
        assert!(named_rows(&state, b, &x.named).len() + b.inputs.len() <= most_rows(b, &x.named), "it reaches more rows than its bytes say");
    }
    let (answer, writes) = judge(q, s)?;
    if answer.fuel > most {
        return None;
    }
    q.state.write(writes).ok()?;
    Some(answer)
}
/// What a step comes to, and what it would write.
fn judge(q: &Request, s: &Step) -> Option<(Answer, Writes)> {
    let x = match open_payload(s.max_fuel, &s.payload) {
        Ok(x) => x,
        Err((code, fuel)) => return Some((refused(code, 0, fuel), Writes::default())),
    };
    let holds = |finding: &[u8], evidence: &[u8], here: &State| finding_holds(finding, evidence, here, &Double);
    let call = Call {
        effective_time_ms: s.fact.at_ms,
        fact_id: s.fact.id,
        authority: Authority {
            cut_ms: s.cut_ms,
            keys: &x.transaction.keys,
            author: s.fact.author.as_ref().filter(|_| !q.checkable),
            revoked: &s.revoked,
            roles: &s.roles,
            programs: if s.open { Programs::Open } else { Programs::Genesis },
            sources: &s.sources,
            max_fuel: s.max_fuel,
        },
        effect_id: &|slot| effect_id(&s.fact.request, slot),
        statements: &x.transaction.statements,
        imports: &x.transaction.imports,
        named: &x.named,
        bytes: x.bytes,
        checkable: q.checkable,
        findings: Some(Findings { evidence: &x.evidence, holds: &holds }),
        vouches: None,
    };
    let state = State { log_id: &q.log_id, domain_id: &q.domain_id, tables: &q.state.topics };
    Some(match transition(&state, &x.transaction.intent, &call, &Double).ok()? {
        Outcome::Refused { code, stage, fuel } => (refused(&code, stage, fuel), Writes::default()),
        Outcome::Accepted(a) => (Answer { code: "accepted".into(), stage: 6, fuel: a.fuel, effects: a.effects, outputs: a.outputs }, a.writes),
    })
}
fn written(q: &Request, a: &Answer) -> String {
    let effects: Vec<String> = a.effects.iter().map(effect).collect();
    format!("{{\"code\":\"{}\",\"stage\":{},\"fuel\":{},\"root\":\"{}\",\"effects\":[{}]}}", a.code, a.stage, a.fuel, hex(&q.state.root()), effects.join(","))
}
fn answer_run(raw: &[u8]) -> Option<String> {
    let mut q = whole(raw, request).ok()?;
    let steps = std::mem::take(&mut q.steps);
    let all: Option<Vec<String>> = steps.iter().map(|s| run(&mut q, s).map(|a| written(&q, &a))).collect();
    Some(format!("[{}]", all?.join(",")))
}

/// A ledger that takes one step after another, for whoever makes up the next one from what the last one left.
pub struct Session(Request);
impl Session {
    /// Asked with a request, as `run` is.
    pub fn open(raw: &[u8]) -> Option<Self> {
        whole(raw, request).ok().map(Self)
    }
    /// One step more, and with its outcome the objects it made.
    pub fn step(&mut self, raw: &[u8]) -> Option<String> {
        let s = whole(raw, step).ok()?;
        let a = run(&mut self.0, &s)?;
        let row = written(&self.0, &a);
        Some(format!("{},\"outputs\":{}}}", &row[..row.len() - 1], hexes(a.outputs.iter().map(encode))))
    }
    pub fn row(&mut self, topic: &str, table: &str, key: &[u8]) -> Option<Vec<u8>> {
        let table = Table::ALL.iter().find(|t| t.name() == table)?;
        self.0.state.get(&(Topic::read(topic)?, *table, key.to_vec())).ok()?
    }
}

/// The same steps through the messages of the program, as a host sends them: for each step every message with its answer, in hex, and before the others the
/// one that asks what the step can count. A request with roles, revoked keys or a cut has none, since the program has no such thing.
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
    let mut steps = std::mem::take(&mut q.steps);
    // A step does not show yet who signed its entry, so elsewhere nobody's signature on that counts
    if shown {
        steps.iter_mut().for_each(|s| s.fact.author = None);
    }
    // Before the program hears anything: what it kept of a talk that nobody gets would change the next one
    if steps.iter().any(|s| s.cut_ms != 0 || !s.revoked.is_empty() || !s.roles.is_empty()) || steps.windows(2).any(|two| two[1].fact.at_ms < two[0].fact.at_ms) {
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
        let home = q.checkable.then(|| Checkable { home: Home { log_id: [0; 32], domain_id: q.domain_id.clone() } });
        let programs = if s.open { Programs::Open } else { Programs::Genesis };
        let config = encode(&Config { format: ConfigFormat::V1, max_fuel: s.max_fuel, sources: s.sources.clone(), programs, checkable: home });
        let place = host::Place { log: q.log_id, domain: q.domain_id.to_string(), creator: vec![], module: host::MODULE, config, keys: vec![] };
        let fact = host::Fact { id: s.fact.id, request: s.fact.request, at_ms: s.fact.at_ms, author: s.fact.author.as_ref().map(|key| key.to_vec()), payload: s.payload.to_vec() };
        host.said = Some(Vec::new());
        let most = host.bound(&place, &[&fact.payload])[0].0;
        let mut done = host.run(shelf, &place, &state, &[fact], host::Wants { trace: shown.then_some("evidence"), ..host::Wants::default() });
        let own = run(&mut q, s)?;
        let judged = &done.judged[0];
        let same = judged.fuel <= most && judged.code == own.code && judged.stage == stage(own.stage) && judged.fuel == own.fuel && done.state == q.state.roots.iter().map(|(topic, root)| (topic.name(), *root)).collect::<host::State>();
        assert!(same, "the program says {judged:?} with {} topics, the rules {}", done.state.len(), written(&q, &own));
        let mut talk = host.said.take()?;
        if shown {
            let topics: Vec<TopicRoot> = done.topics.iter().map(|name| TopicRoot { name: name[..].into(), root: state.get(name).copied() }).collect();
            let rules = LedgerRules { log_id: q.log_id, domain_id: q.domain_id.clone(), config: place.config.into(), module: place.module };
            let witness = done.trace.remove(0).witness.unwrap_or_default();
            // What nobody would run at home: evidence, which no such step has, what cannot be read, and what is over the bound
            let brought = decode::<Payload>(&s.payload).ok().filter(|p| p.evidence.is_empty() && p.transaction.len() <= BOUND && witness.len() <= BOUND);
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
fn effect(e: &Intention) -> String {
    format!("{{\"id\":\"{}\",\"slot\":\"{}\",\"topic\":\"{}\",\"payload\":\"{}\"}}", hex(&e.id), e.slot, e.topic, hex(&e.payload))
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
        ledger::cbor::write_bytes(&mut value, row);
        let record = <&[u8; 64]>::try_from(&row[..]).ok().filter(|_| key.1.has_records());
        set(&mut store, &mut tree, &path, record.map_or(What::Value(&value), What::Record))?;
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
    let outputs = materialize(&b, &tx).ok()?;
    let signed = signed_payload(&b.log_id, &b.domain_id, &tx);
    let versions: Vec<String> = outputs.iter().map(|o| format!("\"{}\"", o.version)).collect();
    Some(format!(
        "{{\"cbor\":\"{}\",\"txId\":\"{}\",\"planId\":\"{}\",\"sigPayload\":\"{}\",\"objectIds\":{},\"versions\":[{}],\"objects\":{}}}",
        hex(&encode(&b)),
        hex(&tx),
        hex(&b.plan_id()),
        hex(&signed),
        hexes(outputs.iter().map(|o| o.object_id.to_vec())),
        versions.join(","),
        hexes(outputs.iter().map(encode)),
    ))
}
fn answer_statement(raw: &[u8]) -> Option<String> {
    let s: SignedStatement = decode(raw).ok()?;
    Some(format!("{{\"digest\":\"{}\"}}", hex(&s.core.digest())))
}
/// A program by itself: what it says and in how many steps. Why a request is refused before the first one is not for anybody to know.
fn answer_call(raw: &[u8]) -> String {
    let said = V::decode(&crl_core::respond(Some(raw))).expect("an answer");
    let (code, fuel) = (said.field("code").expect("a code"), said.field("fuelUsed").and_then(V::num).expect("steps"));
    let code = match code.string() {
        Ok("cbor:invalid" | "type:mismatch") => "refused",
        Ok(code) => code,
        Err(_) => "accept",
    };
    format!("{{\"code\":\"{code}\",\"fuel\":{fuel}}}")
}
/// One line's answer; none for a line that is no request.
pub fn answer(command: &str, line: &[u8]) -> Option<String> {
    let raw = unhex(line)?;
    match command {
        "run" => answer_run(&raw),
        "transcript" => answer_transcript(&raw),
        "shown" => answer_shown(&raw),
        "company" => answer_company(&raw),
        "genesis" => answer_genesis(&raw),
        "prove" => answer_prove(&raw),
        "tx" => answer_tx(&raw),
        "statement" => answer_statement(&raw),
        "crl" => Some(answer_call(&raw)),
        "crl-request" => {
            let v = V::decode(&raw).ok()?;
            let [seed, base] = v.items().ok()? else { return None };
            programs::request(seed.num().ok()?, base.raw().ok()?).map(|b| hex(&b))
        }
        _ => None,
    }
}
