//! What the Lean oracle answers (`formal/lean/Oracle/Main.lean`), answered by the ledger's rules in Rust, in
//! the same words: the suites give both the same lines and compare the answers.
use ledger::cbor::{decode, encode, whole, Cbor, Malformed, Read, Reader};
use ledger::findings::Home;
use ledger::genesis::{start, Place};
use ledger::ids::{effect_id, hex, sha256, signed_payload, DomainId, Id};
use ledger::imports::ImportSource;
use ledger::judge::{finding_holds, Fact};
use ledger::kernel::{materialize, transition, Authority, Call, Findings, Intention, Outcome, Programs};
use ledger::messages::stage;
use ledger::program::{bound, open_payload, Checkable, Config, ConfigFormat};
use ledger::state::{Host, Key, Rows, Rule, State, Stop, Table, Tables, Verdict, Writes};
use ledger::tree::Tree;
use ledger::types::{IntentBody, SignedStatement, VersionedObject};
use ledger::value::V;
use std::rc::Rc;

pub mod host;
pub mod programs;
#[cfg(target_arch = "wasm32")]
mod wasm;

/// The suites' double of a signature, the same relation as Lean's: they have no keys to sign with.
struct Double;
impl Host for Double {
    fn verify(&self, key: &[u8], message: &Id, signature: &[u8]) -> Rule<bool> {
        let (hash, rest) = signature.split_at(32);
        Ok(hash == sha256(&[key, message].concat()) && rest.iter().all(|b| *b == 0))
    }
    /// Nobody can be asked here, so no finding that takes another program holds.
    fn judge(&self, _: &Id, _: &[u8]) -> Rule<Option<Verdict>> {
        Ok(None)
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
struct Request {
    log_id: Id,
    domain_id: DomainId,
    /// Whether its steps can be shown to others.
    checkable: bool,
    tree: Tree,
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
fn row(r: &mut Reader) -> Read<(Key, Vec<u8>)> {
    r.tuple(3)?;
    let name = r.text()?;
    let table = *Table::ALL.iter().find(|t| t.name() == name).ok_or(Malformed)?;
    Ok(((table, r.bytes()?.to_vec()), r.bytes()?.to_vec()))
}
fn step(r: &mut Reader) -> Read<Step> {
    r.tuple(10)?;
    let role = |r: &mut Reader| {
        r.tuple(2)?;
        Ok((Cbor::read(r)?, Cbor::read(r)?))
    };
    Ok(Step {
        payload: Cbor::read(r)?,
        fact: Fact { at_ms: Cbor::read(r)?, id: Cbor::read(r)?, request: Cbor::read(r)? },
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
    let tree = Tree::of(&list(r, row)?.into_iter().collect::<Rows>(), None).map_err(|_| Malformed)?;
    Ok(Request { log_id, domain_id, checkable, tree, steps: list(r, step)? })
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
    let (answer, writes) = judge(q, s)?;
    if answer.fuel > bound(s.max_fuel, &s.payload) {
        return None;
    }
    q.tree.write(writes).ok()?;
    q.tree.commit(false).ok()?;
    Some(answer)
}
/// What a step comes to, and what it would write.
fn judge(q: &Request, s: &Step) -> Option<(Answer, Writes)> {
    let x = match open_payload(s.max_fuel, &s.payload) {
        Ok(x) => x,
        Err((code, fuel)) => return Some((refused(code, 0, fuel), Writes::new())),
    };
    let holds = |finding: &[u8], evidence: &[u8], here: &State| finding_holds(finding, evidence, here, &Double);
    let call = Call {
        effective_time_ms: s.fact.at_ms,
        fact_id: s.fact.id,
        authority: Authority {
            cut_ms: s.cut_ms,
            keys: &x.transaction.keys,
            revoked: &s.revoked,
            roles: &s.roles,
            programs: if s.open { Programs::Open } else { Programs::Genesis },
            sources: &s.sources,
            max_fuel: s.max_fuel,
        },
        effect_id: &|slot| effect_id(&s.fact.request, slot),
        statements: &x.transaction.statements,
        imports: &x.transaction.imports,
        bytes: x.bytes,
        checkable: q.checkable,
        findings: Some(Findings { evidence: &x.evidence, holds: &holds }),
        vouches: None,
    };
    let state = State { log_id: &q.log_id, domain_id: &q.domain_id, tables: &q.tree };
    Some(match transition(&state, &x.transaction.intent, &call, &Double).ok()? {
        Outcome::Refused { code, stage, fuel } => (refused(&code, stage, fuel), Writes::new()),
        Outcome::Accepted(a) => (Answer { code: "accepted".into(), stage: 6, fuel: a.fuel, effects: a.effects, outputs: a.outputs }, a.writes),
    })
}
fn written(q: &Request, a: &Answer) -> String {
    let effects: Vec<String> = a.effects.iter().map(effect).collect();
    format!("{{\"code\":\"{}\",\"stage\":{},\"fuel\":{},\"root\":\"{}\",\"effects\":[{}]}}", a.code, a.stage, a.fuel, hex(&q.tree.root()), effects.join(","))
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
    pub fn row(&self, table: &str, key: &[u8]) -> Option<Vec<u8>> {
        let table = Table::ALL.iter().find(|t| t.name() == table)?;
        self.0.tree.get(*table, key).ok()?
    }
}

/// The same steps through the messages of the program, as a host sends them: every message with its answer, in hex. A request with roles, revoked
/// keys or a cut has none, since the program has no such thing.
fn answer_transcript(raw: &[u8]) -> Option<String> {
    let mut q = whole(raw, request).ok()?;
    let steps = std::mem::take(&mut q.steps);
    let mut shelf = host::Shelf::default();
    let mut host = host::Host::default();
    let mut root = host.put(&mut shelf, &mut q.tree);
    host.said = Some(Vec::new());
    let mut since = 0;
    for s in &steps {
        if s.cut_ms != 0 || !s.revoked.is_empty() || !s.roles.is_empty() || s.fact.at_ms < since {
            return Some("[]".into());
        }
        since = s.fact.at_ms;
        let home = q.checkable.then(|| Checkable { home: Home { log_id: [0; 32], domain_id: q.domain_id.clone() } });
        let programs = if s.open { Programs::Open } else { Programs::Genesis };
        let config = encode(&Config { format: ConfigFormat::V1, max_fuel: s.max_fuel, sources: s.sources.clone(), programs, checkable: home });
        let place = host::Place { log: q.log_id, domain: q.domain_id.to_string(), creator: vec![], module: [0; 32], config, keys: vec![] };
        let fact = host::Fact { id: s.fact.id, request: s.fact.request, at_ms: s.fact.at_ms, payload: s.payload.to_vec() };
        let done = host.run(&mut shelf, &place, &root, &[fact], "none");
        let own = run(&mut q, s)?;
        let judged = &done.judged[0];
        let same = judged.code == own.code && judged.stage == stage(own.stage) && judged.fuel == own.fuel && done.root == q.tree.root();
        assert!(same, "the program says {judged:?} with the root {}, the rules {}", hex(&done.root), written(&q, &own));
        root = done.root;
    }
    let said: Vec<String> = host.said.iter().flatten().map(|(message, answer)| format!("[\"{}\",\"{}\"]", hex(message), hex(answer))).collect();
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
        Ok(rows) => Some(format!("{{\"code\":\"accepted\",\"root\":\"{}\"}}", hex(&Tree::of(&rows, None).ok()?.root()))),
        Err(Stop::Refused(code)) => Some(format!("{{\"code\":\"{code}\"}}")),
        Err(Stop::Fault(_)) => None,
    }
}

/// The root of a state with these rows, and what shows each of these places in it, or that nothing is there.
fn answer_prove(raw: &[u8]) -> Option<String> {
    fn key(r: &mut Reader) -> Read<Key> {
        r.tuple(2)?;
        let name = r.text()?;
        Ok((*Table::ALL.iter().find(|t| t.name() == name).ok_or(Malformed)?, r.bytes()?.to_vec()))
    }
    let (rows, keys) = whole(raw, |r| {
        r.tuple(2)?;
        Ok((list(r, row)?, list(r, key)?))
    }).ok()?;
    let mut tree = Tree::of(&rows.into_iter().collect::<Rows>(), None).ok()?;
    let proofs: Option<Vec<Vec<u8>>> = keys.iter().map(|(table, key)| {
        let before = tree.at();
        tree.record();
        tree.get(*table, key).ok()?;
        Some(tree.witness(before, false).ok()?.0)
    }).collect();
    Some(format!("{{\"root\":\"{}\",\"proofs\":{}}}", hex(&tree.root()), hexes(proofs?.into_iter())))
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
    let request = b.request_key().map_or("null".into(), |k| format!("\"{}\"", hex(&k)));
    let versions: Vec<String> = outputs.iter().map(|o| format!("\"{}\"", o.version)).collect();
    Some(format!(
        "{{\"cbor\":\"{}\",\"txId\":\"{}\",\"planId\":\"{}\",\"sigPayload\":\"{}\",\"requestKey\":{request},\"objectIds\":{},\"versions\":[{}],\"objects\":{}}}",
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
/// One line's answer; none for a line that is no request.
pub fn answer(command: &str, line: &[u8]) -> Option<String> {
    let raw = unhex(line)?;
    match command {
        "run" => answer_run(&raw),
        "transcript" => answer_transcript(&raw),
        "genesis" => answer_genesis(&raw),
        "prove" => answer_prove(&raw),
        "tx" => answer_tx(&raw),
        "statement" => answer_statement(&raw),
        "crl-request" => {
            let v = V::decode(&raw).ok()?;
            let [seed, base] = v.items().ok()? else { return None };
            programs::request(seed.num().ok()?, base.raw().ok()?).map(|b| hex(&b))
        }
        _ => None,
    }
}
