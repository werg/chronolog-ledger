//! What the Lean oracle answers (`formal/lean/Oracle/Main.lean`), answered by the ledger's rules in Rust, in
//! the same words: the suites give both the same lines and compare the answers.
use ledger::value::V;
use ledger::cbor::{decode, decode_part, encode, whole, Canonical, Cbor, Malformed, MAX_PART_BYTES, Read, Reader};
use ledger::genesis::{genesis_rows, Genesis};
use ledger::ids::{hex, sha256, signed_payload, Id, PublicKey};
use ledger::imports::{ImportSource, LedgerImport};
use ledger::judge::{finding_holds, Bench, Limited};
use ledger::kernel::{materialize, transition, Authority, Call, Findings, Outcome, Programs};
use ledger::state::{apply, Fault, Host, Key, Rows, Rule, State, Stop, Table, Tables, Writes};
use ledger::work;
use ledger::types::{IntentBody, SignedStatement, TransitionIntent};
use std::{fmt::Write, rc::Rc};

pub mod programs;
mod prolly;
#[cfg(target_arch = "wasm32")]
mod meter;
#[cfg(target_arch = "wasm32")]
mod wasm;

/// The suites' double of a signature, the same relation as Lean's: they have no keys to sign with.
struct Double;
impl Host for Double {
    fn verify(&self, key: &[u8], message: &Id, signature: &[u8]) -> bool {
        let (hash, rest) = signature.split_at(32);
        hash == sha256(&[key, message].concat()) && rest.iter().all(|b| *b == 0)
    }
    fn proves(&self, root: &Id, row: &Key, value: Option<&[u8]>, proof: &[u8]) -> bool {
        prolly::proves(root, row, value, proof)
    }
}
/// `run` has no other ledger's interpreter and no witness, so no finding that takes running anything holds.
impl Bench for Double {
    fn interpreter(&self) -> Id {
        [0; 32]
    }
    fn witnessed<'a>(&'a self, _: &Id, _: &[u8]) -> Rule<Box<dyn Limited + 'a>> {
        Err(Stop::Fault(Fault::State("witness")))
    }
}

struct Step {
    intent: Rc<[u8]>,
    at_ms: u64,
    fact_id: Id,
    cut_ms: u64,
    keys: Option<Vec<Rc<[u8]>>>,
    revoked: Vec<Id>,
    roles: Vec<(Id, Rc<[u8]>)>,
    open: bool,
    max_fuel: u64,
    statements: Vec<Rc<[u8]>>,
    sources: Option<Vec<ImportSource>>,
    imports: Vec<Rc<[u8]>>,
    evidence: Vec<Rc<[u8]>>,
}
struct Request {
    log_id: Id,
    domain_id: Rc<str>,
    keys: Vec<Rc<[u8]>>,
    sources: Vec<ImportSource>,
    rows: Rows,
    steps: Vec<Step>,
}
fn list<T>(r: &mut Reader, mut read: impl FnMut(&mut Reader) -> Read<T>) -> Read<Vec<T>> {
    (0..r.array()?).map(|_| read(r)).collect()
}
fn source(r: &mut Reader) -> Read<ImportSource> {
    r.tuple(3)?;
    Ok(ImportSource { log_id: Cbor::read(r)?, domain_id: Cbor::read(r)?, committee: Cbor::read(r)? })
}
fn unhex(text: &[u8]) -> Option<Vec<u8>> {
    let digit = |c: u8| (c as char).to_digit(16).map(|d| d as u8);
    text.chunks(2).map(|two| Some(digit(two[0])? << 4 | digit(*two.get(1)?)?)).collect()
}
fn row(r: &mut Reader) -> Read<(Key, Vec<u8>)> {
    r.tuple(2)?;
    let (table, key) = r.text()?.split_once('/').ok_or(Malformed)?;
    let table = *Table::ALL.iter().find(|t| t.name() == table).ok_or(Malformed)?;
    Ok(((table, unhex(key.as_bytes()).ok_or(Malformed)?), r.bytes()?.to_vec()))
}
fn step(r: &mut Reader) -> Read<Step> {
    r.tuple(13)?;
    let role = |r: &mut Reader| {
        r.tuple(2)?;
        Ok((Cbor::read(r)?, Cbor::read(r)?))
    };
    Ok(Step {
        intent: Cbor::read(r)?,
        at_ms: Cbor::read(r)?,
        fact_id: Cbor::read(r)?,
        cut_ms: Cbor::read(r)?,
        keys: Cbor::read(r)?,
        revoked: Cbor::read(r)?,
        roles: list(r, role)?,
        open: Cbor::read(r)?,
        max_fuel: Cbor::read(r)?,
        statements: Cbor::read(r)?,
        sources: r.some().then(|| list(r, source)).transpose()?,
        imports: Cbor::read(r)?,
        evidence: Cbor::read(r)?,
    })
}
fn request(r: &mut Reader) -> Read<Request> {
    r.tuple(6)?;
    Ok(Request {
        log_id: Cbor::read(r)?,
        domain_id: Cbor::read(r)?,
        keys: Cbor::read(r)?,
        sources: list(r, source)?,
        rows: list(r, row)?.into_iter().collect(),
        steps: list(r, step)?,
    })
}

struct Effect {
    id: Id,
    slot: String,
    topic: &'static str,
    payload: Vec<u8>,
}
struct Answer {
    code: String,
    stage: u8,
    fuel: u64,
    effects: Vec<Effect>,
}
fn refused(code: &str, stage: u8, fuel: u64) -> Answer {
    Answer { code: code.into(), stage, fuel, effects: vec![] }
}
/// The keys a step brings, and how many bytes it is beside evidence.
fn brought<'a>(q: &'a Request, s: &'a Step) -> (&'a [Rc<[u8]>], usize) {
    let keys = s.keys.as_ref().unwrap_or(&q.keys);
    (keys, [&s.statements, &s.imports, keys].into_iter().flatten().map(|b| b.len()).sum::<usize>() + s.intent.len())
}
/// The most it can count, told from its bytes.
fn bound(q: &Request, at: usize) -> u64 {
    let s = &q.steps[at];
    work::bound(s.max_fuel, &s.intent, brought(q, s).1, &s.evidence)
}
/// Run a step on the rows and write what it leaves; none for a fault, which no request of the suites causes, and
/// for a step that counts more than its bytes said.
fn run(q: &mut Request, at: usize) -> Option<Answer> {
    let (answer, writes) = judge(q, at, &Double)?;
    if answer.fuel > bound(q, at) {
        return None;
    }
    apply(&mut q.rows, writes);
    Some(answer)
}
/// What a step comes to, and what it would write.
fn judge(q: &Request, at: usize, host: &impl Bench) -> Option<(Answer, Writes)> {
    let refused = |code: &str, stage, fuel| (refused(code, stage, fuel), Writes::new());
    let s = &q.steps[at];
    let (given, bytes) = brought(q, s);
    // What costs too much by its bytes alone is not decoded
    let weight = work::of_bytes(bytes, &s.evidence);
    if weight > s.max_fuel {
        return Some(refused("bounds:exceeded", 0, weight));
    }
    let malformed = || Some(refused("codec:invalid_cbor", 0, weight));
    let all = |xs: &[Rc<[u8]>]| -> Read<Vec<SignedStatement>> { xs.iter().map(|b| decode_part(b)).collect() };
    let imports: Read<Vec<LedgerImport>> = s.imports.iter().map(|b| decode_part(b)).collect();
    let (Ok(intent), Ok(statements), Ok(imports)) = (decode_part::<TransitionIntent>(&s.intent), all(&s.statements), imports) else {
        return malformed();
    };
    if s.evidence.iter().any(|e| e.len() > MAX_PART_BYTES) {
        return malformed();
    }
    // A key of another length is nobody's
    let keys: Vec<PublicKey> = given.iter().filter_map(|k| decode(&encode(k)).ok()).collect();
    let holds = |finding: &[u8], evidence: &[u8], here: &State| finding_holds(finding, evidence, here, host);
    let call = Call {
        at_ms: s.at_ms,
        fact_id: s.fact_id,
        authority: Authority {
            cut_ms: s.cut_ms,
            keys: &keys,
            revoked: &s.revoked,
            roles: &s.roles,
            programs: if s.open { Programs::Open } else { Programs::Genesis },
            sources: s.sources.as_ref().unwrap_or(&q.sources),
            max_fuel: s.max_fuel,
        },
        effect_id: &|slot| sha256(slot.as_bytes()),
        statements: &statements,
        imports: &imports,
        bytes,
        findings: Some(Findings { evidence: &s.evidence, holds: &holds }),
        vouches: None,
    };
    let state = State { log_id: &q.log_id, domain_id: &q.domain_id, tables: &q.rows };
    Some(match transition(&state, &intent, &call, host).ok()? {
        Outcome::Refused { code, stage, fuel } => refused(&code, stage, fuel),
        Outcome::Accepted(a) => {
            let effects = a.effects.into_iter().map(|e| Effect { id: e.id, slot: e.slot, topic: e.topic, payload: e.payload });
            (Answer { code: "accepted".into(), stage: 6, fuel: a.fuel, effects: effects.collect() }, a.writes)
        }
    })
}
fn answer_run(raw: &[u8]) -> Option<String> {
    let mut q = whole(raw, request).ok()?;
    let mut out = String::from("[");
    for at in 0..q.steps.len() {
        let a = run(&mut q, at)?;
        let effects: Vec<String> = a.effects.iter().map(effect).collect();
        let sep = if at == 0 { "" } else { "," };
        let root = hex(&prolly::root(&q.rows));
        let effects = effects.join(",");
        write!(out, "{sep}{{\"code\":\"{}\",\"stage\":{},\"fuel\":{},\"root\":\"{root}\",\"effects\":[{effects}]}}", a.code, a.stage, a.fuel).ok()?;
    }
    out.push(']');
    Some(out)
}
fn effect(e: &Effect) -> String {
    format!("{{\"id\":\"{}\",\"slot\":\"{}\",\"topic\":\"{}\",\"payload\":\"{}\"}}", hex(&e.id), e.slot, e.topic, hex(&e.payload))
}

fn genesis(r: &mut Reader) -> Read<Genesis> {
    fn nested<T: Cbor>(r: &mut Reader) -> Read<Vec<T>> {
        list(r, |r| decode(r.bytes()?))
    }
    r.tuple(6)?;
    let (log_id, domain_id) = (Cbor::read(r)?, Cbor::read(r)?);
    let programs = list(r, |r| Canonical::new(r.bytes()?.into()))?;
    Ok(Genesis { log_id, domain_id, programs, resources: nested(r)?, accounts: Cbor::read(r)?, objects: nested(r)? })
}
/// The root of the state a genesis starts from, or why it is refused.
fn answer_genesis(raw: &[u8]) -> Option<String> {
    match genesis_rows(&whole(raw, genesis).ok()?) {
        Ok(rows) => Some(format!("{{\"code\":\"accepted\",\"root\":\"{}\"}}", hex(&prolly::root(&rows)))),
        Err(Stop::Refused(code)) => Some(format!("{{\"code\":\"{code}\"}}")),
        Err(Stop::Fault(_)) => None,
    }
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
fn answer_proof(raw: &[u8]) -> Option<String> {
    let v = V::decode(raw).ok()?;
    let [root, key, value, proof] = v.items().ok()? else { return None };
    let value = if *value == V::Null { None } else { Some(value.raw().ok()?.to_vec()) };
    let root = root.raw().ok()?.try_into().ok()?;
    Some(prolly::check(&root, key.raw().ok()?, value, proof.raw().ok()?).unwrap_or(false).to_string())
}

/// Another ledger's states, whole and each under the hash of the witness that stands for it, and the
/// signatures that are good: what `finding` judges by.
struct Shown {
    crl: Id,
    states: Vec<(Id, Rows)>,
    signed: Vec<Id>,
}
impl Host for Shown {
    fn verify(&self, key: &[u8], message: &Id, signature: &[u8]) -> bool {
        self.signed.contains(&sha256(&[key, message, signature].concat()))
    }
    fn proves(&self, root: &Id, row: &Key, value: Option<&[u8]>, proof: &[u8]) -> bool {
        prolly::proves(root, row, value, proof)
    }
}
/// The state with a root, whole; none when the witness has no such state, which shows when it is read.
struct Whole<'a>(Option<&'a Rows>);
impl<'a> Whole<'a> {
    fn rows(&self) -> Rule<&'a Rows> {
        self.0.ok_or(Stop::Fault(Fault::State("witness")))
    }
}
impl Tables for Whole<'_> {
    fn get(&self, table: Table, key: &[u8]) -> Rule<Option<Vec<u8>>> {
        Tables::get(self.rows()?, table, key)
    }
}
impl Limited for Whole<'_> {
    // Whole states have no nodes to count
    fn limit(&mut self, _: usize) {}
    fn after(&self, writes: &Writes) -> Rule<Id> {
        let mut rows = self.rows()?.clone();
        apply(&mut rows, writes.clone());
        Ok(prolly::root(&rows))
    }
}
impl Bench for Shown {
    fn interpreter(&self) -> Id {
        self.crl
    }
    fn witnessed<'a>(&'a self, root: &Id, witness: &[u8]) -> Rule<Box<dyn Limited + 'a>> {
        let mut held = self.states.iter().filter(|(hash, _)| *hash == sha256(witness)).map(|(_, rows)| rows).peekable();
        held.peek().ok_or(Stop::Fault(Fault::State("witness")))?;
        Ok(Box::new(Whole(held.find(|rows| prolly::root(rows) == *root))))
    }
}
/// Whether the ledger with these rows finds what it is told, on that evidence.
fn answer_finding(raw: &[u8]) -> Option<String> {
    let read = |r: &mut Reader| -> Read<bool> {
        r.tuple(8)?;
        let (log_id, domain_id): (Id, Rc<str>) = (Cbor::read(r)?, Cbor::read(r)?);
        let here: Rows = list(r, row)?.into_iter().collect();
        let crl = Cbor::read(r)?;
        let state = |r: &mut Reader| {
            r.tuple(2)?;
            Ok((Cbor::read(r)?, list(r, row)?.into_iter().collect()))
        };
        let bench = Shown { crl, states: list(r, state)?, signed: Cbor::read(r)? };
        let (finding, evidence) = (r.bytes()?, r.bytes()?);
        let here = State { log_id: &log_id, domain_id: &domain_id, tables: &here };
        finding_holds(finding, evidence, &here, &bench).map_err(|_| Malformed)
    };
    whole(raw, read).ok().map(|holds| holds.to_string())
}

/// One line's answer; none for a line that is no request.
pub fn answer(command: &str, line: &[u8]) -> Option<String> {
    let raw = unhex(line)?;
    match command {
        "run" => answer_run(&raw),
        "genesis" => answer_genesis(&raw),
        "tx" => answer_tx(&raw),
        "statement" => answer_statement(&raw),
        "proof-check" => answer_proof(&raw),
        "finding" => answer_finding(&raw),
        "crl-request" => {
            let v = V::decode(&raw).ok()?;
            let [seed, base] = v.items().ok()? else { return None };
            programs::request(seed.num().ok()?, base.raw().ok()?).map(|b| hex(&b))
        }
        _ => None,
    }
}
