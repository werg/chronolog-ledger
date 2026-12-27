//! The ledger's rules on plain rows, for the suites: what the Lean oracle answers (`formal/lean/Oracle/Main.lean`), answered in the same words, so they give both
//! the same requests and compare the answers. How a log runs the rules, with states in parts and by Chronolog's words, is no matter here (`crates/ledger/module`).
use ledger::admission::AdmissionPolicy;
use ledger::cbor::{decode, encode, head, whole, write_bytes, write_text, Cbor, Malformed, Read, Reader};
use ledger::findings::Home;
use ledger::genesis::{start, Place};
use ledger::ids::{hex, sha256, signed_payload, DomainId, Id, SIGNATURE_BYTES};
use ledger::intent::IntentBody;
use ledger::types::SignedStatement;
use ledger::judge::{finding_holds, Fact};
use ledger::kernel::{Programs, ACCEPTED};
use ledger::program::{self, bound, open_payload, Checkable, Config, ConfigFormat};
use ledger::kernel::Judges;
use ledger::state::{Add, Balance, Host, Key, Program, Rows, Rule, State, Stop, Table, Tables, Topic, Writes};
use ledger::topics::{Told, Uses};
use std::cell::RefCell;
use std::rc::Rc;

pub mod entries;
pub mod things;
pub mod tree;
use tree::{prove, Roots};

/// What the rules ask beside the state, as a suite has it.
#[derive(Clone, Copy)]
pub struct Suite {
    pub verify: fn(&Id, &[u8], &[u8]) -> bool,
    /// What another program says of a step (`Host::verdict`).
    pub verdict: fn(&Id, &[u8]) -> Option<Vec<u8>>,
}
impl Host for Suite {
    fn verify(&self, by: &Id, message: &[u8], signature: &[u8]) -> Rule<bool> {
        Ok((self.verify)(by, message, signature))
    }
    fn ask(&self, Program { bytes, fuel, .. }: &Program, question: &[u8]) -> Rule<Option<Vec<u8>>> {
        Ok(things::run(bytes, *fuel, question))
    }
}
impl Judges for Suite {
    fn verdict(&self, module: &Id, question: &[u8]) -> Rule<Option<Vec<u8>>> {
        Ok((self.verdict)(module, question))
    }
}
/// For the tests of this crate, whose people have no keys: a relation of who signed what, and no other program.
pub const DOUBLE: Suite = Suite { verify: |by, message, signature| sign(by, message) == signature, verdict: |_, _| None };
pub fn sign(by: &Id, message: &[u8]) -> Vec<u8> {
    let mut signature = sha256(&[&by[..], message].concat()).to_vec();
    signature.resize(SIGNATURE_BYTES, 0);
    signature
}

/// What was found out for a step beside its bytes and the state: which signatures hold, what the programs of things said, and whether its findings hold. The
/// model in Lean gets all that as given, and has to ask for the same.
#[derive(Default)]
struct Found {
    signed: Vec<[Vec<u8>; 3]>,
    asked: Vec<(Id, u32, Vec<u8>, Option<Vec<u8>>)>,
    held: Vec<(Vec<u8>, Vec<u8>, Result<bool, String>)>,
}
struct Noting(Suite, RefCell<Found>);
impl Host for Noting {
    fn verify(&self, by: &Id, message: &[u8], signature: &[u8]) -> Rule<bool> {
        let holds = self.0.verify(by, message, signature)?;
        if holds {
            self.1.borrow_mut().signed.push([by.to_vec(), message.to_vec(), signature.to_vec()]);
        }
        Ok(holds)
    }
    fn ask(&self, program: &Program, question: &[u8]) -> Rule<Option<Vec<u8>>> {
        let said = self.0.ask(program, question)?;
        self.1.borrow_mut().asked.push((program.id, program.fuel, question.to_vec(), said.clone()));
        Ok(said)
    }
}
impl Judges for Noting {
    fn verdict(&self, module: &Id, question: &[u8]) -> Rule<Option<Vec<u8>>> {
        self.0.verdict(module, question)
    }
}

/// Rows of which a fact sees no topics but those that its bytes name.
struct Seen<'a>(&'a Rows, &'a Uses);
impl Tables for Seen<'_> {
    fn get(&self, key: &Key) -> Rule<Option<Vec<u8>>> {
        assert!(self.1.sees(&key.0), "it reads in {}, which its bytes don't name", key.0.name());
        Tables::get(self.0, key)
    }
}

/// One ledger with all its rows.
pub struct Ledger {
    log_id: Id,
    domain_id: DomainId,
    pub rows: Rows,
    roots: Roots,
}
impl Clone for Ledger {
    fn clone(&self) -> Self {
        Self::new(self.log_id, self.domain_id.clone(), self.rows.clone())
    }
}
/// What came of a fact.
pub struct Ran {
    pub code: String,
    pub stage: u8,
    /// What its bytes count.
    pub fuel: u64,
    pub lasts: bool,
    /// What whoever puts entries in order is told of its topics.
    pub uses: Vec<Told>,
}
impl Ledger {
    pub fn new(log_id: Id, domain_id: DomainId, rows: Rows) -> Self {
        Self { log_id, roots: Roots::of(&domain_id, &rows), domain_id, rows }
    }
    pub fn root(&self) -> Id {
        self.roots.root()
    }
    /// The rules by which a step is judged, if somebody can read them.
    fn rules(&self, module: Id, config: &[u8]) -> Read<program::Ledger> {
        program::Ledger::open(Place { log_id: self.log_id, domain_id: self.domain_id.clone(), creator: [0; 32] }, module, config)
    }
    pub fn run(&mut self, module: Id, config: &[u8], fact: &Fact, payload: &[u8], host: &Suite) -> Option<Ran> {
        self.noted(module, config, fact, payload, &Noting(*host, RefCell::default()))
    }
    fn noted(&mut self, module: Id, config: &[u8], fact: &Fact, payload: &[u8], host: &Noting) -> Option<Ran> {
        let ledger = self.rules(module, config).ok()?;
        let x = open_payload(ledger.config.max_fuel, payload);
        let bound = bound(open_payload(ledger.config.max_fuel, payload));
        let holds = |finding: &[u8], evidence: &[u8], here: &State| {
            let holds = finding_holds(finding, evidence, here, &host.0);
            let held = match &holds {
                Ok(holds) => Ok(*holds),
                Err(Stop::Refused(code)) => Err(code.to_string()),
                Err(_) => return holds,
            };
            host.1.borrow_mut().held.push((finding.to_vec(), evidence.to_vec(), held));
            holds
        };
        let judged = ledger.decide(&Seen(&self.rows, &bound.uses), &x, fact, host, &holds).ok()?;
        assert!(judged.writes.topics().all(|topic| bound.uses.how(topic).is_some()), "it writes in a topic that its bytes don't name");
        self.write(judged.writes);
        Some(Ran { code: judged.code.to_string(), stage: judged.stage, fuel: bound.fuel, lasts: judged.lasts, uses: bound.uses.told().collect() })
    }
    fn write(&mut self, writes: Writes) {
        let topics = writes.topics().copied().collect();
        let Writes { emptied, rows, adds } = writes;
        self.rows.retain(|(topic, table, _), _| !emptied.contains(&(*topic, *table)));
        for (key, row) in rows {
            match row {
                Some(row) => self.rows.insert(key, row),
                None => self.rows.remove(&key),
            };
        }
        for (topic, add) in adds.into_iter().flat_map(|(topic, all)| all.into_iter().map(move |add| (topic, add))) {
            match add {
                Add::Row(table, key, row) => {
                    let was = self.rows.insert((topic, table, key), row.clone());
                    assert!(was.is_none_or(|was| was == row), "only one entry can make such a row");
                }
                Add::Money(asset, amount) => {
                    let key = (topic, Table::Balances, asset.to_vec());
                    let has = Balance::read(self.rows.get(&key).map(|row| &row[..])).ok().and_then(|has| has.amount.plus(amount)).expect("no more than there is");
                    if let Some(row) = (Balance { amount: has }).row() {
                        self.rows.insert(key, row);
                    }
                }
            }
        }
        self.roots.renew(&self.rows, topics);
    }
}

struct Step {
    payload: Rc<[u8]>,
    fact: Fact,
    config: Vec<u8>,
}
struct Request {
    ledger: Ledger,
    module: Id,
    /// Where others check its steps, if they do: a ledger that nothing in the suites is shown of.
    home: Option<Home>,
    steps: Vec<Step>,
}
fn list<T>(r: &mut Reader, mut read: impl FnMut(&mut Reader) -> Read<T>) -> Read<Vec<T>> {
    (0..r.array()?).map(|_| read(r)).collect()
}
/// `[topic, table, key]`
fn key_at(r: &mut Reader) -> Read<Key> {
    r.tuple(3)?;
    key(r)
}
fn key(r: &mut Reader) -> Read<Key> {
    let topic = Topic::read(r.text()?).ok_or(Malformed)?;
    Ok((topic, Table::read(r.text()?).ok_or(Malformed)?, r.bytes()?.to_vec()))
}
/// `[topic, table, key, row]`
fn row(r: &mut Reader) -> Read<(Key, Vec<u8>)> {
    r.tuple(4)?;
    Ok((key(r)?, r.bytes()?.to_vec()))
}
fn step(r: &mut Reader, home: Option<&Home>) -> Read<Step> {
    let n = r.array()?;
    if !(6..=8).contains(&n) {
        return Err(Malformed);
    }
    let (payload, at_ms, id, author) = (Cbor::read(r)?, Cbor::read(r)?, Cbor::read(r)?, Cbor::read(r)?);
    let (open, max_fuel): (bool, u64) = (Cbor::read(r)?, Cbor::read(r)?);
    let shown = if n >= 7 { Cbor::read(r)? } else { Vec::new() };
    let admission: Option<AdmissionPolicy> = if n >= 8 { Cbor::read(r)? } else { None };
    let programs = if open { Programs::Open } else { Programs::Genesis };
    let config = Config { format: ConfigFormat::V1, max_fuel, programs, admission, checkable: home.cloned().map(|home| Checkable { home }) };
    Ok(Step { payload, fact: Fact { at_ms, id, author, shown }, config: encode(&config) })
}
/// `[log, domain, module, whether others check it, rows, steps]`
fn request(r: &mut Reader) -> Read<Request> {
    r.tuple(6)?;
    let (log_id, domain_id, module, checkable): (Id, DomainId, Id, bool) = (Cbor::read(r)?, Cbor::read(r)?, Cbor::read(r)?, Cbor::read(r)?);
    let home = checkable.then(|| Home { log_id: [0; 32], source: None, domain_id: domain_id.clone() });
    let ledger = Ledger::new(log_id, domain_id, list(r, row)?.into_iter().collect());
    Ok(Request { ledger, module, steps: list(r, |r| step(r, home.as_ref()))?, home })
}

fn written(ledger: &Ledger, a: &Ran) -> String {
    let uses: Vec<String> = a.uses.iter().map(|t| format!("[\"{}\",\"{}\",{}]", t.name, t.how, t.turn)).collect();
    format!("{{\"code\":\"{}\",\"stage\":{},\"fuel\":{},\"lasts\":{},\"uses\":[{}],\"root\":\"{}\"}}", a.code, a.stage, a.fuel, a.lasts, uses.join(","), hex(&ledger.root()))
}
fn answer_run(raw: &[u8], host: &Suite) -> Option<String> {
    let Request { mut ledger, module, steps, .. } = whole(raw, request).ok()?;
    let run = |s: &Step| ledger.run(module, &s.config, &s.fact, &s.payload, host).map(|a| written(&ledger, &a));
    let all: Option<Vec<String>> = steps.iter().map(run).collect();
    Some(format!("[{}]", all?.join(",")))
}
/// The request as the model in Lean gets it: with what was found out for each step, `[[[by, message, signature], ..], [[program, fuel, question, answer], ..],
/// [[finding, evidence, holds or why not], ..], [thing, ..], rules]`: the signatures are those that hold, the things those whose state the evidence rests on, and
/// `rules` is what the rules are known by.
fn answer_given(raw: &[u8], host: &Suite) -> Option<Vec<u8>> {
    let Request { mut ledger, module, steps, .. } = whole(raw, request).ok()?;
    // One part more in the list
    let mut out = [&[0x87], raw.strip_prefix(&[0x86])?].concat();
    head(&mut out, 4, steps.len() as u64);
    for s in &steps {
        let noting = Noting(*host, RefCell::default());
        ledger.noted(module, &s.config, &s.fact, &s.payload, &noting)?;
        let Found { signed, asked, held } = noting.1.into_inner();
        head(&mut out, 4, 5);
        head(&mut out, 4, signed.len() as u64);
        for parts in &signed {
            head(&mut out, 4, 3);
            parts.iter().for_each(|part| write_bytes(&mut out, part));
        }
        head(&mut out, 4, asked.len() as u64);
        for (id, fuel, question, answer) in &asked {
            head(&mut out, 4, 4);
            write_bytes(&mut out, id);
            head(&mut out, 0, u64::from(*fuel));
            write_bytes(&mut out, question);
            match answer {
                Some(answer) => write_bytes(&mut out, answer),
                None => out.push(0xf6),
            }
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
        let rules = ledger.rules(module, &s.config).ok()?;
        let looks = open_payload(rules.config.max_fuel, &s.payload).map_or(Vec::new(), |x| x.named.looks);
        head(&mut out, 4, looks.len() as u64);
        for (thing, _) in &looks {
            write_bytes(&mut out, thing);
        }
        write_bytes(&mut out, &rules.rules);
    }
    Some(out)
}

/// A ledger that takes one step after another, for whoever makes up the next one from what the last one left.
pub struct Session(Request);
impl Session {
    /// Asked with a request, as `run` is.
    pub fn open(raw: &[u8]) -> Option<Self> {
        whole(raw, request).ok().map(Self)
    }
    /// One step more.
    pub fn step(&mut self, raw: &[u8], host: &Suite) -> Option<String> {
        let Request { ledger, module, home, .. } = &mut self.0;
        let s = whole(raw, |r| step(r, home.as_ref())).ok()?;
        let a = ledger.run(*module, &s.config, &s.fact, &s.payload, host)?;
        Some(written(ledger, &a))
    }
    /// The row at `[topic, table, key]`.
    pub fn row(&self, raw: &[u8]) -> Option<Vec<u8>> {
        self.0.ledger.rows.get(&whole(raw, key_at).ok()?).cloned()
    }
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
        Ok(rows) => Some(format!("{{\"code\":\"{ACCEPTED}\",\"root\":\"{}\"}}", hex(&Roots::of(&place.domain_id, &rows).root()))),
        Err(Stop::Refused(code)) => Some(format!("{{\"code\":\"{code}\"}}")),
        Err(Stop::Fault(_)) => None,
    }
}
/// Asked with the domain, the rows of a state and some places: its root, and what shows each place or that nothing is there.
fn answer_prove(raw: &[u8]) -> Option<String> {
    let (place, rows, keys): (DomainId, _, _) = whole(raw, |r| {
        r.tuple(3)?;
        Ok((Cbor::read(r)?, list(r, row)?, list(r, key_at)?))
    }).ok()?;
    let (root, proofs) = prove(&place, &rows.into_iter().collect(), &keys)?;
    let proofs: Vec<String> = proofs.iter().map(|b| format!("\"{}\"", hex(b))).collect();
    Some(format!("{{\"root\":\"{}\",\"proofs\":[{}]}}", hex(&root), proofs.join(",")))
}
/// A decoded intent body, encoded again, with every id derived from it.
fn answer_tx(raw: &[u8]) -> Option<String> {
    let b: IntentBody = decode(raw).ok()?;
    let tx = b.tx_id();
    let signed = signed_payload(&b.log_id, &b.domain_id, &tx);
    Some(format!("{{\"cbor\":\"{}\",\"txId\":\"{}\",\"planId\":\"{}\",\"sigPayload\":\"{}\"}}", hex(&encode(&b)), hex(&tx), hex(&b.plan_id()), hex(&signed)))
}
fn answer_statement(raw: &[u8]) -> Option<String> {
    let s: SignedStatement = decode(raw).ok()?;
    Some(format!("{{\"digest\":\"{}\"}}", hex(&s.core.digest())))
}
/// The answer to a request, in the words of the Lean oracle but for `given` and those about entries; none for what is no request.
pub fn answer(command: &str, raw: &[u8], host: &Suite) -> Option<Vec<u8>> {
    match command {
        "run" => answer_run(raw, host),
        "genesis" => answer_genesis(raw),
        "prove" => answer_prove(raw),
        "tx" => answer_tx(raw),
        "statement" => answer_statement(raw),
        "given" => return answer_given(raw, host),
        "entry" => return entries::made(raw),
        "entered" => return entries::entered(raw),
        _ => None,
    }.map(String::into_bytes)
}
