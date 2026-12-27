//! The ledger as the batch program that a log runs (Spec 11 §2): Chronolog's runner writes a message where `alloc` says, and `call` gives the place and the length
//! of the answer. Each call is about one entry or one question and keeps nothing for the next. What it wants to know of the state it asks by `words`.
#[allow(dead_code)]
mod words;

use ledger::cbor::{decode, ensure, head, write_bytes, write_text, Malformed, Read};
use ledger::genesis::{start, Place};
use ledger::ids::{DomainId, Id};
use ledger::imports::read_shown_parts;
use ledger::judge::Fact;
use ledger::maps::{Fields, Map};
use ledger::messages::stage;
use ledger::paths::{key_at, table_at, table_step};
use ledger::program::{bound, open_sealed, Ledger, Payable};
use ledger::query::{self, filed};
use ledger::state::{Rows, Stop, Table, Topic};
use std::cell::RefCell;
use words::{differ, At, Path, Runner, Soon, Topics};

const INTERFACES: [&str; 3] = [query::READ, query::ROWS, "ledger/transaction/1"];
/// Earlier modules whose state this one goes on with as it is.
const ADOPTS: [Id; 0] = [];

#[derive(Default)]
struct Held {
    message: Vec<u8>,
    answer: Vec<u8>,
}
thread_local! {
    static HELD: RefCell<Held> = RefCell::default();
}
/// Room for a message of `len` bytes.
#[no_mangle]
pub extern "C" fn alloc(len: u32) -> *mut u8 {
    HELD.with_borrow_mut(|h| {
        h.message = vec![0; len as usize];
        h.message.as_mut_ptr()
    })
}
/// Answers the message that was written there. Its place says nothing new.
#[no_mangle]
pub extern "C" fn call(_: *const u8, _: u32) -> u64 {
    HELD.with_borrow_mut(|h| {
        let message = std::mem::take(&mut h.message);
        h.answer = answer(&message).unwrap_or_else(|no| match no {
            No::Refused(code) => Map::of("refused").text("code", &code).encode(),
            No::Fault(code) => Map::of("fault").text("code", code).encode(),
        });
        (h.answer.as_ptr() as u64) << 32 | h.answer.len() as u64
    })
}

/// Why there is no answer.
enum No {
    /// Only of what a ledger is to begin with.
    Refused(String),
    Fault(&'static str),
}
impl From<Malformed> for No {
    fn from(_: Malformed) -> Self {
        Self::Fault("message")
    }
}
impl From<Stop> for No {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Refused(code) => Self::Refused(code.into()),
            Stop::Fault(_) => Self::Fault("state"),
        }
    }
}

fn ledger_of(f: &mut Fields) -> Result<Ledger, No> {
    let (place, module) = f.map("place", |p| Ok((Place { log_id: p.get("log")?, domain_id: p.get::<DomainId>("domain")?, creator: p.get("creator")? }, p.get("module")?)))?;
    Ledger::open(place, module, f.bytes("config")?).map_err(|_| No::Fault("config"))
}
fn payload_of(f: &mut Fields, ledger: &Ledger) -> Read<Payable> {
    Ok(open_sealed(ledger.config.max_fuel, f.bytes("payload")?, f.bytes("seal")?))
}

fn answer(message: &[u8]) -> Result<Vec<u8>, No> {
    let mut f = Fields::open(message)?;
    let kind = f.text("kind")?;
    if kind == "about" {
        f.end()?;
        return Ok(about());
    }
    let ledger = ledger_of(&mut f)?;
    match kind {
        "bound" => {
            let payload = payload_of(&mut f, &ledger)?;
            f.end()?;
            Ok(told(payload))
        }
        "run" => {
            let (fact, payload) = f.map("fact", |f| Ok((Fact { id: f.get("id")?, at_ms: f.get("atMs")?, author: f.some("author")?, shown: read_shown_parts(f)? }, payload_of(f, &ledger)?)))?;
            f.end()?;
            run(&ledger, &fact, &payload)
        }
        "start" => {
            let genesis = f.bytes("genesis")?;
            f.end()?;
            let rows: Rows = start(&ledger.place, genesis)?;
            Topics::default().begin(&rows);
            Ok(Map::of("done").encode())
        }
        "query" => {
            let (interface, ask) = (f.text("interface")?, f.bytes("ask")?);
            f.end()?;
            let questions: Vec<query::Question> = decode(ask).ok().filter(|_| interface == query::READ).ok_or(No::Fault("interface"))?;
            let (topics, config) = (Topics::default(), &ledger.config);
            // Whatever is lacking can come at once
            let _ = query::answers(&ledger.state(&Soon(&topics)), config, &questions);
            Ok(Map::of("answer").bytes("bytes", &query::answers(&ledger.state(&topics), config, &questions)?).encode())
        }
        "changes" => {
            let (interface, topic, at) = (f.text("interface")?, f.text("topic")?, f.maybe_bytes("at")?);
            f.end()?;
            if interface != query::ROWS {
                return Err(No::Fault("interface"));
            }
            changes(&Topic::read(topic).ok_or(Malformed)?, at)
        }
        _ => Err(Malformed.into()),
    }
}

fn about() -> Vec<u8> {
    let texts = |t: &&str, out: &mut Vec<u8>| write_text(out, t);
    let adopt = |module: &Id, out: &mut Vec<u8>| Map::new().bytes("module", module).text("how", "same").write(out);
    let about = Map::of("about").list("interfaces", &INTERFACES, texts).list("adopts", &ADOPTS, adopt);
    about.list("amounts", &[Table::Balances.name()], texts).value("approves", &true).encode()
}
fn told(payload: Payable) -> Vec<u8> {
    let bound = bound(payload);
    let uses: Vec<_> = bound.uses.told().collect();
    let signers: Vec<Id> = bound.signers.into_iter().collect();
    let map = Map::of("bound").number("fuel", bound.fuel).list("uses", &uses, |used, out| {
        head(out, 4, if used.turn > 0 { 3 } else { 2 });
        write_text(out, &used.name);
        write_text(out, used.how);
        if used.turn > 0 {
            head(out, 0, used.turn);
        }
    });
    map.list("signers", &signers, |id, out| write_bytes(out, id)).encode()
}
fn run(ledger: &Ledger, fact: &Fact, payload: &Payable) -> Result<Vec<u8>, No> {
    let topics = Topics::default();
    for key in ledger.named_rows(&topics, payload, fact) {
        topics.soon(&key);
    }
    let judged = ledger.judge(&topics, payload, fact, &Runner)?;
    topics.write(&judged.writes);
    let map = Map::of("judged").text("code", &judged.code).text("stage", stage(judged.stage)).bytes("answer", &judged.answer);
    Ok(if judged.lasts { map.value("lasts", &true) } else { map }.encode())
}

/// How many rows one part of the changes has.
const PART: u32 = 256;
/// What differs between a topic as it was (1) and as it is (0), table by table. `at`: the step to the table that is next, behind its length, and the last row before.
fn changes(topic: &Topic, at: Option<&[u8]>) -> Result<Vec<u8>, No> {
    let (now, was) = (At(0), At(1));
    let (from, after) = match at {
        None => (None, &[][..]),
        Some(at) => {
            let (size, rest) = at.split_first().ok_or(Malformed)?;
            let (table, after) = rest.split_at_checked(usize::from(*size)).ok_or(Malformed)?;
            (Some(table_at(table).ok_or(Malformed)?), after)
        }
    };
    // There are only a few
    let tables = differ(&Path::top(), PART, &[]).iter().map(|step| table_at(step).ok_or(No::Fault("state"))).collect::<Result<Vec<_>, _>>()?;
    let first = from.map_or(Some(0), |from| tables.iter().position(|table| *table == from)).ok_or(Malformed)?;
    let map = Map::of("rows");
    let Some(table) = tables.get(first).copied() else { return Ok(map.list("rows", &[], |_: &(), _| {}).encode()) };
    let next = |table: Table, after: &[u8]| {
        let step = table_step(table);
        // The name of a table is short
        [&[step.len() as u8], &step[..], after].concat()
    };
    let (path, mut keys, mut emptied, mut goes_on) = (Path::table(table), Vec::new(), false, None);
    if table.is_row() {
        keys.push(Vec::new());
    } else if was.has(&path) && !now.has(&path) {
        emptied = true;
    } else {
        let steps = differ(&path, PART, after);
        goes_on = steps.last().filter(|_| steps.len() == PART as usize).map(|last| next(table, last));
        for step in &steps {
            keys.push(key_at(table, step).ok_or(No::Fault("state"))?.to_vec());
        }
    }
    let mut rows = Vec::with_capacity(keys.len());
    for key in &keys {
        // What cannot be filed was not written by this program
        rows.push(filed(topic, table, key, now.get(table, key)?.as_deref()).map_err(|_| No::Fault("state"))?.encode());
    }
    let map = map.list("rows", &rows, |row, out| out.extend(row));
    let map = map.some("emptied", &[table.name()][..usize::from(emptied)], |name, out| write_text(out, name));
    let goes_on = goes_on.or_else(|| tables.get(first + 1).map(|table| next(*table, &[])));
    ensure(goes_on.is_none() || goes_on.as_deref() != at)?;
    Ok(map.maybe("next", goes_on.as_deref()).encode())
}
