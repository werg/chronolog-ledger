//! A batch program for suites alone: it puts rows where it is told to, without a rule, and lists all there are. So a state that no transaction leads to is still one that
//! Chronolog's runner made, and what a suite finds in a state doesn't rest on the ledger's own word.
#[allow(dead_code)]
#[path = "../../module/src/words.rs"]
mod words;

use ledger::cbor::{head, whole, write_bytes, write_text, Cbor, Malformed, Read, Reader};
use ledger::ids::Id;
use ledger::maps::{Fields, Map};
use ledger::paths::{key_at, table_at};
use ledger::state::{Key, Table, Topic};
use std::cell::RefCell;
use std::collections::BTreeSet;
use words::{list, At, Path, Topics};

const ROWS: &str = "ledger/writer/1";
/// The most fuel of a fact in a log.
const FUEL: u64 = 800_000;

#[derive(Default)]
struct Held {
    message: Vec<u8>,
    answer: Vec<u8>,
}
thread_local! {
    static HELD: RefCell<Held> = RefCell::default();
}
#[no_mangle]
pub extern "C" fn alloc(len: u32) -> *mut u8 {
    HELD.with_borrow_mut(|h| {
        h.message = vec![0; len as usize];
        h.message.as_mut_ptr()
    })
}
#[no_mangle]
pub extern "C" fn call(_: *const u8, _: u32) -> u64 {
    HELD.with_borrow_mut(|h| {
        let message = std::mem::take(&mut h.message);
        h.answer = answer(&message).unwrap_or_else(|_| Map::of("fault").text("code", "message").encode());
        (h.answer.as_ptr() as u64) << 32 | h.answer.len() as u64
    })
}

/// `[[topic, table, key, row or null], ..]`
fn rows(payload: &[u8]) -> Read<Vec<(Key, Option<Vec<u8>>)>> {
    whole(payload, |r: &mut Reader| {
        (0..r.array()?).map(|_| {
            r.tuple(4)?;
            let key = (Topic::read(r.text()?).ok_or(Malformed)?, Table::read(r.text()?).ok_or(Malformed)?, r.bytes()?.to_vec());
            Ok((key, Option::<std::rc::Rc<[u8]>>::read(r)?.map(|row| row.to_vec())))
        }).collect()
    })
}
fn answer(message: &[u8]) -> Read<Vec<u8>> {
    let mut f = Fields::open(message)?;
    let texts = |t: &&str, out: &mut Vec<u8>| write_text(out, t);
    Ok(match f.text("kind")? {
        "about" => Map::of("about").list("interfaces", &[ROWS], texts).list("adopts", &[(); 0], |_, _| {}).list("amounts", &[Table::Balances.name()], texts).encode(),
        "bound" => {
            let topics: Vec<String> = rows(f.bytes("payload")?)?.into_iter().map(|((topic, ..), _)| topic.name()).collect::<BTreeSet<_>>().into_iter().collect();
            Map::of("bound").number("fuel", FUEL).list("uses", &topics, |name, out| {
                head(out, 4, 2);
                write_text(out, name);
                write_text(out, "write");
            }).list("signers", &[(); 0], |_, _| {}).encode()
        }
        "run" => {
            let all = f.map("fact", |f| {
                let (_, _, _): (Id, u64, &[u8]) = (f.get("id")?, f.get("atMs")?, f.bytes("seal")?);
                rows(f.bytes("payload")?)
            })?;
            Topics::default().put(all);
            Map::of("judged").text("code", "accepted").text("stage", "written").bytes("answer", &[]).encode()
        }
        "query" => {
            let topic = Topic::read(whole(f.bytes("ask")?, |r| r.text())?).ok_or(Malformed)?;
            Map::of("answer").bytes("bytes", &all(At::named(&topic))?).encode()
        }
        _ => return Err(Malformed),
    })
}
/// `[[table, key, row], ..]` of a topic.
fn all(topic: At) -> Read<Vec<u8>> {
    let mut rows = Vec::new();
    for step in list(topic, &Path::top()) {
        let table = table_at(&step).ok_or(Malformed)?;
        let keys = if table.is_row() { vec![Vec::new()] } else { list(topic, &Path::table(table)).iter().map(|step| key_at(table, step).map(<[u8]>::to_vec).ok_or(Malformed)).collect::<Read<_>>()? };
        for key in keys {
            let row = topic.get(table, &key).map_err(|_| Malformed)?.ok_or(Malformed)?;
            rows.push((table, key, row));
        }
    }
    let mut out = Vec::new();
    head(&mut out, 4, rows.len() as u64);
    for (table, key, row) in &rows {
        head(&mut out, 4, 3);
        write_text(&mut out, table.name());
        write_bytes(&mut out, key);
        write_bytes(&mut out, row);
    }
    Ok(out)
}
