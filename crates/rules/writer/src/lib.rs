//! Stands where a ledger's rules stand, and does what it is told: for suites, and for whoever runs the steps of a history again (`world.ts`). Never on a log.
//!
//! - A fact with rows writes them, whatever they say. It calls a topic `at/` and its name in a ledger, since what is below `book` only the book could write. A row says which program a thing has only where Chronolog's runner wrote it, so things begin with `start`.
//! - A fact with a `Step` asks the money book with whatever is handed down, also what no rules would (Spec 04 §6).
use book::cbor::{decode, head, whole, write_bytes, write_text, Cbor, Malformed, Read, Reader};
use book::ids::Id;
use book::imports::read_shown_parts;
use book::maps::{Fields, Map};
use book::paths::{key_at, named_row_path, row_path, table_at, table_step, value};
use book::record;
use book::state::{Table, Topic};
use book::types::TopicUse;
use std::collections::BTreeSet;
use std::rc::Rc;

const ROWS: &str = "ledger/writer/1";
const BOOK: &str = "book";
const FUEL: u64 = 800_000;
/// Of a step that it only hands on. The rest is what the book may take.
const HANDS_ON: u64 = 100_000;
const PART: u32 = 256;

mod raw {
    #[link(wasm_import_module = "state")]
    extern "C" {
        pub fn topic(name: *const u8, size: usize) -> u32;
        pub fn get(topic: u32, path: *const u8, size: usize) -> i32;
        pub fn answer(to: *mut u8);
        pub fn list(topic: u32, path: *const u8, size: usize, most: u32, after: *const u8, after_size: usize) -> i32;
        pub fn set(topic: u32, path: *const u8, size: usize, value: *const u8, value_size: usize);
        pub fn drop(topic: u32, path: *const u8, size: usize);
    }
}

fn enc_path(steps: &[Vec<u8>]) -> Vec<u8> {
    let size = |n: usize| u32::try_from(n).expect("path").to_le_bytes();
    let mut out = Vec::from(size(steps.len()));
    for step in steps {
        out.extend(size(step.len()));
        out.extend(step);
    }
    out
}

fn read_answer(size: i32) -> Option<Vec<u8>> {
    let mut out = vec![0; usize::try_from(size).ok()?];
    unsafe { raw::answer(out.as_mut_ptr()) };
    Some(out)
}

fn open_topic(name: &str) -> u32 {
    unsafe { raw::topic(name.as_ptr(), name.len()) }
}

fn get_path(t: u32, path: &[u8]) -> Option<Vec<u8>> {
    read_answer(unsafe { raw::get(t, path.as_ptr(), path.len()) })
}

fn list_all(t: u32, path: &[u8]) -> Vec<Vec<u8>> {
    let mut all = Vec::new();
    let mut after: Vec<u8> = Vec::new();
    loop {
        let size = unsafe {
            raw::list(
                t,
                path.as_ptr(),
                path.len(),
                PART,
                if after.is_empty() { core::ptr::null() } else { after.as_ptr() },
                after.len(),
            )
        };
        let buf = read_answer(size).unwrap_or_default();
        let (mut slice, mut batch) = (&buf[..], Vec::new());
        while let Some((len_bytes, rest)) = slice.split_first_chunk() {
            let (step, rest) = rest.split_at(u32::from_le_bytes(*len_bytes) as usize);
            batch.push(step.to_vec());
            slice = rest;
        }
        let count = batch.len();
        if let Some(last) = batch.last() {
            after = last.clone();
        }
        all.extend(batch);
        if count < PART as usize {
            break;
        }
    }
    all
}

fn set_raw(t: u32, path: &[u8], val: Option<&[u8]>) {
    match val {
        Some(v) => unsafe { raw::set(t, path.as_ptr(), path.len(), v.as_ptr(), v.len()) },
        None => unsafe { raw::drop(t, path.as_ptr(), path.len()) },
    }
}

door::door!(|message: &[u8]| answer(message).unwrap_or_else(|_| Map::of("fault").text("code", "message").encode()));

record! {
    /// What the book is asked, with all that Chronolog's runner has to know of it.
    Asked { fuel: u32 = "fuel", uses: Vec<TopicUse> = "uses", input: Rc<[u8]> = "input", program: Id = "program", signers: Vec<Id> = "signers", }
}
record! {
    /// What the book is asked, and what it is given for that (`RulesToBook`).
    Step { book: Asked = "book", given: Rc<[u8]> = "given", }
}

/// Which of a ledger's topics it calls so: null for one of a freeze, which the rules have themselves.
fn place(name: &str) -> Read<Option<Topic>> {
    let own = name.strip_prefix("at/").ok_or(Malformed)?;
    if own.starts_with("frozen/") {
        return Ok(None);
    }
    Topic::read(own.strip_prefix("book/").ok_or(Malformed)?).map(Some).ok_or(Malformed)
}
/// `None` as the table: the one row of a freeze.
struct Edit { topic: String, table: Option<Table>, key: Vec<u8>, row: Option<Vec<u8>> }

fn parse_rows(payload: &[u8]) -> Read<Vec<Edit>> {
    whole(payload, |r: &mut Reader| {
        (0..r.array()?)
            .map(|_| {
                r.tuple(4)?;
                let (topic, table) = (r.text()?.to_string(), r.text()?);
                let table = match place(&topic)? {
                    Some(_) => Some(Table::read(table).ok_or(Malformed)?),
                    None if table == "frozen" => None,
                    None => return Err(Malformed),
                };
                Ok(Edit { topic, table, key: r.bytes()?.to_vec(), row: Option::<Rc<[u8]>>::read(r)?.map(|v| v.to_vec()) })
            })
            .collect()
    })
}

struct BeginEntry {
    topic: String,
    program: Id,
    config: Vec<u8>,
    notice: u64,
    genesis: Vec<u8>,
}

fn parse_begins(payload: &[u8]) -> Read<Vec<BeginEntry>> {
    if payload.is_empty() {
        return Ok(Vec::new());
    }
    whole(payload, |r: &mut Reader| {
        (0..r.array()?)
            .map(|_| {
                r.tuple(5)?;
                Ok(BeginEntry {
                    topic: r.text()?.to_string(),
                    program: Id::read(r)?,
                    config: r.bytes()?.to_vec(),
                    notice: r.uint()?,
                    genesis: r.bytes()?.to_vec(),
                })
            })
            .collect()
    })
}

fn list_topic_rows(topic_name: &str) -> Read<Vec<(String, Vec<u8>, Vec<u8>)>> {
    let t = open_topic(topic_name);
    // What stands in a program below a contract is that program's own affair
    if topic_name == "at/book" || topic_name.starts_with("at/book/thing/") && topic_name.split('/').count() > 4 {
        return Ok(Vec::new());
    }
    let Some(parsed) = place(topic_name)? else {
        let frozen = get_path(t, &enc_path(&named_row_path("frozen"))).map(|row| Ok(("frozen".into(), Vec::new(), whole(&row, |r| r.bytes())?.to_vec())));
        return frozen.into_iter().collect();
    };
    let top = enc_path(&[]);
    let mut rows = Vec::new();
    if matches!(parsed, Topic::Thing(_)) {
        for step in list_all(t, &top) {
            let Some(key) = key_at(Table::State, &step) else { continue };
            let p = enc_path(&row_path(Table::State, key));
            let Some(raw_val) = get_path(t, &p) else { continue };
            let bytes = whole(&raw_val, |r| r.bytes())?.to_vec();
            rows.push(("state".into(), key.to_vec(), bytes));
        }
        return Ok(rows);
    }
    for step in list_all(t, &top) {
        let Some(table) = table_at(&step) else { continue };
        if table.is_row() {
            let p = enc_path(&row_path(table, &[]));
            let Some(raw_val) = get_path(t, &p) else { continue };
            let bytes = whole(&raw_val, |r| r.bytes())?.to_vec();
            rows.push((table.name().into(), Vec::new(), bytes));
        } else {
            let tp = enc_path(&[table_step(table)]);
            for kstep in list_all(t, &tp) {
                let Some(key) = key_at(table, &kstep) else { continue };
                let p = enc_path(&row_path(table, key));
                let Some(raw_val) = get_path(t, &p) else { continue };
                let bytes = if table == Table::Balances {
                    raw_val
                } else {
                    whole(&raw_val, |r| r.bytes())?.to_vec()
                };
                rows.push((table.name().into(), key.to_vec(), bytes));
            }
        }
    }
    Ok(rows)
}

fn payload_of<'a>(f: &mut Fields<'a>) -> Read<&'a [u8]> {
    f.map("fact", |f| {
        let (_, _, _, _): (Id, Option<Id>, u64, &[u8]) = (f.get("id")?, f.some("author")?, f.get("atMs")?, f.bytes("seal")?);
        let _ = read_shown_parts(f)?;
        f.bytes("payload")
    })
}
fn judged() -> Vec<u8> {
    Map::of("judged").text("code", "accepted").text("stage", "done").bytes("answer", &[]).encode()
}

fn answer(message: &[u8]) -> Read<Vec<u8>> {
    let mut f = Fields::open(message)?;
    let texts = |t: &&str, out: &mut Vec<u8>| write_text(out, t);
    Ok(match f.text("kind")? {
        "about" => Map::of("about")
            .list("interfaces", &[ROWS], texts)
            .list("adopts", &[(); 0], |_, _| {})
            .list("amounts", &[Table::Balances.name()], texts)
            .list("functions", &["admit", "run", "settle"], texts)
            .list("below", &["book", "thing/*"], texts)
            .encode(),
        "start" => {
            let begins = parse_begins(f.bytes("genesis")?)?;
            let map = Map::of("done");
            if begins.is_empty() {
                map.encode()
            } else {
                map.list("begins", &begins, |b, out| {
                    Map::new()
                        .text("topic", &b.topic)
                        .bytes("program", &b.program)
                        .bytes("config", &b.config)
                        .number("notice", b.notice)
                        .bytes("genesis", &b.genesis)
                        .write(out);
                })
                .encode()
            }
        }
        "bound" => {
            // A field is read once
            let payload = f.bytes("payload")?;
            if let Ok(Step { book, .. }) = decode(payload) {
                let named = |id: &Id, out: &mut Vec<u8>| write_bytes(out, id);
                return Ok(Map::of("bound")
                    .number("fuel", HANDS_ON)
                    .list("uses", &[(); 0], |_, _| {})
                    .list("signers", &[(); 0], |_, _| {})
                    .list("asks", &[book], |b, out| {
                        let ask = Map::new()
                            .text("topic", BOOK)
                            .bytes("program", &b.program)
                            .number("fuel", u64::from(b.fuel))
                            .bytes("input", &b.input)
                            .list("uses", &b.uses, |u, out| u.write(out));
                        // No list at all where nobody signed
                        if b.signers.is_empty() { ask } else { ask.list("signers", &b.signers, named) }.write(out);
                    })
                    .encode());
            }
            let topics: BTreeSet<_> = parse_rows(payload)?.into_iter().map(|e| e.topic).collect();
            let topics: Vec<_> = topics.into_iter().collect();
            Map::of("bound")
                .number("fuel", FUEL)
                .list("uses", &topics, |name, out| {
                    head(out, 4, 2);
                    write_text(out, name);
                    write_text(out, "write");
                })
                .list("signers", &[(); 0], |_, _| {})
                .encode()
        }
        "admit" => {
            let given: Vec<Rc<[u8]>> = decode::<Step>(payload_of(&mut f)?).map(|s| s.given).into_iter().collect();
            Map::of("admitted").some("each", &given, |g, out| Map::new().text("topic", BOOK).bytes("given", g).write(out)).encode()
        }
        "settle" => judged(),
        "run" => {
            let payload = payload_of(&mut f)?;
            if decode::<Step>(payload).is_ok() {
                return Ok(judged());
            }
            let all = parse_rows(payload)?;
            let mut tidy: BTreeSet<(String, Table)> = BTreeSet::new();
            for Edit { topic, table, key, row } in all {
                let (t, path) = (open_topic(&topic), enc_path(&table.map_or_else(|| named_row_path("frozen"), |table| row_path(table, &key))));
                if table == Some(Table::Balances) {
                    let _ = get_path(t, &path);
                }
                let encoded = row.as_ref().map(|row| {
                    table.map_or_else(
                        || {
                            let mut out = Vec::new();
                            write_bytes(&mut out, row);
                            out
                        },
                        |table| value(table, row),
                    )
                });
                set_raw(t, &path, encoded.as_deref());
                if let (None, Some(table)) = (row, table.filter(|x| !x.is_row() && *x != Table::State)) {
                    tidy.insert((topic, table));
                }
            }
            for (topic_name, table) in tidy {
                let t = open_topic(&topic_name);
                let tp = enc_path(&[table_step(table)]);
                if list_all(t, &tp).is_empty() {
                    set_raw(t, &tp, None);
                }
            }
            judged()
        }
        "query" => {
            let topic_name = whole(f.bytes("ask")?, |r| r.text().map(str::to_string))?;
            let rows = list_topic_rows(&topic_name)?;
            let mut out = Vec::new();
            head(&mut out, 4, rows.len() as u64);
            for (table, key, val) in rows {
                head(&mut out, 4, 3);
                write_text(&mut out, &table);
                write_bytes(&mut out, &key);
                write_bytes(&mut out, &val);
            }
            Map::of("answer").bytes("bytes", &out).encode()
        }
        _ => return Err(Malformed),
    })
}
