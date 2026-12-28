//! Layer-2 money book batch program (Spec 05 §1, Spec 04 §6).
//!
//! `about`: `functions: ["admit", "settle"]`, `below: ["thing/*"]`, `amounts: ["balances"]`.
//! - `start`: writes genesis assets/supplies/balances and returns `done.begins` for genesis things.
//! - `bound`: computes fuel, book-owned topic uses, signers, and `asks` for `thing/<id>`.
//! - `admit`: verifies syntax, time, `once`, signatures, statements, definitions, rows, and hands `Question`/`Mine` to contracts. Writes nothing.
//! - `settle`: hears contracts' `Said`, strikes the deal, writes book state, returns `BookToRules` in `up` and passes through `changes`.
#[allow(dead_code)]
mod words;

use book::ask::thing_of;
use book::cbor::{Cbor, decode, encode, ensure, write_bytes, write_text, Malformed};
use book::deal::{self, BookCall, ACCEPTED};
use book::genesis::{self, BeginThing, Place};
use book::ids::{DomainId, Id};
use book::imports::read_shown_parts;
use book::maps::{Fields, Map};
use book::paths::{key_at, table_at, table_step};
use book::query::{self, BookQuestion};
use book::state::{State, Stop, Table, Topic};
use book::types::{BookConfig, BookInput, ProgramChange, RulesToBook, TopicUse};
use book::work;
use words::{differ, At, Path, Runner, Soon, Topics};

const INTERFACES: [&str; 2] = [query::BOOK_READ, query::BOOK_ROWS];
const ADOPTS: [Id; 0] = [];
const BELOW: [&str; 1] = ["thing/*"];
const FUNCTIONS: [&str; 2] = ["admit", "settle"];

door::door!(|message: &[u8]| answer(message).unwrap_or_else(|no| match no {
    No::Refused(code) => Map::of("refused").text("code", &code).encode(),
    No::Fault(code) => Map::of("fault").text("code", code).encode(),
}));

enum No {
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

fn place_and_config(f: &mut Fields) -> Result<(Place, BookConfig), No> {
    let place = f.map("place", |p| {
        let _: Id = p.get("module")?;
        Ok(Place {
            log_id: p.get("log")?,
            domain_id: p.get::<DomainId>("domain")?,
            creator: p.get("creator")?,
        })
    })?;
    let config = BookConfig::of(f.bytes("config")?).map_err(|_| No::Fault("config"))?;
    Ok((place, config))
}

fn answer(message: &[u8]) -> Result<Vec<u8>, No> {
    let mut f = Fields::open(message)?;
    let kind = f.text("kind")?;
    if kind == "about" {
        f.end()?;
        return Ok(about());
    }
    let (place, config) = place_and_config(&mut f)?;
    match kind {
        "bound" => {
            let payload = f.bytes("payload")?;
            let _seal = f.bytes("seal")?;
            f.end()?;
            Ok(bound(&config, payload))
        }
        "start" => {
            let genesis_bytes = f.bytes("genesis")?;
            f.end()?;
            let started = genesis::start(&place, &config, genesis_bytes)?;
            Topics::default().begin(&started.rows);
            Ok(done_with_begins(&started.begins))
        }
        "admit" => {
            let (at_ms, author, payload, shown) = f.map("fact", |fact| {
                let _: Id = fact.get("id")?;
                let author: Option<Id> = fact.some("author")?;
                let at_ms: u64 = fact.get("atMs")?;
                let payload = fact.bytes("payload")?.to_vec();
                let _seal = fact.bytes("seal")?;
                let shown = read_shown_parts(fact)?;
                Ok((at_ms, author, payload, shown))
            })?;
            let rules_bytes = if f.has("given") {
                f.map("given", |g| {
                    let _ = g.maybe_bytes("all")?;
                    Ok(g.maybe_bytes("each")?.map(|b| b.to_vec()))
                })?
            } else {
                None
            };
            f.end()?;
            admit(&place, &config, at_ms, author, &payload, &shown, rules_bytes.as_deref())
        }
        "settle" => {
            let (at_ms, author, payload) = f.map("fact", |fact| {
                let _: Id = fact.get("id")?;
                let author: Option<Id> = fact.some("author")?;
                let at_ms: u64 = fact.get("atMs")?;
                let payload = fact.bytes("payload")?.to_vec();
                let _seal = fact.bytes("seal")?;
                // `admit` has looked at it
                let _ = fact.raw("shown");
                Ok((at_ms, author, payload))
            })?;
            let rules_bytes = if f.has("given") {
                f.map("given", |g| {
                    let _ = g.maybe_bytes("all")?;
                    Ok(g.maybe_bytes("each")?.map(|b| b.to_vec()))
                })?
            } else {
                None
            };
            let _note = f.maybe_bytes("note")?;
            let below: Vec<(String, Option<Vec<u8>>)> = f.maps("below", |b| {
                let topic = b.text("topic")?.to_string();
                let _: Id = b.get("program")?;
                let _answer = b.bytes("answer")?;
                let up = b.maybe_bytes("up")?.map(|u| u.to_vec());
                Ok((topic, up))
            })?;
            f.end()?;
            settle(&place, &config, at_ms, author, &payload, rules_bytes.as_deref(), &below)
        }
        "query" => {
            let (interface, ask) = (f.text("interface")?, f.bytes("ask")?);
            f.end()?;
            let questions: Vec<BookQuestion> = decode(ask).ok().filter(|_| interface == query::BOOK_READ).ok_or(No::Fault("interface"))?;
            let topics = Topics::default();
            let state_soon = State { log_id: &place.log_id, domain_id: &place.domain_id, tables: &Soon(&topics) };
            let _ = query::answers(&state_soon, &config, &questions);
            let state = State { log_id: &place.log_id, domain_id: &place.domain_id, tables: &topics };
            Ok(Map::of("answer").bytes("bytes", &query::answers(&state, &config, &questions)?).encode())
        }
        "changes" => {
            let (interface, topic, at) = (f.text("interface")?, f.text("topic")?, f.maybe_bytes("at")?);
            f.end()?;
            if interface != query::BOOK_ROWS {
                return Err(No::Fault("interface"));
            }
            // Its own topic has no rows: there stands which program it is, and that Chronolog keeps
            if topic.is_empty() {
                return Ok(Map::of("rows").list("rows", &[] as &[()], |_, _| {}).encode());
            }
            changes(&Topic::read(topic).ok_or(Malformed)?, at)
        }
        _ => Err(Malformed.into()),
    }
}

fn about() -> Vec<u8> {
    let texts = |t: &&str, out: &mut Vec<u8>| write_text(out, t);
    let adopt = |module: &Id, out: &mut Vec<u8>| Map::new().bytes("module", module).text("how", "same").write(out);
    Map::of("about")
        .list("interfaces", &INTERFACES, texts)
        .list("adopts", &ADOPTS, adopt)
        .list("amounts", &[Table::Balances.name()], texts)
        .list("functions", &FUNCTIONS, texts)
        .list("below", &BELOW, texts)
        .encode()
}

fn done_with_begins(begins: &[BeginThing]) -> Vec<u8> {
    let map = Map::of("done");
    if begins.is_empty() {
        return map.encode();
    }
    map.list("begins", begins, |b, out| {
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

fn bound(config: &BookConfig, payload: &[u8]) -> Vec<u8> {
    let empty = |fuel: u64| {
        Map::of("bound")
            .number("fuel", fuel)
            .list("uses", &[(); 0], |_, _| {})
            .list("signers", &[] as &[Id], |_, _| {})
            .encode()
    };
    let Ok(input) = decode::<BookInput>(payload) else {
        return empty(work::of_bytes(payload.len()));
    };
    let Some((tx_id, needs)) = deal::needs(&input, payload.len(), config) else {
        return empty(work::of_bytes(payload.len()));
    };
    let own_fuel = work::book_fuel(&input, payload.len());

    struct AskOut<'a> {
        topic: String,
        program: Id,
        fuel: u64,
        input: &'a [u8],
        uses: Vec<&'a TopicUse>,
        signers: Vec<Id>,
        begins: bool,
    }
    let mut asks: Vec<AskOut<'_>> = Vec::with_capacity(input.deal.asks.len());
    for (i, (ask, below)) in input.deal.asks.iter().zip(&input.things).enumerate() {
        let me = thing_of(ask, &tx_id, i);
        let mut child_signers = below.signers.clone();
        child_signers.sort();
        child_signers.dedup();
        asks.push(AskOut {
            topic: Topic::Thing(me).name(),
            program: ask.program,
            fuel: work::ask_fuel(ask.fuel, payload.len(), input.deal.shows),
            input: &ask.input,
            uses: TopicUse::in_order(&below.uses),
            signers: child_signers,
            begins: ask.thing.is_none(),
        });
    }
    asks.sort_by(|a, b| a.topic.as_bytes().cmp(b.topic.as_bytes()));

    let map = Map::of("bound")
        .number("fuel", own_fuel)
        .list("uses", &needs.uses, |u, out| u.write(out))
        .list("signers", &needs.signers, |id, out| write_bytes(out, id));
    if asks.is_empty() {
        return map.encode();
    }
    map.list("asks", &asks, |a, out| {
        let mut m = Map::new()
            .text("topic", &a.topic)
            .bytes("program", &a.program)
            .number("fuel", a.fuel)
            .bytes("input", a.input)
            .list("uses", &a.uses, |u, out| u.write(out));
        if !a.signers.is_empty() {
            m = m.list("signers", &a.signers, |id, out| write_bytes(out, id));
        }
        if a.begins {
            m = m.put("begins", |out| {
                Map::new().bytes("config", &[]).number("notice", config.notice_ms).write(out);
            });
        }
        m.write(out);
    })
    .encode()
}

fn refused_outcome(code: &str, stage: u8) -> Vec<u8> {
    let map = Map::of("judged").text("code", code).text("stage", deal::stage_name(stage)).bytes("answer", &[]);
    if deal::lasts(code, stage) {
        map.value("lasts", &true).encode()
    } else {
        map.encode()
    }
}

fn admit(
    place: &Place,
    config: &BookConfig,
    at_ms: u64,
    author: Option<Id>,
    payload: &[u8],
    shown: &[book::imports::ShownPart],
    rules_bytes: Option<&[u8]>,
) -> Result<Vec<u8>, No> {
    let Ok(input) = decode::<BookInput>(payload) else {
        return Ok(refused_outcome("intent:malformed_inputs", 1));
    };
    let Some(rules_bytes) = rules_bytes else {
        return Ok(refused_outcome("intent:malformed_inputs", 1));
    };
    let Ok(rules) = decode::<RulesToBook>(rules_bytes) else {
        return Ok(refused_outcome("intent:malformed_inputs", 1));
    };
    let topics = Topics::default();
    let state = State { log_id: &place.log_id, domain_id: &place.domain_id, tables: &topics };
    let call = BookCall { at_ms, author: author.as_ref(), config, input_bytes: payload.len(), rules: &rules };
    let res = deal::admit(state, &input, &call, shown, &Runner).map_err(|_| No::Fault("state"))?;
    match res {
        Err(refusal) => Ok(refused_outcome(&refusal.code, refusal.stage)),
        Ok(admitted) => {
            let mut map = Map::of("admitted").bytes("note", &admitted.tx_id);
            if let Some(all) = &admitted.all {
                map = map.bytes("all", all);
            }
            if !admitted.each.is_empty() {
                map = map.list("each", &admitted.each, |(topic, given), out| {
                    Map::new().text("topic", topic).bytes("given", given).write(out);
                });
            }
            Ok(map.encode())
        }
    }
}

fn settle(
    place: &Place,
    config: &BookConfig,
    at_ms: u64,
    author: Option<Id>,
    payload: &[u8],
    rules_bytes: Option<&[u8]>,
    below: &[(String, Option<Vec<u8>>)],
) -> Result<Vec<u8>, No> {
    let Ok(input) = decode::<BookInput>(payload) else {
        return Ok(refused_outcome("intent:malformed_inputs", 1));
    };
    let Some(rules_bytes) = rules_bytes else {
        return Ok(refused_outcome("intent:malformed_inputs", 1));
    };
    let Ok(rules) = decode::<RulesToBook>(rules_bytes) else {
        return Ok(refused_outcome("intent:malformed_inputs", 1));
    };
    let topics = Topics::default();
    let state = State { log_id: &place.log_id, domain_id: &place.domain_id, tables: &topics };
    let call = BookCall { at_ms, author: author.as_ref(), config, input_bytes: payload.len(), rules: &rules };
    let res = deal::settle(state, &input, &call, below).map_err(|_| No::Fault("state"))?;
    match res {
        Err(refusal) => Ok(refused_outcome(&refusal.code, refusal.stage)),
        Ok(settled) => {
            topics.write(&settled.writes);
            let up = encode(&settled.up);
            let mut map = Map::of("judged")
                .text("code", ACCEPTED)
                .text("stage", deal::stage_name(6))
                .bytes("answer", &settled.tx_id)
                .bytes("up", &up);
            if !settled.changes.is_empty() {
                map = map.list("changes", &settled.changes, write_change);
            }
            Ok(map.encode())
        }
    }
}

fn write_change(c: &ProgramChange, out: &mut Vec<u8>) {
    match c {
        ProgramChange::Stays { topic } => Map::new().text("topic", topic).value("stays", &true).write(out),
        ProgramChange::Notice { topic, notice } => Map::new().text("topic", topic).number("notice", *notice).write(out),
        ProgramChange::Next { stops, from_ms, topic, config, notice, program } => {
            let mut m = Map::new().text("topic", topic).number("from", *from_ms);
            if let Some(p) = program {
                m = m.bytes("program", p);
            }
            if let Some(cfg) = config {
                m = m.bytes("config", cfg);
            }
            if let Some(n) = notice {
                m = m.number("notice", *n);
            }
            if *stops == Some(true) {
                m = m.value("end", &true);
            }
            m.write(out);
        }
    }
}

const PART: u32 = 256;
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
    let tables = differ(&Path::top(), PART, &[])
        .iter()
        .map(|step| table_at(step).ok_or(No::Fault("state")))
        .collect::<Result<Vec<_>, _>>()?;
    let first = from.map_or(Some(0), |from| tables.iter().position(|table| *table == from)).ok_or(Malformed)?;
    let map = Map::of("rows");
    let Some(table) = tables.get(first).copied() else {
        return Ok(map.list("rows", &[], |_: &(), _| {}).encode());
    };
    let next = |table: Table, after: &[u8]| {
        let step = table_step(table);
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
        rows.push(query::filed(topic, table, key, now.get(table, key)?.as_deref()).map_err(|_| No::Fault("state"))?.encode());
    }
    let map = map.list("rows", &rows, |row, out| out.extend(row));
    let map = map.some("emptied", &[table.name()][..usize::from(emptied)], |name, out| write_text(out, name));
    let goes_on = goes_on.or_else(|| tables.get(first + 1).map(|table| next(*table, &[])));
    ensure(goes_on.is_none() || goes_on.as_deref() != at)?;
    Ok(map.maybe("next", goes_on.as_deref()).encode())
}
