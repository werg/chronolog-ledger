//! Layer-1 ledger rules batch program (Spec 11 §2).
//!
//! `about`: `functions: ["admit", "settle"]`, `below: ["book"]`, `approves: true`.
//! - `start`: returns `done.begins` initializing `"book"` with `config.book`, `config.book_config`, `config.notice_ms`, and `genesis`.
//! - `bound`: returns `frozen/<id>` uses, and single ask `"book"`.
//! - `admit`: validates `Own`, that the book is told of the same `Own`, `Own.rules`, home checkability, and hands `RulesToBook` down to `"book"`.
//! - `settle`: verifies `BookToRules.left` against `frozen/<id>` and `BookToRules.freezes` verdicts, writes `frozen/<id>`.
#[allow(dead_code)]
mod words;

use book::cbor::{Cbor, decode, encode, head, write_bytes, write_text, Malformed};
use book::deal::{self, ACCEPTED};
use book::ids::{DomainId, Id};
use book::imports::read_shown_parts;
use book::maps::{Fields, Map};
use book::state::Stop;
use book::types::{NeedsBelow, TopicUse};
use rules::config::RulesConfig;
use rules::freezing;
use rules::kernel::{self, RulesContext};
use rules::query::{self, RulesQuestion};
use rules::work;
use words::{current_frozen_row, FrozenTopics, SoonFrozen};

const INTERFACES: [&str; 3] = [query::RULES_READ, query::RULES_ROWS, "ledger/transaction/1"];
const ADOPTS: [Id; 0] = [];
const BELOW: [&str; 1] = ["book"];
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

struct Place {
    log_id: Id,
    domain_id: DomainId,
    module: Id,
}

fn place_and_config(f: &mut Fields) -> Result<(Place, RulesConfig, Vec<u8>), No> {
    let place = f.map("place", |p| {
        let _: Id = p.get("creator")?;
        Ok(Place {
            log_id: p.get("log")?,
            domain_id: p.get::<DomainId>("domain")?,
            module: p.get("module")?,
        })
    })?;
    let config_bytes = f.bytes("config")?.to_vec();
    let config = RulesConfig::of(&config_bytes).map_err(|_| No::Fault("config"))?;
    Ok((place, config, config_bytes))
}

fn answer(message: &[u8]) -> Result<Vec<u8>, No> {
    let mut f = Fields::open(message)?;
    let kind = f.text("kind")?;
    if kind == "about" {
        f.end()?;
        return Ok(about());
    }
    let (place, config, config_bytes) = place_and_config(&mut f)?;
    match kind {
        "bound" => {
            let payload = f.bytes("payload")?;
            let _ = f.bytes("seal")?;
            f.end()?;
            Ok(bound(&config, payload))
        }
        "start" => {
            let genesis = f.bytes("genesis")?;
            f.end()?;
            Ok(Map::of("done")
                .list("begins", &[()], |_, out| {
                    Map::new()
                        .text("topic", "book")
                        .bytes("program", &config.book)
                        .bytes("config", &config.book_config)
                        .number("notice", config.notice_ms)
                        .bytes("genesis", genesis)
                        .write(out);
                })
                .encode())
        }
        "admit" => {
            let (payload, shown) = f.map("fact", |fact| {
                let _: Id = fact.get("id")?;
                let _: Option<Id> = fact.some("author")?;
                let _: u64 = fact.get("atMs")?;
                let payload = fact.bytes("payload")?;
                let _ = fact.bytes("seal")?;
                // Nobody looks at them here but for a home
                let shown = if config.home.is_some() { read_shown_parts(fact)? } else { fact.raw("shown").map(|_| Vec::new()).unwrap_or_default() };
                Ok((payload, shown))
            })?;
            f.end()?;
            let ctx = RulesContext {
                log_id: place.log_id,
                domain_id: &place.domain_id,
                module: place.module,
                config: &config,
                config_bytes: &config_bytes,
            };
            match kernel::admit_with_note(&ctx, payload, &shown) {
                Err(r) => Ok(Map::of("judged")
                    .text("code", &r.code)
                    .text("stage", "syntax")
                    .bytes("answer", &[])
                    .value("lasts", &true)
                    .encode()),
                Ok((to_book, own_note)) => {
                    let given = encode(&to_book);
                    Ok(Map::of("admitted")
                        .bytes("note", own_note.as_deref().unwrap_or(&[]))
                        .list("each", &[("book", given)], |(topic, bytes), out| {
                            Map::new().text("topic", topic).bytes("given", bytes).write(out);
                        })
                        .encode())
                }
            }
        }
        "settle" => {
            let (at_ms, payload) = f.map("fact", |fact| {
                let _: Id = fact.get("id")?;
                let _: Option<Id> = fact.some("author")?;
                let at_ms: u64 = fact.get("atMs")?;
                let payload = fact.bytes("payload")?;
                let _ = fact.bytes("seal")?;
                let _ = fact.raw("shown");
                Ok((at_ms, payload))
            })?;
            let note = f.maybe_bytes("note")?;
            let below: Vec<(&str, &[u8], Option<&[u8]>)> = f.maps("below", |b| {
                let topic = b.text("topic")?;
                let _: Id = b.get("program")?;
                let ans = b.bytes("answer")?;
                let up = b.maybe_bytes("up")?;
                Ok((topic, ans, up))
            })?;
            f.end()?;
            let Some((_, tx_answer, Some(up))) = below.iter().find(|(t, _, _)| *t == "book") else {
                return Ok(Map::of("judged").text("code", "intent:malformed_inputs").text("stage", "deal").bytes("answer", &[]).encode());
            };
            let topics = FrozenTopics::default();
            let settled = match note {
                Some([]) => kernel::settle_note(&topics, None, up, at_ms),
                Some(bytes) => kernel::settle_note(&topics, Some(bytes), up, at_ms),
                None => kernel::settle(&topics, payload, up, at_ms).map(|u| (u, kernel::open_entry(payload).is_some_and(|e| e.own.book))),
            };
            match settled {
                Err(r) => Ok(Map::of("judged").text("code", &r.code).text("stage", "deal").bytes("answer", &[]).encode()),
                Ok((updates, announces_book)) => {
                    topics.write(&updates);
                    let done = Map::of("judged").text("code", ACCEPTED).text("stage", "done").bytes("answer", tx_answer);
                    let Some(from) = config.book_from.filter(|_| announces_book) else {
                        return Ok(done.encode());
                    };
                    let change = |_: &(), out: &mut Vec<u8>| {
                        Map::new().text("topic", "book").number("from", from).bytes("program", &config.book).bytes("config", &config.book_config).write(out);
                    };
                    Ok(done.list("changes", &[()], change).encode())
                }
            }
        }
        "query" => {
            let (interface, ask) = (f.text("interface")?, f.bytes("ask")?);
            f.end()?;
            let questions: Vec<RulesQuestion> = decode(ask).ok().filter(|_| interface == query::RULES_READ).ok_or(No::Fault("interface"))?;
            let topics = FrozenTopics::default();
            let _ = query::answers(&SoonFrozen(&topics), &config, &questions);
            Ok(Map::of("answer").bytes("bytes", &query::answers(&topics, &config, &questions)?).encode())
        }
        "changes" => {
            let (interface, topic, at) = (f.text("interface")?, f.text("topic")?, f.maybe_bytes("at")?);
            f.end()?;
            if interface != query::RULES_ROWS {
                return Err(No::Fault("interface"));
            }
            if at.is_some() || topic.is_empty() {
                return Ok(Map::of("rows").list("rows", &[] as &[()], |_, _| {}).encode());
            }
            let Some(id) = freezing::parse_topic(topic) else {
                return Err(Malformed.into());
            };
            let row = current_frozen_row()?;
            let filed = query::filed(&id, row.as_deref()).map_err(|_| No::Fault("state"))?.encode();
            Ok(Map::of("rows").list("rows", &[filed], |r, out| out.extend(r)).encode())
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
        .list("functions", &FUNCTIONS, texts)
        .list("below", &BELOW, texts)
        .value("approves", &true)
        .encode()
}

fn bound(config: &RulesConfig, payload: &[u8]) -> Vec<u8> {
    let empty = |fuel: u64| {
        Map::of("bound")
            .number("fuel", fuel)
            .list("uses", &[] as &[()], |_, _| {})
            .list("signers", &[] as &[Id], |_, _| {})
            .encode()
    };
    let Some(entry) = kernel::open_entry(payload) else {
        return empty(work::of_bytes(payload.len()));
    };
    let own_fuel = work::rules_fuel(payload.len(), entry.book_input.deal.shows, entry.own.looked_up());
    if own_fuel.saturating_add(u64::from(entry.payload.book.fuel)) > config.max_fuel {
        return empty(work::of_bytes(payload.len()));
    }
    // Which program stands at `book` is a row that a use of it as `write` gives, and nothing of the book's own
    let next_book = entry.own.book.then(|| ("book".to_string(), "write"));
    let own_uses: Vec<(String, &'static str)> =
        next_book.into_iter().chain(freezing::topic_uses(&entry.own, &entry.book_input).into_iter().map(|(id, how)| (freezing::topic_name(&id), how))).collect();
    // A deal of so many accounts is one that the book can't take, and names nothing
    if own_uses.len() > book::topics::MAX_NAMED {
        return empty(work::of_bytes(payload.len()));
    }

    let below = &entry.payload.book;
    let known = || deal::needs_in_all(&entry.book_input, below.input.len(), &decode(&config.book_config).ok()?);
    let (program, NeedsBelow { uses, mut signers }) = match &below.other {
        Some(other) => (other.program, other.needs.clone()),
        None => (config.book, known().unwrap_or_default()),
    };
    signers.sort();
    signers.dedup();

    let map = Map::of("bound")
        .number("fuel", own_fuel)
        .list("uses", &own_uses, |(name, how), out| {
            head(out, 4, 2);
            write_text(out, name);
            write_text(out, how);
        })
        .list("signers", &[] as &[Id], |_, _| {});

    map.list("asks", &[()], |_, out| {
        let mut am = Map::new()
            .text("topic", "book")
            .bytes("program", &program)
            .number("fuel", u64::from(below.fuel))
            .bytes("input", &below.input)
            .list("uses", &TopicUse::in_order(&uses), |u, out| u.write(out));
        if !signers.is_empty() {
            am = am.list("signers", &signers, |id, out| write_bytes(out, id));
        }
        am.write(out);
    })
    .encode()
}
