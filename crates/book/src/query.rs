//! Read queries and row indexing (`changes`) for the money book's own tables (Spec 05 §1 and §5).
use crate::cbor::{encode, head, write_bytes, Cbor, Malformed, Read, MAX_PART_BYTES};
use crate::choice;
use crate::ids::Id;
use crate::maps::Map;
use crate::signed::{MAX_DEFINITIONS, MAX_PAYLOAD_BYTES, MAX_SIGNERS, MAX_STATEMENTS};
use crate::state::{Balance, Rule, State, Table, Topic};
use crate::types::{BookConfig, Mark};
use crate::work;
use alloc::{collections::BTreeSet, rc::Rc, vec::Vec};

pub const BOOK_READ: &str = "ledger/book/1";
pub const BOOK_ROWS: &str = "ledger/rows/1";

choice! {
    /// Questions answered directly by the money book.
    BookQuestion {
        Balance = "balance" { owner: Id = "owner", resource_id: Id = "resourceId" },
        Resource = "resource" { resource_id: Id = "resourceId" },
        Mark = "mark" { mark: Mark = "mark", topic: Rc<str> = "topic" },
        /// Another account's raw key, read from `state/<id>`.
        State = "state" { key: Rc<[u8]> = "rowKey", account: Id = "account" },
        Limits = "limits" {},
    }
}

pub fn answers(state: &State, config: &BookConfig, questions: &[BookQuestion]) -> Rule<Vec<u8>> {
    let mut out = Vec::new();
    head(&mut out, 4, questions.len() as u64);
    for q in questions {
        answer(state, config, q, &mut out)?;
    }
    Ok(out)
}

fn answer(state: &State, config: &BookConfig, q: &BookQuestion, out: &mut Vec<u8>) -> Rule<()> {
    match q {
        BookQuestion::State { account, key } => {
            state.state_row_of(account, key)?.write(out);
            Ok(())
        }
        BookQuestion::Mark { mark, topic } => {
            let (table, period) = mark.table();
            let there: Option<u32> = if let (Some(topic), Some(_)) = (Topic::read(topic), period) {
                state.read(topic, table, &[])?
            } else {
                None
            };
            let found = Topic::read(topic).map_or(Ok(None), |topic| state.marked(topic, mark))?;
            Map::new().value("mark", &found).value("known", &(there <= period)).write(out);
            Ok(())
        }
        BookQuestion::Balance { owner, resource_id } => {
            state.balance(owner, resource_id)?.amount.write(out);
            Ok(())
        }
        BookQuestion::Resource { resource_id } => {
            let (definition, supply) = (state.definition(resource_id)?, state.supply(resource_id)?);
            match definition.zip(supply) {
                Some((d, s)) => Map::new().value("definition", &d).value("supply", &s).write(out),
                None => out.push(0xf6),
            }
            Ok(())
        }
        BookQuestion::Limits {} => {
            limits(config, out);
            Ok(())
        }
    }
}

fn limits(config: &BookConfig, out: &mut Vec<u8>) {
    let bounds: [(&'static str, usize); 10] = [
        ("asks", crate::ask::MAX_ASKS),
        ("asked", crate::ask::MAX_ASKED),
        ("from", crate::gives::MAX_FROM),
        ("gives", crate::gives::MAX_GIVES),
        ("wants", crate::gives::MAX_WANTS),
        ("signers", MAX_SIGNERS),
        ("statements", MAX_STATEMENTS),
        ("definitions", MAX_DEFINITIONS),
        ("payloadBytes", MAX_PAYLOAD_BYTES),
        ("partBytes", MAX_PART_BYTES),
    ];
    let step = Map::new()
        .number("stepBytes", work::MAX_STEP_BYTES)
        .number("stepFuelBytes", work::EVIDENCE_PER_FUEL)
        .number("stepTopicBytes", work::EVIDENCE_PER_TOPIC);
    let bounds = |out: &mut Vec<u8>| bounds.into_iter().fold(step, |map, (name, n)| map.number(name, n as u64)).write(out);
    Map::new()
        .number("maxFuel", config.max_fuel)
        .number("noticeMs", config.notice_ms)
        .put("bounds", bounds)
        .write(out);
}

/// One row of `changes` for a book-owned topic.
pub fn filed(topic: &Topic, table: Table, key: &[u8], row: Option<&[u8]>) -> Read<Map> {
    let map = Map::new().text("table", table.name()).bytes("key", &[&topic.id()[..], key].concat());
    let Some(row) = row else {
        return Ok(map.put("labels", |out| head(out, 5, 0)));
    };
    let amount = if table == Table::Balances {
        Some(encode(&Balance::read(Some(row)).map_err(|_| Malformed)?.amount))
    } else {
        None
    };
    let value = Map::new()
        .put("key", |out| parts(topic.id(), key, out))
        .put("row", |out| match &amount {
            Some(amount) => out.extend(amount),
            None if table.has_bytes() => write_bytes(out, row),
            None => out.extend(row),
        });
    let labels = labels(topic.id(), table, key)?;
    let labels = labels.into_iter().filter(|(_, of)| !of.is_empty()).fold(Map::new(), |map, (name, of)| {
        let of: Vec<Id> = of.into_iter().collect();
        map.value(name, &of)
    });
    Ok(map.bytes("value", &value.encode()).put("labels", |out| labels.write(out)))
}

fn parts(topic: &Id, key: &[u8], out: &mut Vec<u8>) {
    head(out, 4, 1 + u64::from(!key.is_empty()));
    write_bytes(out, topic);
    if !key.is_empty() {
        write_bytes(out, key);
    }
}

fn labels(topic: &Id, table: Table, key: &[u8]) -> Read<Vec<(&'static str, BTreeSet<Id>)>> {
    let topic = BTreeSet::from([*topic]);
    Ok(match table {
        Table::Balances => Vec::from([("owner", topic), ("asset", BTreeSet::from([key.try_into().map_err(|_| Malformed)?]))]),
        Table::Definitions | Table::Supply => Vec::from([("asset", topic)]),
        Table::Marks if key.first() == Some(&Mark::UNIT) => Vec::from([("asset", topic)]),
        _ => Vec::new(),
    })
}
