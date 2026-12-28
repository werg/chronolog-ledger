//! Read queries and `changes` row indexing for the rules (`frozen/<id>` and limits).
use crate::config::RulesConfig;
use crate::freezing::{Frozen, FROZEN_ROW};
use book::cbor::{decode, head, write_bytes, Read};
use book::choice;
use book::ids::{frozen_id, Id};
use book::maps::Map;
use book::state::Rule;
use alloc::vec::Vec;

pub const RULES_READ: &str = "ledger/rules/1";
pub const RULES_ROWS: &str = "ledger/rows/1";

choice! {
    RulesQuestion {
        Frozen = "frozen" { owner: Id = "owner", resource_id: Id = "resourceId" },
        Limits = "limits" {},
    }
}

pub trait RulesTables {
    fn frozen_row(&self, id: &Id) -> Rule<Option<Vec<u8>>>;
}

pub fn answers(tables: &impl RulesTables, config: &RulesConfig, questions: &[RulesQuestion]) -> Rule<Vec<u8>> {
    let mut out = Vec::new();
    head(&mut out, 4, questions.len() as u64);
    for q in questions {
        match q {
            RulesQuestion::Frozen { owner, resource_id } => match tables.frozen_row(&frozen_id(owner, resource_id))? {
                Some(row) => out.extend(row),
                None => out.push(0xf6),
            },
            RulesQuestion::Limits {} => {
                Map::new()
                    .number("maxFuel", config.max_fuel)
                    .number("noticeMs", config.notice_ms)
                    .value("checkable", &config.home.is_some())
                    .bytes("book", &config.book)
                    .write(&mut out);
            }
        }
    }
    Ok(out)
}

pub fn filed(id: &Id, row: Option<&[u8]>) -> Read<Map> {
    let map = Map::new().text("table", FROZEN_ROW).bytes("key", id);
    let Some(row) = row else {
        return Ok(map.put("labels", |out| head(out, 5, 0)));
    };
    let value = Map::new()
        .put("key", |out| {
            head(out, 4, 1);
            write_bytes(out, id);
        })
        .put("row", |out| out.extend(row));
    let f: Frozen = decode(row)?;
    let labels = Map::new()
        .value("owner", &Vec::from([f.owner]))
        .value("asset", &Vec::from([f.resource_id]));
    Ok(map.bytes("value", &value.encode()).put("labels", |out| labels.write(out)))
}
