//! What can be asked of a state, and how a device follows it to keep tables of its own (Spec 05 §5).
use crate::capabilities::{left, MAX_ACTS};
use crate::cbor::{ensure, head, whole, write_bytes, write_text, Cbor, Malformed, Read, Reader, MAX_PART_BYTES};
use crate::choice;
use crate::ids::{request_key, Amount, Id};
use crate::kernel::{
    Programs, MAX_ACCOUNTS, MAX_DATUM_BYTES, MAX_DEFINITIONS, MAX_DELTAS, MAX_IMPORTS, MAX_INPUTS, MAX_OBJECT_RESOURCES, MAX_OUTPUTS, MAX_PROGRAMS,
    MAX_REFS, MAX_REVOCATIONS, MAX_SIGNERS, MAX_STATEMENTS, MAX_USES, MAX_WITHDRAWALS,
};
use crate::messages::Map;
use crate::program::Config;
use crate::size;
use crate::state::{pair, Fault, Rule, State, Stop, Table};
use crate::tree::{Part, Tree};
use crate::types::{ObjectRef, VersionedObject};
use alloc::{collections::BTreeSet, vec::Vec};

pub const READ: &str = "ledger/read/1";
pub const ROWS: &str = "ledger/rows/1";

choice! { Question {
    Object = "object" { object_id: Id = "objectId" },
    Consumed = "consumed" { version: u64 = "version", object_id: Id = "objectId" },
    Balance = "balance" { owner: Id = "owner", resource_id: Id = "resourceId" },
    Resource = "resource" { resource_id: Id = "resourceId" },
    Grant = "grant" { time_ms: u64 = "timeMs", object_id: Id = "objectId" },
    Request = "request" { signers: Vec<Id> = "signers", command_id: Id = "commandId" },
    Receipt = "receipt" { plan_id: Id = "planId" },
    Import = "import" { actor: Id = "actor", import_id: Id = "importId" },
    Program = "program" { bytes: bool = "bytes", program: Id = "program" },
    Intention = "intention" { effect_id: Id = "effectId" },
    Unit = "unit" { unit: Id = "unit", resource_id: Id = "resourceId" },
    Limits = "limits" {},
} }

/// The answers, as one list in the order of the questions.
pub fn answers(state: &State, config: &Config, questions: &[Question]) -> Rule<Vec<u8>> {
    let mut out = Vec::new();
    head(&mut out, 4, questions.len() as u64);
    for q in questions {
        answer(state, config, q, &mut out)?;
    }
    Ok(out)
}
fn answer(state: &State, config: &Config, q: &Question, out: &mut Vec<u8>) -> Rule<()> {
    // A record is answered as its row has it
    let mut row = |table, key: &[u8]| -> Rule<()> {
        match state.tables.get(table, key)? {
            Some(row) => out.extend(row),
            None => out.push(0xf6),
        }
        Ok(())
    };
    match q {
        Question::Object { object_id } => row(Table::Objects, object_id),
        Question::Consumed { version, object_id } => row(Table::Consumed, &crate::state::ref_key(&ObjectRef { version: *version, object_id: *object_id })),
        Question::Request { signers, command_id } => row(Table::Requests, &request_key(state.log_id, state.domain_id, signers, command_id)),
        Question::Receipt { plan_id } => row(Table::Receipts, plan_id),
        Question::Import { actor, import_id } => row(Table::Imports, &pair(actor, import_id)),
        Question::Intention { effect_id } => row(Table::Intentions, effect_id),
        Question::Unit { unit, resource_id } => row(Table::Units, &pair(resource_id, unit)),
        Question::Balance { owner, resource_id } => {
            state.balance(owner, resource_id)?.map_or(Amount::ZERO, |a| a.balance).write(out);
            Ok(())
        }
        Question::Resource { resource_id } => {
            let (definition, supply) = (state.definition(resource_id)?, state.supply(resource_id)?);
            match definition.zip(supply) {
                Some((d, s)) => Map::new().value("definition", &d).value("supply", &s).write(out),
                None => out.push(0xf6),
            }
            Ok(())
        }
        Question::Grant { time_ms, object_id } => {
            let Some(own) = state.grant(object_id)? else {
                out.push(0xf6);
                return Ok(());
            };
            let mut grants = Vec::from([own]);
            for id in grants[0].lineage.clone().iter().rev() {
                // An ancestor outlives whatever comes from it
                grants.extend(state.grant(id)?);
            }
            Map::new().value("grants", &grants).value("left", &left(&grants, *time_ms)).write(out);
            Ok(())
        }
        Question::Program { bytes: true, program } => {
            state.program(program)?.write(out);
            Ok(())
        }
        Question::Program { bytes: false, program } => {
            state.has(Table::Programs, program)?.then_some(true).write(out);
            Ok(())
        }
        Question::Limits {} => {
            limits(config, out);
            Ok(())
        }
    }
}
fn limits(config: &Config, out: &mut Vec<u8>) {
    let bounds: [(&'static str, usize); 21] = [
        ("inputs", MAX_INPUTS),
        ("references", MAX_REFS),
        ("outputs", MAX_OUTPUTS),
        ("withdrawals", MAX_WITHDRAWALS),
        ("accounts", MAX_ACCOUNTS),
        ("deltas", MAX_DELTAS),
        ("signers", MAX_SIGNERS),
        ("imports", MAX_IMPORTS),
        ("statements", MAX_STATEMENTS),
        ("uses", MAX_USES),
        ("acts", MAX_ACTS),
        ("revocations", MAX_REVOCATIONS),
        ("definitions", MAX_DEFINITIONS),
        ("programs", MAX_PROGRAMS),
        ("datumBytes", MAX_DATUM_BYTES),
        ("objectResources", MAX_OBJECT_RESOURCES),
        ("partBytes", MAX_PART_BYTES),
        // These three hold where a step can be shown to others
        ("stepBytes", size::BOUND),
        ("stepRowBytes", size::ROW),
        ("stepTableBytes", size::TABLES),
        ("delegations", crate::types::MAX_DELEGATION_DEPTH as usize),
    ];
    let bounds = |out: &mut Vec<u8>| bounds.into_iter().fold(Map::new(), |map, (name, n)| map.number(name, n as u64)).write(out);
    let map = Map::new().number("maxFuel", config.max_fuel).value("open", &(config.programs == Programs::Open));
    map.value("checkable", &config.checkable.is_some()).put("bounds", bounds).write(out);
}

/// Rows of one answer, and the bytes after which it is full.
const MAX_ROWS: usize = 1024;
const MAX_BYTES: usize = 4 << 20;

struct Row {
    table: Table,
    key: Vec<u8>,
    row: Option<Vec<u8>>,
}
/// How far a device has been told what changed.
pub struct Following {
    from: Option<Id>,
    pub to: Id,
    /// The table it is at, and the place in it after which to go on.
    table: usize,
    after: Option<Id>,
    /// What the next answer has so far.
    emptied: Vec<Table>,
    rows: Vec<Row>,
}
impl Following {
    pub fn new(from: Option<Id>, to: Id) -> Self {
        Self { from, to, table: 0, after: None, emptied: Vec::new(), rows: Vec::new() }
    }
    pub fn is_done(&self) -> bool {
        self.table == Table::ALL.len()
    }
    /// The next answer, or what has to be loaded for it.
    pub fn part(&mut self, tree: &mut Tree) -> Rule<Result<Vec<u8>, Vec<Id>>> {
        let was = self.from.map(|from| tree.state(&from)).transpose()?;
        let is = tree.state(&self.to)?;
        let mut bytes: usize = self.rows.iter().map(Row::size).sum();
        while let Some(table) = Table::ALL.get(self.table) {
            if self.rows.len() >= MAX_ROWS || bytes >= MAX_BYTES {
                break;
            }
            // A few at a time, since nobody knows how long they are
            let most = (MAX_ROWS - self.rows.len()).min(64);
            match tree.differ(*table, was, is, self.after.as_ref(), most) {
                Ok(Part::Lacking(all)) => return Ok(Err(all)),
                Err(Stop::Fault(Fault::Missing(digest))) => return Ok(Err(Vec::from([digest]))),
                Err(stop) => return Err(stop),
                Ok(Part::Emptied) => {
                    self.emptied.push(*table);
                    self.table += 1;
                }
                Ok(Part::Rows(rows, more)) => {
                    let rows = rows.into_iter().map(|(key, row)| Row { table: *table, key, row });
                    self.rows.extend(rows.inspect(|row| bytes += row.size()));
                    self.after = more;
                    self.table += usize::from(more.is_none());
                }
            }
        }
        let (emptied, rows) = (core::mem::take(&mut self.emptied), core::mem::take(&mut self.rows));
        // What cannot be filed was not written by this program
        let filed: Vec<_> = rows.iter().map(Row::filed).collect::<Read<_>>().map_err(|_| Stop::Fault(Fault::State("rows")))?;
        let answer = Map::of("rows").some("emptied", &emptied, |t, out| write_text(out, t.name())).value("last", &self.is_done());
        Ok(Ok(answer.list("rows", &filed, |row, out| out.extend(row)).encode()))
    }
}

impl Row {
    fn size(&self) -> usize {
        self.key.len() + self.row.as_ref().map_or(0, Vec::len)
    }
    /// As the answer has it, under everything by which somebody may look for it.
    fn filed(&self) -> Read<Vec<u8>> {
        let map = Map::new().text("table", self.table.name()).bytes("key", &self.key);
        let Some(row) = &self.row else {
            return Ok(map.put("labels", |out| head(out, 5, 0)).encode());
        };
        let value = Map::new().put("key", |out| self.parts(out)).put("row", |out| {
            // A program's row is no record
            if self.table == Table::Programs { write_bytes(out, row) } else { out.extend(row) }
        });
        let labels = labels(self.table, &self.key, row)?;
        let labels = labels.into_iter().filter(|(_, of)| !of.is_empty()).fold(Map::new(), |map, (name, of)| {
            let of: Vec<Id> = of.into_iter().collect();
            map.value(name, &of)
        });
        Ok(map.bytes("value", &value.encode()).put("labels", |out| labels.write(out)).encode())
    }
    /// The parts of its key. Whatever is no list there is one or two ids.
    fn parts(&self, out: &mut Vec<u8>) {
        if self.table == Table::Consumed {
            return out.extend(&self.key);
        }
        let parts: Vec<&[u8]> = self.key.chunks(32).collect();
        head(out, 4, parts.len() as u64);
        parts.iter().for_each(|part| write_bytes(out, part));
    }
}

fn labels(table: Table, key: &[u8], row: &[u8]) -> Read<Vec<(&'static str, BTreeSet<Id>)>> {
    let of = |from: usize| -> Read<BTreeSet<Id>> { Ok(BTreeSet::from([key.get(from..from + 32).and_then(|id| id.try_into().ok()).ok_or(Malformed)?])) };
    Ok(match table {
        Table::Accounts => Vec::from([("owner", of(0)?), ("asset", of(32)?)]),
        Table::Definitions | Table::Supply | Table::Units => Vec::from([("asset", of(0)?)]),
        Table::Objects => {
            let o: VersionedObject = crate::cbor::decode(row)?;
            let spec = o.capability.as_ref().map(|c| &c.spec);
            let mut named = BTreeSet::new();
            if o.ownership.program().is_some() {
                whole(&o.datum, |r| ids_in(r, &mut named))?;
            }
            let assets = o.resources.iter().map(|r| r.resource_id).chain(spec.iter().flat_map(|s| s.resources().iter().copied()));
            Vec::from([
                ("owner", o.ownership.principal().copied().into_iter().collect()),
                ("contract", o.ownership.program().copied().into_iter().collect()),
                ("grantor", spec.and_then(|s| s.grantor()).copied().into_iter().collect()),
                ("asset", assets.collect()),
                ("named", named),
            ])
        }
        _ => Vec::new(),
    })
}
/// Every string of 32 bytes in the next value, whose form is known to be right.
fn ids_in(r: &mut Reader, out: &mut BTreeSet<Id>) -> Read<()> {
    match r.kind() {
        Some(2) => {
            out.extend(Id::try_from(r.bytes()?).ok());
            Ok(())
        }
        Some(4) => (0..r.array()?).try_for_each(|_| ids_in(r, out)),
        Some(5) => (0..r.map()?).try_for_each(|_| {
            r.text()?;
            ids_in(r, out)
        }),
        kind => {
            ensure(kind.is_some())?;
            r.any().map(|_| ())
        }
    }
}
