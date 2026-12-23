//! How large a step is for somebody who has to be shown it (Spec 07 §7.2): counted from the rows it names at the most they can take, so that nobody
//! else can make it larger by what they keep beside them.
//!
//! The kernel reads rows only through what is counted here. One that was forgotten is a fault, and never a silent read.
use crate::ids::Id;
use crate::kernel::ref_of_output;
use crate::state::{pair, ref_key, Fault, Key, Rule, State, Stop, Table, Tables};
use crate::types::{Direction, IntentBody, ReadOnlyRef, Target, TargetKind, VersionedObject};
use alloc::{collections::BTreeMap, vec::Vec};

/// The most a step of a checkable ledger may take.
pub const BOUND: usize = 512 * 1024;
/// The way to one row, crowded at each of its 256 levels, with the key of its place in a private state.
pub const ROW: usize = 9_030;
/// The way to the twelve tables, with their keys.
pub const TABLES: usize = 2_020;

/// The most a row of a table can take (Spec 05 §1). Of an object or a program it is what is there, and an effect's row is nobody else's.
pub fn greatest(table: Table) -> usize {
    match table {
        Table::Accounts => 43,
        Table::Consumed => 144,
        Table::Definitions => 534,
        Table::Grants => 590,
        Table::Imports => 245,
        Table::Receipts | Table::Requests => 88,
        Table::Supply => 184,
        Table::Units => 44,
        Table::Intentions | Table::Objects | Table::Programs => 0,
    }
}

/// The rows of one step, each counted once, and what is left of the bound.
struct Sum {
    left: usize,
    /// Whether the value of the row is counted.
    rows: BTreeMap<Key, bool>,
}
impl Sum {
    fn take(&mut self, bytes: usize) -> Rule<()> {
        self.left = self.left.checked_sub(bytes).ok_or(Stop::Refused("bounds:not_checkable".into()))?;
        Ok(())
    }
    /// One more row, at the greatest it can have, unless it is counted already.
    fn row(&mut self, table: Table, key: Vec<u8>) -> Rule<()> {
        if self.rows.contains_key(&(table, key.clone())) {
            return Ok(());
        }
        self.rows.insert((table, key), false);
        self.take(ROW + greatest(table))
    }
    /// What is there under a row that is counted, once.
    fn value(&mut self, state: &State, table: Table, key: &[u8]) -> Rule<()> {
        let counted = self.rows.get_mut(&(table, key.to_vec())).ok_or(Stop::Fault(Fault::State("size")))?;
        if core::mem::replace(counted, true) {
            return Ok(());
        }
        let bytes = state.tables.size_of(table, key)?.unwrap_or(0);
        self.take(bytes)
    }
}

/// The rows a step may read and write.
pub struct Counted<'a> {
    tables: &'a dyn Tables,
    rows: BTreeMap<Key, bool>,
    /// How many effects it may write, whose rows are new with every fact.
    effects: usize,
}
impl Counted<'_> {
    fn has(&self, table: Table, key: &[u8]) -> bool {
        match table {
            Table::Intentions => self.effects > 0,
            _ => self.rows.contains_key(&(table, key.to_vec())),
        }
    }
    /// Whether nothing is written that was not counted.
    pub fn covers<'k>(&self, written: impl Iterator<Item = &'k Key>) -> Rule<()> {
        let mut effects = 0;
        for (table, key) in written {
            effects += usize::from(*table == Table::Intentions);
            if !self.has(*table, key) || effects > self.effects {
                return Err(Stop::Fault(Fault::State("size")));
            }
        }
        Ok(())
    }
}
impl Tables for Counted<'_> {
    fn get(&self, table: Table, key: &[u8]) -> Rule<Option<Vec<u8>>> {
        if self.has(table, key) { self.tables.get(table, key) } else { Err(Stop::Fault(Fault::State("size"))) }
    }
    fn size_of(&self, table: Table, key: &[u8]) -> Rule<Option<usize>> {
        if self.has(table, key) { self.tables.size_of(table, key) } else { Err(Stop::Fault(Fault::State("size"))) }
    }
}

/// The rows that a step names, as far as they can be told from what is there: what to load before it is judged.
pub fn named_rows(state: &State, b: &IntentBody, tx: &Id) -> Vec<Key> {
    let mut sum = Sum { left: usize::MAX, rows: BTreeMap::new() };
    // One that is refused half way is refused by the kernel too, and what was found until then does no harm
    let _ = enter(&mut sum, state, b, tx);
    sum.rows.into_keys().collect()
}

/// Counts a step whose form and parts are right. With `bytes`, of a ledger whose steps can be shown, it is refused with one code as soon as it is
/// over the bound, before anything costs much.
pub fn count<'a>(state: &State<'a>, b: &IntentBody, tx: &Id, bytes: Option<usize>) -> Rule<Counted<'a>> {
    let mut sum = Sum { left: bytes.map_or(usize::MAX, |_| BOUND), rows: BTreeMap::new() };
    if let Some(bytes) = bytes {
        sum.take(bytes)?;
        sum.take(TABLES)?;
    }
    let effects = enter(&mut sum, state, b, tx)?;
    Ok(Counted { tables: state.tables, rows: sum.rows, effects })
}
/// All rows in the order of the spec. Gives how many effects there may be.
fn enter(sum: &mut Sum, state: &State, b: &IntentBody, tx: &Id) -> Rule<usize> {
    // What follows from its form alone, whether it is good for anything or not
    sum.row(Table::Receipts, b.plan_id().to_vec())?;
    if let Some(key) = b.request_key() {
        sum.row(Table::Requests, key.to_vec())?;
    }
    let objects = || {
        let refs = b.refs.iter().filter_map(|r| if let ReadOnlyRef::Object { object } = r { Some(object) } else { None });
        b.inputs.iter().map(|r| (r, true)).chain(refs.map(|r| (r, false)))
    };
    for (r, _) in objects() {
        sum.row(Table::Objects, r.object_id.to_vec())?;
        sum.row(Table::Consumed, ref_key(r))?;
    }
    for w in &b.withdrawals {
        sum.row(Table::Accounts, pair(&w.principal, &w.resource_id))?;
        sum.row(Table::Definitions, w.resource_id.to_vec())?;
    }
    for (i, o) in b.outputs.iter().enumerate() {
        let object = ref_of_output(b, tx, i)?;
        if !o.is_payment() {
            sum.row(Table::Objects, object.object_id.to_vec())?;
        }
        if o.capability.is_some() {
            sum.row(Table::Grants, object.object_id.to_vec())?;
        }
        for r in &o.resources {
            sum.row(Table::Definitions, r.resource_id.to_vec())?;
            if let Some(owner) = o.ownership.principal().filter(|_| o.is_payment()) {
                sum.row(Table::Accounts, pair(owner, &r.resource_id))?;
            }
        }
    }
    for d in &b.deltas {
        sum.row(Table::Definitions, d.entry.resource_id.to_vec())?;
        sum.row(Table::Supply, d.entry.resource_id.to_vec())?;
        // A burn neither reads nor writes who minted them
        for unit in d.entry.units().iter().filter(|_| d.direction == Direction::Mint) {
            sum.row(Table::Units, pair(&d.entry.resource_id, unit))?;
        }
    }
    for d in &b.definitions {
        sum.row(Table::Definitions, d.resource_id.to_vec())?;
        sum.row(Table::Supply, d.resource_id.to_vec())?;
    }
    for p in &b.programs {
        // Its bytes are counted with the step's, whether the ledger has it or not
        let id = crate::ids::content_ref(p);
        sum.row(Table::Programs, id.to_vec())?;
        sum.rows.insert((Table::Programs, id.to_vec()), true);
    }
    for id in &b.revocations {
        sum.row(Table::Grants, id.to_vec())?;
    }
    for r in &b.refs {
        let ReadOnlyRef::Import { import_id, target } = r else { continue };
        // Whoever uses it up. Another target has no row, and is refused later
        if let Some(actor) = actor(target, b) {
            sum.row(Table::Imports, pair(actor, import_id))?;
        }
    }

    // What follows from its objects, each at the value that is there, of whatever version
    let (mut programs, mut effects) = (Vec::new(), 0);
    for (r, input) in objects() {
        sum.value(state, Table::Objects, &r.object_id)?;
        let Some(VersionedObject { resources, ownership, capability, .. }) = state.object(&r.object_id)? else { continue };
        for r in &resources {
            sum.row(Table::Definitions, r.resource_id.to_vec())?;
        }
        if let Some(program) = ownership.program() {
            sum.row(Table::Programs, program.to_vec())?;
            programs.push(*program);
            if input {
                sum.take(ROW)?;
                effects += 1;
            }
        }
        if let Some(c) = &capability {
            for id in core::iter::once(&r.object_id).chain(&c.lineage) {
                sum.row(Table::Grants, id.to_vec())?;
            }
        }
    }
    for id in &b.revocations {
        for id in state.grant(id)?.iter().flat_map(|g| &g.lineage) {
            sum.row(Table::Grants, id.to_vec())?;
        }
    }

    // The programs that decide over what is minted, burned, defined or put under a guard
    for d in &b.deltas {
        let own = b.definitions.iter().find(|own| own.resource_id == d.entry.resource_id);
        let policy = own.map_or_else(|| Ok(state.definition(&d.entry.resource_id)?.and_then(|d| d.policy)), |d| Ok(d.policy))?;
        programs.extend(policy.map(|p| p.0));
    }
    programs.extend(b.definitions.iter().filter_map(|d| d.policy).map(|p| p.0));
    programs.extend(b.outputs.iter().filter_map(|o| o.ownership.program()).copied());
    for program in programs {
        sum.row(Table::Programs, program.to_vec())?;
        sum.value(state, Table::Programs, &program)?;
    }
    Ok(effects)
}
/// Who would use up an import with this target, if it can.
fn actor<'a>(target: &Target, b: &'a IntentBody) -> Option<&'a Id> {
    let i = target.index as usize;
    match target.kind {
        TargetKind::Input => b.inputs.get(i).map(|r| &r.object_id),
        TargetKind::ResourceDelta => b.deltas.get(i).map(|d| &d.entry.resource_id),
        TargetKind::Withdrawal => b.withdrawals.get(i).map(|w| &w.principal),
        _ => None,
    }
}
