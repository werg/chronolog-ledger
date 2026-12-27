//! The words by which the ledger asks its runner (Chronolog's docs/BATCH_PROGRAMS.md, "The words").
//!
//! What isn't at hand is never told: the call ends at that word, and begins anew once it is there. So an answer is always what stands in the state.
use ledger::cbor::whole;
use ledger::ids::Id;
use ledger::paths::{row_path, table_step, value};
use ledger::kernel::Judges;
use ledger::state::{Add, Fault, Host, Key, Program, Rule, Stop, Table, Tables, Topic, Writes};
use ledger::work::UNIT;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

mod raw {
    #[link(wasm_import_module = "state")]
    extern "C" {
        pub fn topic(name: *const u8, size: usize) -> u32;
        pub fn get(topic: u32, path: *const u8, size: usize) -> i32;
        pub fn soon(topic: u32, path: *const u8, size: usize);
        pub fn answer(to: *mut u8);
        pub fn has(topic: u32, path: *const u8, size: usize) -> u32;
        pub fn size(topic: u32, path: *const u8, size: usize) -> i64;
        pub fn list(topic: u32, path: *const u8, size: usize, most: u32, after: *const u8, after_size: usize) -> i32;
        pub fn differ(path: *const u8, size: usize, most: u32, after: *const u8, after_size: usize) -> i32;
        pub fn set(topic: u32, path: *const u8, size: usize, value: *const u8, value_size: usize);
        pub fn drop(topic: u32, path: *const u8, size: usize);
        pub fn offer(topic: u32, path: *const u8, size: usize, value: *const u8, value_size: usize);
        pub fn add(topic: u32, path: *const u8, size: usize, value: *const u8, value_size: usize);
        pub fn signed(by: *const u8, message: *const u8, size: usize, signature: *const u8, signature_size: usize) -> u32;
        pub fn ask(program: *const u8, program_size: usize, message: *const u8, size: usize, instructions: u64) -> i32;
        pub fn verdict(module: *const u8, message: *const u8, size: usize) -> i32;
    }
}

/// A path, as the words take it.
pub struct Path(Vec<u8>);
impl Path {
    fn of(steps: &[Vec<u8>]) -> Self {
        let size = |n: usize| u32::try_from(n).expect("a path is short").to_le_bytes();
        let mut out = Vec::from(size(steps.len()));
        for step in steps {
            out.extend(size(step.len()));
            out.extend(step);
        }
        Self(out)
    }
    /// The topic itself.
    pub fn top() -> Self {
        Self::of(&[])
    }
    pub fn table(table: Table) -> Self {
        Self::of(&[table_step(table)])
    }
    pub fn row(table: Table, key: &[u8]) -> Self {
        Self::of(&row_path(table, key))
    }
}

/// What the last word gave besides its number, if that is a size.
fn answer(size: i32) -> Option<Vec<u8>> {
    let mut out = vec![0; usize::try_from(size).ok()?];
    unsafe { raw::answer(out.as_mut_ptr()) };
    Some(out)
}
/// A topic by its number in this call.
#[derive(Clone, Copy)]
pub struct At(pub u32);
impl At {
    pub fn named(topic: &Topic) -> Self {
        let name = topic.name();
        Self(unsafe { raw::topic(name.as_ptr(), name.len()) })
    }
    pub fn has(self, Path(path): &Path) -> bool {
        unsafe { raw::has(self.0, path.as_ptr(), path.len()) != 0 }
    }
    /// A row as the rules have it. In the tree all are byte strings but amounts, which are whole numbers.
    pub fn get(self, table: Table, key: &[u8]) -> Rule<Option<Vec<u8>>> {
        let Path(path) = Path::row(table, key);
        let Some(value) = answer(unsafe { raw::get(self.0, path.as_ptr(), path.len()) }) else { return Ok(None) };
        if table == Table::Balances {
            return Ok(Some(value));
        }
        whole(&value, |r| r.bytes()).map(|row| Some(row.to_vec())).map_err(|_| Stop::Fault(Fault::State(table.name())))
    }
    fn set(self, table: Table, key: &[u8], row: Option<&[u8]>) {
        let (Path(path), value) = (Path::row(table, key), row.map(|row| value(table, row)));
        match value {
            Some(value) => unsafe { raw::set(self.0, path.as_ptr(), path.len(), value.as_ptr(), value.len()) },
            None => unsafe { raw::drop(self.0, path.as_ptr(), path.len()) },
        }
    }
    /// Takes away a table in which nothing is any more.
    fn tidy(self, table: Table) {
        let Path(path) = Path::table(table);
        if steps(unsafe { raw::list(self.0, path.as_ptr(), path.len(), 1, core::ptr::null(), 0) }).is_empty() {
            unsafe { raw::drop(self.0, path.as_ptr(), path.len()) }
        }
    }
    /// A row that only this entry can make, or more of an amount.
    fn put_in(self, table: Table, key: &[u8], row: &[u8]) {
        let (Path(path), value, put) = (Path::row(table, key), value(table, row), if table == Table::Balances { raw::add } else { raw::offer });
        unsafe { put(self.0, path.as_ptr(), path.len(), value.as_ptr(), value.len()) }
    }
}
/// So many steps, each behind its length.
fn steps(size: i32) -> Vec<Vec<u8>> {
    let all = answer(size).unwrap_or_default();
    let (mut list, mut steps) = (&all[..], Vec::new());
    while let Some((size, rest)) = list.split_first_chunk() {
        let (step, rest) = rest.split_at(u32::from_le_bytes(*size) as usize);
        steps.push(step.into());
        list = rest;
    }
    steps
}
/// The steps under which the topic of this call differs from what it was, `most` of them, those after `after` first.
pub fn differ(Path(path): &Path, most: u32, after: &[u8]) -> Vec<Vec<u8>> {
    steps(unsafe { raw::differ(path.as_ptr(), path.len(), most, after.as_ptr(), after.len()) })
}
/// All steps from a place.
pub fn list(topic: At, Path(path): &Path) -> Vec<Vec<u8>> {
    const PART: u32 = 1_000;
    let mut all: Vec<Vec<u8>> = Vec::new();
    loop {
        let after = all.last().cloned().unwrap_or_default();
        let some = steps(unsafe { raw::list(topic.0, path.as_ptr(), path.len(), PART, after.as_ptr(), after.len()) });
        let more = some.len() == PART as usize;
        all.extend(some);
        if !more {
            return all;
        }
    }
}

/// The topics of this call, by the numbers that the runner gave them.
#[derive(Default)]
pub struct Topics(RefCell<BTreeMap<Topic, At>>);
impl Topics {
    fn at(&self, topic: &Topic) -> At {
        *self.0.borrow_mut().entry(*topic).or_insert_with(|| At::named(topic))
    }
    pub fn soon(&self, (topic, table, key): &Key) {
        let (at, Path(path)) = (self.at(topic), Path::row(*table, key));
        unsafe { raw::soon(at.0, path.as_ptr(), path.len()) }
    }
    /// What an entry leaves behind.
    pub fn write(&self, Writes { emptied, rows, adds }: &Writes) {
        for (topic, table) in emptied {
            let (at, Path(path)) = (self.at(topic), Path::table(*table));
            unsafe { raw::drop(at.0, path.as_ptr(), path.len()) }
        }
        for ((topic, table, key), row) in rows {
            self.at(topic).set(*table, key, row.as_deref());
        }
        // The same rows are the same state, however they came: a table goes with its last row
        let less: BTreeSet<_> = rows.iter().filter(|((_, table, _), row)| row.is_none() && !table.is_row()).map(|((topic, table, _), _)| (*topic, *table)).collect();
        for (topic, table) in less {
            self.at(&topic).tidy(table);
        }
        for (topic, add) in adds.iter().flat_map(|(topic, all)| all.iter().map(move |add| (topic, add))) {
            match add {
                Add::Row(table, key, row) => self.at(topic).put_in(*table, key, row),
                Add::Money(asset, amount) => {
                    if let Some(row) = (ledger::state::Balance { amount: *amount }).row() {
                        self.at(topic).put_in(Table::Balances, asset, &row);
                    }
                }
            }
        }
    }
    /// Rows as somebody says. An amount can be written over only by one who looked at it.
    pub fn put(&self, rows: Vec<(Key, Option<Vec<u8>>)>) {
        for ((topic, table, key), row) in rows {
            let at = self.at(&topic);
            let _ = at.get(table, &key);
            at.set(table, &key, row.as_deref());
            if row.is_none() && !table.is_row() {
                at.tidy(table);
            }
        }
    }
    /// What a ledger begins with, where nothing is yet.
    pub fn begin(&self, rows: &BTreeMap<Key, Vec<u8>>) {
        for ((topic, table, key), row) in rows {
            self.at(topic).put_in(*table, key, row);
        }
    }
}
impl Tables for Topics {
    fn get(&self, (topic, table, key): &Key) -> Rule<Option<Vec<u8>>> {
        self.at(topic).get(*table, key)
    }
    fn size_of(&self, (topic, table, key): &Key) -> Rule<Option<usize>> {
        let (at, Path(path)) = (self.at(topic), Path::row(*table, key));
        Ok(usize::try_from(unsafe { raw::size(at.0, path.as_ptr(), path.len()) }).ok())
    }
}
/// Only says what will be asked for, and that nothing is there.
pub struct Soon<'a>(pub &'a Topics);
impl Tables for Soon<'_> {
    fn get(&self, key: &Key) -> Rule<Option<Vec<u8>>> {
        self.0.soon(key);
        Ok(None)
    }
}

/// Whom the rules ask beside the state.
pub struct Runner;
impl Host for Runner {
    fn verify(&self, by: &Id, message: &[u8], signature: &[u8]) -> Rule<bool> {
        Ok(unsafe { raw::signed(by.as_ptr(), message.as_ptr(), message.len(), signature.as_ptr(), signature.len()) != 0 })
    }
    fn ask(&self, program: &Program, question: &[u8]) -> Rule<Option<Vec<u8>>> {
        let (bytes, fuel) = (&program.bytes, u64::from(program.fuel) * UNIT);
        Ok(answer(unsafe { raw::ask(bytes.as_ptr(), bytes.len(), question.as_ptr(), question.len(), fuel) }))
    }
}
impl Judges for Runner {
    fn verdict(&self, module: &Id, question: &[u8]) -> Rule<Option<Vec<u8>>> {
        Ok(answer(unsafe { raw::verdict(module.as_ptr(), question.as_ptr(), question.len()) }))
    }
}
