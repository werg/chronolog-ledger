//! Chronolog host words for the money book (no `ask`, no `verdict`).
use book::cbor::whole;
use book::ids::Id;
use book::paths::{row_path, table_step, value};
use book::state::{Add, Balance, Fault, Host, Key, Rule, Stop, Table, Tables, Topic, Writes};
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
    }
}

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

fn answer(size: i32) -> Option<Vec<u8>> {
    let mut out = vec![0; usize::try_from(size).ok()?];
    unsafe { raw::answer(out.as_mut_ptr()) };
    Some(out)
}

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
    pub fn get(self, table: Table, key: &[u8]) -> Rule<Option<Vec<u8>>> {
        let Path(path) = Path::row(table, key);
        let Some(value) = answer(unsafe { raw::get(self.0, path.as_ptr(), path.len()) }) else {
            return Ok(None);
        };
        if table == Table::Balances {
            return Ok(Some(value));
        }
        whole(&value, |r| r.bytes())
            .map(|row| Some(row.to_vec()))
            .map_err(|_| Stop::Fault(Fault::State(table.name())))
    }
    fn set(self, table: Table, key: &[u8], row: Option<&[u8]>) {
        let (Path(path), value) = (Path::row(table, key), row.map(|row| value(table, row)));
        match value {
            Some(value) => unsafe { raw::set(self.0, path.as_ptr(), path.len(), value.as_ptr(), value.len()) },
            None => unsafe { raw::drop(self.0, path.as_ptr(), path.len()) },
        }
    }
    fn tidy(self, table: Table) {
        let Path(path) = Path::table(table);
        if steps(unsafe { raw::list(self.0, path.as_ptr(), path.len(), 1, core::ptr::null(), 0) }).is_empty() {
            unsafe { raw::drop(self.0, path.as_ptr(), path.len()) }
        }
    }
    fn put_in(self, table: Table, key: &[u8], row: &[u8]) {
        let (Path(path), value, put) = (
            Path::row(table, key),
            value(table, row),
            if table == Table::Balances { raw::add } else { raw::offer },
        );
        unsafe { put(self.0, path.as_ptr(), path.len(), value.as_ptr(), value.len()) }
    }
}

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

pub fn differ(Path(path): &Path, most: u32, after: &[u8]) -> Vec<Vec<u8>> {
    steps(unsafe { raw::differ(path.as_ptr(), path.len(), most, after.as_ptr(), after.len()) })
}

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
    pub fn write(&self, Writes { emptied, rows, adds }: &Writes) {
        for (topic, table) in emptied {
            let (at, Path(path)) = (self.at(topic), Path::table(*table));
            unsafe { raw::drop(at.0, path.as_ptr(), path.len()) }
        }
        for ((topic, table, key), row) in rows {
            self.at(topic).set(*table, key, row.as_deref());
        }
        let less: BTreeSet<_> = rows
            .iter()
            .filter(|((_, table, _), row)| row.is_none() && !table.is_row())
            .map(|((topic, table, _), _)| (*topic, *table))
            .collect();
        for (topic, table) in less {
            self.at(&topic).tidy(table);
        }
        for (topic, add) in adds.iter().flat_map(|(topic, all)| all.iter().map(move |add| (topic, add))) {
            match add {
                Add::Row(table, key, row) => self.at(topic).put_in(*table, key, row),
                Add::Money(asset, amount) => {
                    if let Some(row) = (Balance { amount: *amount }).row() {
                        self.at(topic).put_in(Table::Balances, asset, &row);
                    }
                }
            }
        }
    }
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

pub struct Soon<'a>(pub &'a Topics);
impl Tables for Soon<'_> {
    fn get(&self, key: &Key) -> Rule<Option<Vec<u8>>> {
        self.0.soon(key);
        Ok(None)
    }
}

pub struct Runner;
impl Host for Runner {
    fn verify(&self, by: &Id, message: &[u8], signature: &[u8]) -> Rule<bool> {
        Ok(unsafe { raw::signed(by.as_ptr(), message.as_ptr(), message.len(), signature.as_ptr(), signature.len()) != 0 })
    }
}
