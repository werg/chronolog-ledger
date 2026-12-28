//! Chronolog host words for the rules (`frozen/<id>` topics only).
use book::cbor::{encode, whole, write_bytes};
use book::ids::Id;
use book::paths::named_row_path;
use book::state::{Fault, Rule, Stop};
use rules::freezing::{topic_name, Frozen, FrozenState, FROZEN_ROW};
use rules::query::RulesTables;
use std::cell::RefCell;
use std::collections::BTreeMap;

mod raw {
    #[link(wasm_import_module = "state")]
    extern "C" {
        pub fn topic(name: *const u8, size: usize) -> u32;
        pub fn get(topic: u32, path: *const u8, size: usize) -> i32;
        pub fn soon(topic: u32, path: *const u8, size: usize);
        pub fn answer(to: *mut u8);
        pub fn has(topic: u32, path: *const u8, size: usize) -> u32;
        pub fn set(topic: u32, path: *const u8, size: usize, value: *const u8, value_size: usize);
        pub fn drop(topic: u32, path: *const u8, size: usize);
    }
}

fn frozen_path() -> Vec<u8> {
    let steps = named_row_path(FROZEN_ROW);
    let size = |n: usize| u32::try_from(n).expect("path short").to_le_bytes();
    let mut out = Vec::from(size(steps.len()));
    for step in steps {
        out.extend(size(step.len()));
        out.extend(step);
    }
    out
}

fn read_answer(size: i32) -> Option<Vec<u8>> {
    let mut out = vec![0u8; usize::try_from(size).ok()?];
    unsafe { raw::answer(out.as_mut_ptr()) };
    Some(out)
}

#[derive(Default)]
pub struct FrozenTopics(RefCell<BTreeMap<Id, u32>>);
impl FrozenTopics {
    fn at(&self, id: &Id) -> u32 {
        *self.0.borrow_mut().entry(*id).or_insert_with(|| {
            let name = topic_name(id);
            unsafe { raw::topic(name.as_ptr(), name.len()) }
        })
    }
    pub fn soon(&self, id: &Id) {
        let (t, p) = (self.at(id), frozen_path());
        unsafe { raw::soon(t, p.as_ptr(), p.len()) };
    }
    pub fn write(&self, updates: &[(Id, Option<Frozen>)]) {
        let p = frozen_path();
        for (id, row) in updates {
            let t = self.at(id);
            match row {
                Some(f) => {
                    let encoded = encode(f);
                    let mut val = Vec::with_capacity(encoded.len() + 5);
                    write_bytes(&mut val, &encoded);
                    unsafe { raw::set(t, p.as_ptr(), p.len(), val.as_ptr(), val.len()) };
                }
                None => unsafe { raw::drop(t, p.as_ptr(), p.len()) },
            }
        }
    }
}

impl FrozenState for FrozenTopics {
    fn is_frozen(&self, id: &Id) -> Rule<bool> {
        let (t, p) = (self.at(id), frozen_path());
        Ok(unsafe { raw::has(t, p.as_ptr(), p.len()) != 0 })
    }
}

impl RulesTables for FrozenTopics {
    fn frozen_row(&self, id: &Id) -> Rule<Option<Vec<u8>>> {
        let (t, p) = (self.at(id), frozen_path());
        let Some(val) = read_answer(unsafe { raw::get(t, p.as_ptr(), p.len()) }) else {
            return Ok(None);
        };
        whole(&val, |r| r.bytes())
            .map(|b| Some(b.to_vec()))
            .map_err(|_| Stop::Fault(Fault::State(FROZEN_ROW)))
    }
}

pub struct SoonFrozen<'a>(pub &'a FrozenTopics);
impl RulesTables for SoonFrozen<'_> {
    fn frozen_row(&self, id: &Id) -> Rule<Option<Vec<u8>>> {
        self.0.soon(id);
        Ok(None)
    }
}

pub fn current_frozen_row() -> Rule<Option<Vec<u8>>> {
    let p = frozen_path();
    let Some(val) = read_answer(unsafe { raw::get(0, p.as_ptr(), p.len()) }) else {
        return Ok(None);
    };
    whole(&val, |r| r.bytes())
        .map(|b| Some(b.to_vec()))
        .map_err(|_| Stop::Fault(Fault::State(FROZEN_ROW)))
}
