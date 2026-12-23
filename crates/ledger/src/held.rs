//! The topics of one call, each with its tree, and what is kept of others for the next one.
use crate::cbor::{decode, encode, ensure, Malformed, Read};
use crate::ids::{prefixed, Amount, Id};
use crate::record;
use crate::state::{added, Add, Fault, Key, Rule, Stop, Table, Tables, Topic, Writes};
use crate::tree::{Place, StateKeys, Tree};
use alloc::{collections::{BTreeMap, BTreeSet}, rc::Rc, vec::Vec};
use chronolog_tree::EditKeys;

/// A topic as the host gives it.
pub struct Given {
    pub topic: Topic,
    pub root: Option<Id>,
    pub keys: Option<StateKeys>,
    /// Only added to, and nobody looks what is there.
    pub unseen: bool,
}

#[derive(Default)]
pub struct Topics {
    trees: BTreeMap<Topic, (Option<StateKeys>, Tree)>,
    /// Those that this call may look at.
    open: BTreeSet<Topic>,
}
impl Topics {
    /// Those that are shown to a judge.
    pub fn shown(trees: Vec<(Topic, Tree)>) -> Self {
        Self { open: trees.iter().map(|(topic, _)| *topic).collect(), trees: trees.into_iter().map(|(topic, tree)| (topic, (None, tree))).collect() }
    }
    /// Goes to these states, with what is here of them if the keys are the same.
    pub fn go(&mut self, given: &[Given]) -> Rule<()> {
        self.open.clear();
        for g in given.iter().filter(|g| !g.unseen) {
            match self.trees.get_mut(&g.topic) {
                Some((keys, tree)) if *keys == g.keys => tree.go(g.root.as_ref())?,
                _ => {
                    self.trees.insert(g.topic, (g.keys.clone(), Tree::open(g.root.as_ref(), g.keys.as_ref())?));
                }
            }
            self.open.insert(g.topic);
        }
        Ok(())
    }
    pub fn size(&self) -> usize {
        self.trees.values().map(|(_, tree)| tree.size()).sum()
    }
    pub fn sees(&self, topic: &Topic) -> bool {
        self.open.contains(topic)
    }
    pub fn tree(&self, topic: &Topic) -> Rule<&Tree> {
        self.trees.get(topic).filter(|_| self.sees(topic)).map(|(_, tree)| tree).ok_or_else(|| absent(topic))
    }
    pub fn tree_mut(&mut self, topic: &Topic) -> Rule<&mut Tree> {
        if !self.sees(topic) {
            return Err(absent(topic));
        }
        self.trees.get_mut(topic).map(|(_, tree)| tree).ok_or_else(|| absent(topic))
    }
    /// What one transaction leaves. To a topic that nobody looks at here nothing is added: whoever does gets the adds.
    pub fn write(&mut self, writes: Writes) -> Rule<()> {
        let mut rows: BTreeMap<Topic, Vec<(Place, Option<Vec<u8>>)>> = BTreeMap::new();
        for ((topic, table, key), row) in writes.rows {
            rows.entry(topic).or_default().push(((table, key), row));
        }
        for (topic, adds) in writes.adds.iter().filter(|(topic, _)| self.sees(topic)) {
            rows.entry(*topic).or_default().extend(added(self, topic, adds)?.into_iter().map(|((_, table, key), row)| ((table, key), row)));
        }
        // First whatever may lack a part, so that all of it is written or nothing
        let mut all = Vec::with_capacity(rows.len());
        for (topic, rows) in rows {
            let emptied: BTreeSet<_> = writes.emptied.iter().filter(|(of, _)| *of == topic).map(|(_, table)| *table).collect();
            let changed = within(&topic, self.tree(&topic)?.changed(&emptied, rows))?;
            all.push((topic, emptied, changed));
        }
        for (topic, emptied, changed) in all {
            self.tree_mut(&topic)?.write(emptied, changed);
        }
        Ok(())
    }
}
/// What came of something in a topic, with the topic if part of it is missing.
pub fn within<T>(topic: &Topic, x: Rule<T>) -> Rule<T> {
    x.map_err(|stop| match stop {
        Stop::Fault(Fault::Missing(_, digest)) => Stop::Fault(Fault::Missing(Some(*topic), digest)),
        stop => stop,
    })
}
fn absent(topic: &Topic) -> Stop {
    Stop::Fault(Fault::Topic(topic.name()))
}
impl Tables for Topics {
    fn get(&self, (topic, table, key): &Key) -> Rule<Option<Vec<u8>>> {
        within(topic, self.tree(topic)?.get(*table, key))
    }
    fn size_of(&self, (topic, table, key): &Key) -> Rule<Option<usize>> {
        within(topic, self.tree(topic)?.size_of(*table, key))
    }
}

record! { Rowed { key: Rc<[u8]> = "key", row: Rc<[u8]> = "row", table: u32 = "table", } }
record! { Paid { asset: Id = "asset", amount: Amount = "amount", } }
/// An add as the host carries it from the call that made it to the one that adds it.
pub fn write_add(add: &Add) -> Vec<u8> {
    match add {
        Add::Row(table, key, row) => encode(&Rowed { key: key[..].into(), row: row[..].into(), table: u32::from(table.tag()) }),
        Add::Money(asset, amount) => encode(&Paid { asset: *asset, amount: *amount }),
    }
}
pub fn read_add(bytes: &[u8]) -> Read<Add> {
    if let Ok(Paid { asset, amount }) = decode(bytes) {
        ensure(amount.is_u128())?;
        return Ok(Add::Money(asset, amount));
    }
    let Rowed { key, row, table } = decode(bytes)?;
    let table = u8::try_from(table).ok().and_then(Table::of).ok_or(Malformed)?;
    Ok(Add::Row(table, key.to_vec(), row.to_vec()))
}

/// The keys that one step needs, each with the place of its topic among those the step names.
#[derive(Default)]
pub struct StepKeys(pub Vec<(u32, EditKeys)>);
impl StepKeys {
    pub fn bytes(&self) -> Vec<u8> {
        encode(&self.0.iter().map(|(at, keys)| KeysOf { at: *at, keys: keys.bytes().into() }).collect::<Vec<_>>())
    }
    pub fn read(bytes: &[u8]) -> Read<Self> {
        let all: Vec<KeysOf> = decode(bytes)?;
        ensure(all.windows(2).all(|w| w[0].at < w[1].at))?;
        all.iter().map(|k| Ok((k.at, EditKeys::read(&k.keys).map_err(|_| Malformed)?))).collect::<Read<_>>().map(Self)
    }
    pub fn of(&self, at: usize) -> Option<&EditKeys> {
        self.0.iter().find(|(n, _)| *n as usize == at).map(|(_, keys)| keys)
    }
}
record! { KeysOf { at: u32 = "at", keys: Rc<[u8]> = "keys", } }
/// What the signer of a step commits to of them.
pub fn keys_hash(bytes: &[u8]) -> Id {
    prefixed("chronolog-ledger/edit-keys/v1", bytes)
}
