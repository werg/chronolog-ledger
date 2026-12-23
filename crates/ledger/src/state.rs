//! The ledger's tables, as the rules see them: rows by table and key, read one at a time.
//!
//! The rules never write. An accepted transition gives back what is to be written, and whoever ran it
//! puts that in the tables.
use crate::cbor::{decode, encode, Cbor};
use crate::ids::Id;
use crate::types::{
    AccountRecord, ConsumedMarker, GrantRecord, ObjectRef, Receipt, ResourceDescriptor, SupplyRecord, VersionedObject,
};
use alloc::{borrow::Cow, collections::BTreeMap, rc::Rc, vec::Vec};

/// Why a transition is refused, as everyone who runs it says it.
pub type Code = Cow<'static, str>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stop {
    /// The rules refuse the transition.
    Refused(Code),
    /// Nothing was decided.
    Fault(Fault),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fault {
    /// Tables no kernel wrote: a fault on a replica's own, and no evidence when a witness brings them.
    State(&'static str),
    /// Part of the tables that is not at hand.
    Missing(Id),
}
pub type Rule<T> = Result<T, Stop>;
pub fn refuse<T>(code: &'static str) -> Rule<T> {
    Err(Stop::Refused(code.into()))
}
pub fn require(condition: bool, code: &'static str) -> Rule<()> {
    if condition {
        Ok(())
    } else {
        refuse(code)
    }
}
pub trait OrRefuse<T> {
    fn or_refuse(self, code: &'static str) -> Rule<T>;
}
impl<T> OrRefuse<T> for Option<T> {
    fn or_refuse(self, code: &'static str) -> Rule<T> {
        self.ok_or(Stop::Refused(code.into()))
    }
}
impl<T, E> OrRefuse<T> for Result<T, E> {
    fn or_refuse(self, code: &'static str) -> Rule<T> {
        self.map_err(|_| Stop::Refused(code.into()))
    }
}

macro_rules! tables {
    ($($(#[$doc:meta])* $name:ident = $text:literal,)*) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
        pub enum Table { $($(#[$doc])* $name,)* }
        impl Table {
            pub const ALL: &'static [Self] = &[$(Self::$name),*];
            pub fn name(self) -> &'static str {
                match self { $(Self::$name => $text,)* }
            }
        }
    };
}
tables! {
    /// By principal, then resource.
    Accounts = "accounts",
    Consumed = "consumed",
    Definitions = "definitions",
    /// What is left of every capability ever issued.
    Grants = "grants",
    /// What this ledger has acted on of others, by who acted and import.
    Imports = "imports",
    /// The effects accepted transitions wrote, by Chronolog effect id.
    Intentions = "intentions",
    Objects = "objects",
    /// The predicates this ledger may run, by reference.
    Programs = "programs",
    /// By plan.
    Receipts = "receipts",
    Requests = "requests",
    Supply = "supply",
    /// Every unit ever minted, by resource, then unit.
    Units = "units",
}
pub type Key = (Table, Vec<u8>);
/// Rows to write, or to delete where there is none.
pub type Writes = BTreeMap<Key, Option<Vec<u8>>>;

pub trait Tables {
    fn get(&self, table: Table, key: &[u8]) -> Rule<Option<Vec<u8>>>;
}
/// Rows held in memory.
pub type Rows = BTreeMap<Key, Vec<u8>>;
impl Tables for Rows {
    fn get(&self, table: Table, key: &[u8]) -> Rule<Option<Vec<u8>>> {
        Ok(BTreeMap::get(self, &(table, key.to_vec())).cloned())
    }
}
pub fn apply(rows: &mut Rows, writes: Writes) {
    for (key, row) in writes {
        match row {
            Some(row) => rows.insert(key, row),
            None => rows.remove(&key),
        };
    }
}
pub fn put(rows: &mut Writes, table: Table, key: &[u8], row: &impl Cbor) {
    rows.insert((table, key.to_vec()), Some(encode(row)));
}

/// What the rules ask of whoever runs them.
pub trait Host {
    /// ML-DSA-65 over a 32-byte digest.
    fn verify(&self, key: &[u8], message: &Id, signature: &[u8]) -> bool;
    /// Whether `proof` shows that in tables with this root the row is `value`, or that there is none.
    fn proves(&self, root: &Id, row: &Key, value: Option<&[u8]>, proof: &[u8]) -> bool;
}

/// Two ids in one key.
pub fn pair(a: &Id, b: &Id) -> Vec<u8> {
    [*a, *b].concat()
}
/// The key a consumed version of an object is known by.
pub fn ref_key(r: &ObjectRef) -> Vec<u8> {
    let mut out = Vec::with_capacity(44);
    crate::cbor::head(&mut out, 4, 2);
    r.object_id.write(&mut out);
    r.version.write(&mut out);
    out
}

/// The tables of one ledger.
#[derive(Clone, Copy)]
pub struct State<'a> {
    pub log_id: &'a Id,
    pub domain_id: &'a str,
    pub tables: &'a dyn Tables,
}
impl State<'_> {
    fn read<T: Cbor>(&self, table: Table, key: &[u8]) -> Rule<Option<T>> {
        let row = self.tables.get(table, key)?;
        row.map(|b| decode(&b).map_err(|_| Stop::Fault(Fault::State(table.name())))).transpose()
    }
    pub fn has(&self, table: Table, key: &[u8]) -> Rule<bool> {
        Ok(self.tables.get(table, key)?.is_some())
    }
    pub fn object(&self, id: &Id) -> Rule<Option<VersionedObject>> {
        self.read(Table::Objects, id)
    }
    pub fn consumed(&self, r: &ObjectRef) -> Rule<Option<ConsumedMarker>> {
        self.read(Table::Consumed, &ref_key(r))
    }
    pub fn balance(&self, principal: &Id, resource: &Id) -> Rule<Option<AccountRecord>> {
        self.read(Table::Accounts, &pair(principal, resource))
    }
    pub fn definition(&self, id: &Id) -> Rule<Option<ResourceDescriptor>> {
        self.read(Table::Definitions, id)
    }
    pub fn supply(&self, id: &Id) -> Rule<Option<SupplyRecord>> {
        self.read(Table::Supply, id)
    }
    pub fn grant(&self, id: &Id) -> Rule<Option<GrantRecord>> {
        self.read(Table::Grants, id)
    }
    pub fn receipt(&self, plan: &Id) -> Rule<Option<Receipt>> {
        self.read(Table::Receipts, plan)
    }
    /// A program's canonical bytes.
    pub fn program(&self, id: &Id) -> Rule<Option<Rc<[u8]>>> {
        self.read(Table::Programs, id)
    }
}
