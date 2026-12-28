//! The money book's state (Spec 05 §1): topics below `book`, each with tables, and their rows read one at a time.
//!
//! Contracts own their own topics (`book/state/<id>`); rules own theirs (`frozen/<id>`). The book owns only:
//! `account/<id>`, `asset/<id>`, `row/<id>`, `supply/<id>`, and reads cross-contract state from `state/<id>`.
use crate::cbor::{decode, encode, whole, write_whole, Cbor};
use crate::ids::{hex, unhex, Amount, Id};
use crate::rows::Lying;
use crate::types::{Definition, Mark, Marked, SupplyRecord};
use alloc::{borrow::Cow, collections::{BTreeMap, BTreeSet}, rc::Rc, string::String, vec::Vec};

/// Why a transition is refused, as everyone who runs it says it.
pub type Code = Cow<'static, str>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stop {
    /// Refused by the book or a contract.
    Refused(Code),
    /// Nothing was decided (host or corrupt state fault).
    Fault(Fault),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fault {
    State(&'static str),
    Memory,
}
pub type Rule<T> = Result<T, Stop>;
pub fn refuse<T>(code: &'static str) -> Rule<T> {
    Err(Stop::Refused(code.into()))
}
pub fn require(condition: bool, code: &'static str) -> Rule<()> {
    if condition { Ok(()) } else { refuse(code) }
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

/// Topics below `book` (Spec 05 §1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Topic {
    /// Balances and `once` marks of a person or contract.
    Account(Id),
    /// Immutable asset definition.
    Asset(Id),
    /// A laid row with its terms; gone once empty.
    Row(Id),
    /// What an account's program keeps (`book/state/<id>`): the book only reads it, for another account's `reads`.
    State(Id),
    /// Circulating / minted / burned supply and unit marks of an asset.
    Supply(Id),
}

/// The name in its log's tree of what the program at `place` calls `name`.
pub fn name_in(place: &str, name: &str) -> String {
    if place == "/" { name.into() } else { [place, "/", name].concat() }
}
/// Strip `place` prefix from a log topic name.
pub fn name_below<'a>(place: &str, name: &'a str) -> Option<&'a str> {
    if place == "/" { Some(name) } else { name.strip_prefix(place)?.strip_prefix('/') }
}

impl Topic {
    /// In the order of their names, as the order of the variants is: a list of topics that is sorted is sorted by name.
    const KINDS: [(&'static str, fn(Id) -> Self); 5] = [
        ("account/", Self::Account),
        ("asset/", Self::Asset),
        ("row/", Self::Row),
        ("state/", Self::State),
        ("supply/", Self::Supply),
    ];
    pub fn id(&self) -> &Id {
        let (Self::Account(id) | Self::Asset(id) | Self::Row(id) | Self::State(id) | Self::Supply(id)) = self;
        id
    }
    pub fn name(&self) -> String {
        let (kind, id) = match self {
            Self::Account(id) => (0, id),
            Self::Asset(id) => (1, id),
            Self::Row(id) => (2, id),
            Self::State(id) => (3, id),
            Self::Supply(id) => (4, id),
        };
        [Self::KINDS[kind].0, &hex(id)].concat()
    }
    pub fn read(name: &str) -> Option<Self> {
        let (kind, of) = Self::KINDS.iter().find(|(kind, _)| name.starts_with(kind))?;
        Some(of(unhex(&name[kind.len()..])?))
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
            pub fn read(name: &str) -> Option<Self> {
                match name { $($text => Some(Self::$name),)* _ => None }
            }
        }
    };
}
tables! {
    /// Of an account, by asset: amounts, which others may add to without looking.
    Balances = "balances",
    /// Of an asset, its one row.
    Definitions = "definitions",
    /// Of an account or a supply: permanent marks (`Mark`).
    Marks = "marks",
    /// Periodic marks for even / odd `ONCE_PERIOD` buckets.
    MarksEven = "marks/even",
    MarksOdd = "marks/odd",
    /// A row that was laid, its topic's one row.
    Rows = "rows",
    /// Of a supply, its one row.
    Supply = "supply",
    /// All that a contract keeps in its topic `state/<id>`: a row's key is its whole path there, and the name of the table is only how others call it.
    State = "state",
}
impl Table {
    /// Whether it is the single unnamed row of its topic.
    pub fn is_row(self) -> bool {
        matches!(self, Self::Definitions | Self::Rows | Self::Supply)
    }
    /// Whether its rows are raw bytes rather than CBOR records.
    pub fn has_bytes(self) -> bool {
        matches!(self, Self::State)
    }
}
pub type Key = (Topic, Table, Vec<u8>);

pub trait Tables {
    fn get(&self, key: &Key) -> Rule<Option<Vec<u8>>>;
    fn size_of(&self, key: &Key) -> Rule<Option<usize>> {
        Ok(self.get(key)?.map(|row| row.len()))
    }
}
/// Rows held in memory (used by tests and the Lean/Rust comparison oracle).
pub type Rows = BTreeMap<Key, Vec<u8>>;
impl Tables for Rows {
    fn get(&self, key: &Key) -> Rule<Option<Vec<u8>>> {
        Ok(BTreeMap::get(self, key).cloned())
    }
}

/// What enters a topic that nothing was read of. Order-independent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Add {
    Row(Table, Vec<u8>, Vec<u8>),
    Money(Id, Amount),
}
/// What the money book writes on settlement.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Writes {
    pub emptied: BTreeSet<(Topic, Table)>,
    pub rows: BTreeMap<Key, Option<Vec<u8>>>,
    pub adds: BTreeMap<Topic, Vec<Add>>,
}
impl Writes {
    pub fn put(&mut self, topic: Topic, table: Table, key: &[u8], row: &impl Cbor) {
        self.rows.insert((topic, table, key.to_vec()), Some(encode(row)));
    }
    pub fn mark(&mut self, state: &State, topic: Topic, mark: &Mark, row: &Marked) -> Rule<()> {
        let (table, period) = mark.table();
        if let Some(period) = period {
            if state.read(topic, table, &[])? != Some(period) {
                self.emptied.insert((topic, table));
            }
            self.put(topic, table, &[], &period);
        }
        self.put(topic, table, &mark.key(), row);
        Ok(())
    }
    pub fn topics(&self) -> impl Iterator<Item = &Topic> {
        self.emptied.iter().map(|(topic, _)| topic).chain(self.rows.keys().map(|(topic, ..)| topic)).chain(self.adds.keys())
    }
}

/// What an account has of one asset: a whole number in CBOR. None if 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Balance {
    pub amount: Amount,
}
impl Balance {
    pub fn read(row: Option<&[u8]>) -> Rule<Self> {
        let Some(row) = row else { return Ok(Self { amount: Amount::ZERO }) };
        let amount = whole(row, |r| r.whole()).ok().filter(|n| *n > 0);
        amount.map(|n| Self { amount: Amount::from_u128(n) }).ok_or(Stop::Fault(Fault::State("balances")))
    }
    pub fn row(&self) -> Option<Vec<u8>> {
        (self.amount > Amount::ZERO).then(|| {
            let mut row = Vec::new();
            write_whole(&mut row, self.amount.low());
            row
        })
    }
}

/// Whom the money book asks beside the state: ML-DSA-65 signature verification alone.
/// The contracts it asks Chronolog's runner calls.
pub trait Host {
    fn verify(&self, by: &Id, message: &[u8], signature: &[u8]) -> Rule<bool>;
}

/// Read-only view of the money book's state.
#[derive(Clone, Copy)]
pub struct State<'a> {
    pub log_id: &'a Id,
    pub domain_id: &'a str,
    pub tables: &'a dyn Tables,
}
impl State<'_> {
    pub fn read<T: Cbor>(&self, topic: Topic, table: Table, key: &[u8]) -> Rule<Option<T>> {
        let row = self.tables.get(&(topic, table, key.to_vec()))?;
        row.map(|b| decode(&b).map_err(|_| Stop::Fault(Fault::State(table.name())))).transpose()
    }
    pub fn has(&self, topic: Topic, table: Table, key: &[u8]) -> Rule<bool> {
        Ok(self.tables.size_of(&(topic, table, key.to_vec()))?.is_some())
    }
    pub fn marked(&self, topic: Topic, mark: &Mark) -> Rule<Option<Marked>> {
        let (table, period) = mark.table();
        if period.is_some() && self.read(topic, table, &[])? != period {
            return Ok(None);
        }
        self.read(topic, table, &mark.key())
    }
    pub fn balance(&self, owner: &Id, asset: &Id) -> Rule<Balance> {
        Balance::read(self.tables.get(&(Topic::Account(*owner), Table::Balances, asset.to_vec()))?.as_deref())
    }
    pub fn row(&self, id: &Id) -> Rule<Option<Lying>> {
        self.read(Topic::Row(*id), Table::Rows, &[])
    }
    pub fn definition(&self, asset: &Id) -> Rule<Option<Definition>> {
        self.read(Topic::Asset(*asset), Table::Definitions, &[])
    }
    pub fn supply(&self, asset: &Id) -> Rule<Option<SupplyRecord>> {
        self.read(Topic::Supply(*asset), Table::Supply, &[])
    }
    /// Another account's row: a raw key stored directly in `state/<id>`'s topic tree.
    pub fn state_row_of(&self, id: &Id, key: &[u8]) -> Rule<Option<Rc<[u8]>>> {
        Ok(self.tables.get(&(Topic::State(*id), Table::State, key.to_vec()))?.map(Rc::from))
    }
}
