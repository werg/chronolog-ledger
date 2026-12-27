//! The ledger's state, as the rules see it: topics, each with tables, and their rows read one at a time (Spec 05 §1).
//!
//! The rules never write. An accepted transition gives back what is to be written, and whoever ran it
//! puts that in the state.
use crate::cbor::{decode, encode, whole, write_whole, Cbor};
use crate::ids::{hex, unhex, Amount, Id};
use crate::rows::Lying;
use crate::types::{Definition, Mark, Marked, SupplyRecord};
use alloc::{borrow::Cow, collections::{BTreeMap, BTreeSet}, rc::Rc, string::String, vec::Vec};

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
    Memory,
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

/// What belongs together, with a root of its own: whatever names other topics can go on beside it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Topic {
    /// All that one person has, or one thing, by the principal that is paid.
    Account(Id),
    /// Whether a module has been admitted under a law bundle by `L + 1` checker claims (Spec 17 §5-6).
    Admitted(Id),
    /// What an asset is. It never changes.
    Asset(Id),
    /// Whether somebody is frozen in an asset (`ids::frozen_id`).
    Frozen(Id),
    Program(Id),
    /// So much of something that belongs to somebody, and under which terms it may leave them.
    Row(Id),
    /// How much of an asset there is.
    Supply(Id),
}
/// The name in its log's tree of what the program of a ledger that stands at `place` calls `name`.
pub fn name_in(place: &str, name: &str) -> String {
    if place == "/" { name.into() } else { [place, "/", name].concat() }
}
/// What the program of a ledger that stands at `place` calls the topic `name` of its log's tree: the program knows nothing of what its log puts before that. None if it is not below there.
pub fn name_below<'a>(place: &str, name: &'a str) -> Option<&'a str> {
    if place == "/" { Some(name) } else { name.strip_prefix(place)?.strip_prefix('/') }
}

impl Topic {
    /// In the order of the names.
    const KINDS: [(&'static str, fn(Id) -> Self); 7] = [
        ("account/", Self::Account),
        ("admitted/", Self::Admitted),
        ("asset/", Self::Asset),
        ("frozen/", Self::Frozen),
        ("program/", Self::Program),
        ("row/", Self::Row),
        ("supply/", Self::Supply),
    ];
    pub fn id(&self) -> &Id {
        let (Self::Account(id) | Self::Admitted(id) | Self::Asset(id) | Self::Frozen(id) | Self::Program(id) | Self::Row(id) | Self::Supply(id)) = self;
        id
    }
    pub fn name(&self) -> String {
        let (kind, id) = match self {
            Self::Account(id) => (0, id),
            Self::Admitted(id) => (1, id),
            Self::Asset(id) => (2, id),
            Self::Frozen(id) => (3, id),
            Self::Program(id) => (4, id),
            Self::Row(id) => (5, id),
            Self::Supply(id) => (6, id),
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
    /// Of an account or a supply: what has happened there and cannot happen again (`Mark`).
    Marks = "marks",
    /// The same for what could be tried only until a time in an even period, or in an odd one.
    MarksEven = "marks/even",
    MarksOdd = "marks/odd",
    /// The bytes of a program, its topic's one row.
    Programs = "programs",
    /// A row that was laid, its topic's one row.
    Rows = "rows",
    /// Of a thing: what its program has written, by the program's own keys, and with no key at all which program that is.
    State = "state",
    /// Of a supply, its one row.
    Supply = "supply",
    /// Of an `admitted/<hash>` topic: the permanent admission record (`&[]`) and per-checker commitments (`[1, ..checker]`).
    Admitted = "admitted",
    /// Whether an account is frozen in an asset: its one row, and none if it isn't (`freezing::Frozen`).
    Frozen = "frozen",
}
impl Table {
    /// Whether it is the one row of its topic, which has no key.
    pub fn is_row(self) -> bool {
        matches!(self, Self::Definitions | Self::Programs | Self::Rows | Self::Supply | Self::Frozen)
    }
    /// Whether its rows are bytes, and no CBOR.
    pub fn has_bytes(self) -> bool {
        matches!(self, Self::Programs | Self::State)
    }
}
pub type Key = (Topic, Table, Vec<u8>);

pub trait Tables {
    fn get(&self, key: &Key) -> Rule<Option<Vec<u8>>>;
    /// How long the row is, without reading more of it than that takes.
    fn size_of(&self, key: &Key) -> Rule<Option<usize>> {
        Ok(self.get(key)?.map(|row| row.len()))
    }
}
/// Rows held in memory.
pub type Rows = BTreeMap<Key, Vec<u8>>;
impl Tables for Rows {
    fn get(&self, key: &Key) -> Rule<Option<Vec<u8>>> {
        Ok(BTreeMap::get(self, key).cloned())
    }
}

/// What enters a topic that nothing was read of. In whatever order these come, the state is the same.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Add {
    /// A row that only this transaction can make.
    Row(Table, Vec<u8>, Vec<u8>),
    Money(Id, Amount),
}
/// What a transition leaves behind.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Writes {
    /// Tables that are emptied before the rows are written.
    pub emptied: BTreeSet<(Topic, Table)>,
    /// Rows to write, or to delete where there is none.
    pub rows: BTreeMap<Key, Option<Vec<u8>>>,
    pub adds: BTreeMap<Topic, Vec<Add>>,
}
impl Writes {
    pub fn put(&mut self, topic: Topic, table: Table, key: &[u8], row: &impl Cbor) {
        self.rows.insert((topic, table, key.to_vec()), Some(encode(row)));
    }
    /// Leaves a mark. Those of a period that is over go with the first one of the next in their place.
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
    /// The topics of all of it.
    pub fn topics(&self) -> impl Iterator<Item = &Topic> {
        self.emptied.iter().map(|(topic, _)| topic).chain(self.rows.keys().map(|(topic, ..)| topic)).chain(self.adds.keys())
    }
}
/// What an account has of one asset: a whole number in CBOR. None if there is nothing.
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

/// A row of a thing's state: whose, and under which key.
pub type StateAt = (Id, Rc<[u8]>);

/// The program of a thing, with its bytes from the state or the transaction, and the most work it may take, in fuel.
pub struct Program {
    pub id: Id,
    pub bytes: Rc<[u8]>,
    pub fuel: u32,
}
/// Whom the book asks beside the state.
pub trait Host {
    /// ML-DSA-65.
    fn verify(&self, by: &Id, message: &[u8], signature: &[u8]) -> Rule<bool>;
    /// What this program says to a question, in a fresh instance that nobody answers anything; none if it says nothing.
    fn ask(&self, program: &Program, question: &[u8]) -> Rule<Option<Vec<u8>>>;
}

/// The state of one ledger.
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
    /// Whether something has happened there. Marks of another period are all over: none of what they are for can be tried any more.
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
    /// The program of a thing, and its optional `laws` hash if law-governed (`32` or `64` bytes under key `&[]`).
    pub fn thing_meta(&self, id: &Id) -> Rule<Option<(Id, Option<Id>)>> {
        let Some(row) = self.said(id, &[])? else { return Ok(None) };
        match row.len() {
            32 => Ok(Some((row[..32].try_into().map_err(|_| Stop::Fault(Fault::State("state")))?, None))),
            64 => Ok(Some((
                row[..32].try_into().map_err(|_| Stop::Fault(Fault::State("state")))?,
                Some(row[32..64].try_into().map_err(|_| Stop::Fault(Fault::State("state")))?),
            ))),
            _ => Err(Stop::Fault(Fault::State("state"))),
        }
    }
    /// The program of a thing, if there is one.
    pub fn thing(&self, id: &Id) -> Rule<Option<Id>> {
        Ok(self.thing_meta(id)?.map(|(program, _)| program))
    }
    /// What stands in a thing's state under a key.
    pub fn said(&self, id: &Id, key: &[u8]) -> Rule<Option<Rc<[u8]>>> {
        Ok(self.tables.get(&(Topic::Account(*id), Table::State, key.to_vec()))?.map(Rc::from))
    }
    /// A program's bytes, which are its row as they are.
    pub fn program(&self, id: &Id) -> Rule<Option<Rc<[u8]>>> {
        Ok(self.tables.get(&(Topic::Program(*id), Table::Programs, Vec::new()))?.map(Rc::from))
    }
}
