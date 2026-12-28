//! What a money book starts from: assets, initial account balances, and contracts to begin below `book` (Spec 05 §4).
//!
//! No `programs` list lives in genesis: contract WASM modules are declared content in Chronolog.
//! Each genesis thing becomes a `BeginThing` returned in `done.begins` so Chronolog initializes `book/thing/<id>`
//! with its program, config, notice, and genesis state via the contract's own `start`.
use crate::ask::{MAX_KEY_BYTES, MAX_VALUE_BYTES};
use crate::cbor::{decode, encode, ensure, head, whole, write_text, Canonical, Cbor, Malformed, Read, Reader, MAX_DEPTH};
use crate::ids::{genesis_id, thing_id, Amount, DomainId, Id};
use crate::record;
use crate::state::{require, Balance, Fault, OrRefuse, Rows, Rule, State, Stop, Table, Topic};
use crate::supply::{self, check_descriptor, Definitions, Supply, NO_SUPPLY};
use crate::types::{BookConfig, Definition, Mark, Marked, MintedBy, ResourceKind};
use alloc::{rc::Rc, string::String, vec::Vec};

/// A value inside a genesis record, kept as canonical CBOR bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Value(pub Canonical);
impl Cbor for Value {
    fn read(r: &mut Reader) -> Read<Self> {
        Canonical::new(r.any()?.into()).map(Self)
    }
    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.0);
    }
}

/// Where a ledger is, as the host says it.
#[derive(Clone, Debug)]
pub struct Place {
    pub log_id: Id,
    pub domain_id: DomainId,
    /// The principal whose key made the log.
    pub creator: Id,
}

record! {
    /// Initial balance of an asset, or one unit of a collection.
    GenesisAccount { unit: Option<Id> = "unit", owner: Id = "owner", amount: Amount = "amount", resource_id: Id = "resourceId", }
}
record! {
    /// Initial key/value row for a genesis contract.
    StateRow { key: Rc<[u8]> = "key", value: Value = "value", }
}
record! {
    /// Initial contract state passed as the contract's `genesis` CBOR bytes on `start`.
    ContractGenesis { rows: Vec<ContractStateRow> = "rows", }
}
record! {
    /// Raw byte key/value pair handed to a contract's `start`.
    ContractStateRow { key: Rc<[u8]> = "key", value: Rc<[u8]> = "value", }
}
record! {
    /// A thing to begin below `book` at genesis (`book/thing/<id>`).
    GenesisThing {
        state: Vec<StateRow> = "state",
        config: Option<Rc<[u8]>> = "config",
        notice: Option<u64> = "notice",
        program: Id = "program",
    }
}
record! {
    GenesisResource {
        kind: ResourceKind = "kind",
        salt: Id = "salt",
        issuer: Id = "issuer",
        freezer: Option<Id> = "freezer",
        minted_by: MintedBy = "mintedBy",
        max_supply: Option<Amount> = "maxSupply",
        metadata_digest: Id = "metadataDigest",
        display_decimals: u32 = "displayDecimals",
    }
}

struct Written<'a> {
    things: Vec<&'a [u8]>,
    accounts: Vec<&'a [u8]>,
    resources: Vec<&'a [u8]>,
}
fn written<'a>(r: &mut Reader<'a>) -> Read<Written<'a>> {
    fn parts<'a>(r: &mut Reader<'a>, name: &str) -> Read<Vec<&'a [u8]>> {
        r.key(name)?;
        (0..r.array()?).map(|_| any(r)).collect()
    }
    r.fields(3)?;
    let (things, accounts, resources) = (parts(r, "things")?, parts(r, "accounts")?, parts(r, "resources")?);
    Ok(Written { things, accounts, resources })
}

/// The tag around a genesis placeholder name: `LEDG`.
const NAME: u64 = 0x4c45_4447;
struct Names<'a> {
    place: &'a Place,
    things: Vec<Id>,
    resources: Vec<Id>,
}
impl Names<'_> {
    fn name(&self, r: &mut Reader, out: &mut Vec<u8>) -> Read<()> {
        let n = r.array()?;
        let name = r.text()?;
        let mut which = |of: &[Id]| of.get(usize::try_from(r.uint()?).map_err(|_| Malformed)?).copied().ok_or(Malformed);
        let (parts, id) = match name {
            "log" => (1, self.place.log_id),
            "creator" => (1, self.place.creator),
            "domain" => {
                self.place.domain_id.write(out);
                return ensure(n == 1);
            }
            "thing" => (2, which(&self.things)?),
            "resource" => (2, which(&self.resources)?),
            _ => return Err(Malformed),
        };
        id.write(out);
        ensure(n == parts)
    }
    fn fill(&self, r: &mut Reader, out: &mut Vec<u8>, depth: usize) -> Read<()> {
        ensure(depth <= MAX_DEPTH)?;
        match r.kind() {
            Some(6) => {
                ensure(r.tag()? == NAME)?;
                self.name(r, out)
            }
            Some(4) => {
                let n = r.array()?;
                head(out, 4, n);
                (0..n).try_for_each(|_| self.fill(r, out, depth + 1))
            }
            Some(5) => {
                let n = r.map()?;
                head(out, 5, n);
                (0..n).try_for_each(|_| {
                    write_text(out, r.text()?);
                    self.fill(r, out, depth + 1)
                })
            }
            _ => {
                out.extend_from_slice(r.any()?);
                Ok(())
            }
        }
    }
    fn read<T: Cbor>(&self, part: &[u8]) -> Read<T> {
        let mut out = Vec::with_capacity(part.len() + 64);
        whole(part, |r| self.fill(r, &mut out, 0))?;
        decode(&out)
    }
    fn all<T: Cbor>(&self, parts: &[&[u8]]) -> Read<Vec<T>> {
        parts.iter().map(|p| self.read(p)).collect()
    }
}
fn any<'a>(r: &mut Reader<'a>) -> Read<&'a [u8]> {
    fn skip(r: &mut Reader, depth: usize) -> Read<()> {
        ensure(depth <= MAX_DEPTH + 2)?;
        match r.kind() {
            Some(6) => {
                r.tag()?;
                skip(r, depth + 1)
            }
            Some(4) => (0..r.array()?).try_for_each(|_| skip(r, depth + 1)),
            Some(5) => (0..r.map()?).try_for_each(|_| {
                r.text()?;
                skip(r, depth + 1)
            }),
            _ => r.any().map(|_| ()),
        }
    }
    r.taken(|r| skip(r, 0))
}

impl Place {
    fn define(&self, d: GenesisResource) -> Definition {
        Definition {
            origin_log_id: self.log_id,
            origin_domain_id: self.domain_id.clone(),
            kind: d.kind,
            salt: d.salt,
            issuer: d.issuer,
            freezer: d.freezer,
            minted_by: d.minted_by,
            max_supply: d.max_supply,
            metadata_digest: d.metadata_digest,
            display_decimals: d.display_decimals,
        }
    }
}

struct Genesis {
    log_id: Id,
    domain_id: DomainId,
    things: Vec<(Id, GenesisThing)>,
    resources: Vec<Definition>,
    accounts: Vec<GenesisAccount>,
}

fn read_genesis(place: &Place, genesis: &[u8]) -> Read<Genesis> {
    let w = whole(genesis, written)?;
    let id = genesis_id(&place.log_id, &place.domain_id);
    let things = (0..w.things.len()).map(|i| thing_id(&id, crate::cbor::place(i))).collect();
    let mut names = Names { place, things, resources: Vec::new() };
    let resources: Vec<Definition> = names.all::<GenesisResource>(&w.resources)?.into_iter().map(|d| place.define(d)).collect();
    names.resources = resources.iter().map(Definition::id).collect();
    let accounts = names.all::<GenesisAccount>(&w.accounts)?;
    let things = names.things.iter().copied().zip(names.all::<GenesisThing>(&w.things)?).collect();
    Ok(Genesis { things, domain_id: place.domain_id.clone(), log_id: place.log_id, resources, accounts })
}

/// One contract topic to begin below `book` on `start`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BeginThing {
    pub topic: String,
    pub program: Id,
    pub config: Vec<u8>,
    pub notice: u64,
    pub genesis: Vec<u8>,
}

/// Output of `book` genesis: book-owned rows plus child contracts for `done.begins` (sorted by `topic`).
#[derive(Clone, Debug)]
pub struct BookStarted {
    pub rows: Rows,
    pub begins: Vec<BeginThing>,
}

struct Start<'a> {
    rows: Rows,
    genesis: &'a Genesis,
}
impl Start<'_> {
    fn state(&self) -> State<'_> {
        State { log_id: &self.genesis.log_id, domain_id: &self.genesis.domain_id, tables: &self.rows }
    }
    fn put(&mut self, topic: Topic, table: Table, key: &[u8], row: &impl Cbor) {
        self.rows.insert((topic, table, key.to_vec()), encode(row));
    }
    fn account(&mut self, a: &GenesisAccount, tx: &Id) -> Rule<()> {
        let of = Supply { resource_id: a.resource_id, unit: a.unit };
        let (what, topic) = (of.what(), Topic::Supply(a.resource_id));
        let max = supply::check(&Definitions::new(&[], self.state()), &of)?.max_supply;
        let new = match &of.unit {
            Some(unit) => a.amount == Amount::of(1) && self.state().marked(topic, &Mark::Unit { unit: *unit })?.is_none(),
            None => a.amount > Amount::ZERO && self.state().balance(&a.owner, &what)?.amount == Amount::ZERO,
        };
        require(new, "account:malformed")?;
        let mut s = self.state().supply(&a.resource_id)?.ok_or(Stop::Fault(Fault::State("supply")))?;
        s.circulating = s.circulating.plus(a.amount).filter(|n| n.is_u128() && max.is_none_or(|max| *n <= max)).or_refuse("supply:too_large")?;
        s.total_minted = s.circulating;
        self.put(topic, Table::Supply, &[], &s);
        if let Some(unit) = &of.unit {
            self.put(topic, Table::Marks, &Mark::Unit { unit: *unit }.key(), &Marked { tx_id: *tx });
        }
        let row = Balance { amount: a.amount }.row().ok_or(Stop::Fault(Fault::State("balances")))?;
        self.rows.insert((Topic::Account(a.owner), Table::Balances, what.to_vec()), row);
        Ok(())
    }
}

/// Produce initial rows and child `BeginThing` declarations for `book`'s `start`.
pub fn start(place: &Place, config: &BookConfig, genesis: &[u8]) -> Rule<BookStarted> {
    let genesis = &read_genesis(place, genesis).or_refuse("genesis:malformed")?;
    let mut s = Start { rows: Rows::new(), genesis };
    let mut begins = Vec::with_capacity(genesis.things.len());
    for (id, x) in &genesis.things {
        let formed = |r: &StateRow| (1..=MAX_KEY_BYTES).contains(&r.key.len()) && (1..=MAX_VALUE_BYTES).contains(&r.value.0.len());
        let sorted = x.state.windows(2).all(|w| w[0].key < w[1].key);
        require(sorted && x.state.iter().all(formed), "thing:malformed")?;
        let rows = x.state.iter().map(|r| ContractStateRow { key: r.key.clone(), value: Rc::from(&*r.value.0) }).collect();
        let notice = x.notice.unwrap_or(config.notice_ms);
        require(notice >= config.notice_ms, "thing:malformed")?;
        begins.push(BeginThing {
            topic: Topic::Thing(*id).name(),
            program: x.program,
            config: x.config.as_deref().unwrap_or(&[]).to_vec(),
            notice,
            genesis: encode(&ContractGenesis { rows }),
        });
    }
    begins.sort_by(|a, b| a.topic.as_bytes().cmp(b.topic.as_bytes()));
    for d in &genesis.resources {
        let (asset, supply) = (Topic::Asset(d.id()), Topic::Supply(d.id()));
        check_descriptor(d)?;
        require(!s.state().has(asset, Table::Definitions, &[])?, "resource:already_defined")?;
        s.put(asset, Table::Definitions, &[], d);
        s.put(supply, Table::Supply, &[], &NO_SUPPLY);
    }
    let tx = genesis_id(&place.log_id, &place.domain_id);
    for a in &genesis.accounts {
        s.account(a, &tx)?;
    }
    Ok(BookStarted { rows: s.rows, begins })
}
