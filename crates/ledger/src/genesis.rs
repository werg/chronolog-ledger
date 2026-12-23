//! What a ledger starts from: the predicates it may run, definitions, objects and account balances.
//!
//! The same genesis is right in every log (Spec 05 §4). It has names where a log, its creator or something of the
//! genesis itself would stand, and says nothing that follows from the rest.
use crate::capabilities::{check_shape, issued, root_revoker};
use crate::cbor::{decode, encode, ensure, head, whole, write_text, Canonical, Cbor, Malformed, Read, Reader, MAX_DEPTH};
use crate::ids::{content_ref, fresh_object_id, genesis_id, object_principal, sha256, Amount, DomainId, Id};
use crate::record;
use crate::kernel::MAX_DATUM_BYTES;
use crate::state::{require, Balance, Fault, OrRefuse, Rows, Rule, State, Stop, Table, Topic};
use crate::supply::{self, check_descriptor, Definitions, Supply, NO_SUPPLY};
use crate::types::{
    Capability, CapabilitySpec, Definition, OwnershipGuard, ProgramRef, Provenance, ResourceKind, SupplyPolicy, UnitMarker, VersionedObject,
};
use alloc::{rc::Rc, vec::Vec};

/// A value inside a record, kept as its bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Value(Canonical);
impl Cbor for Value {
    fn read(r: &mut Reader) -> Read<Self> {
        Canonical::new(r.any()?.into()).map(Self)
    }
    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.0);
    }
}

/// Where a ledger is, as the host says it.
pub struct Place {
    pub log_id: Id,
    pub domain_id: DomainId,
    /// The principal whose key made the log.
    pub creator: Id,
}

record! {
    /// So much of an asset, or one unit of a collection.
    GenesisAccount { unit: Option<Id> = "unit", owner: Id = "owner", amount: Amount = "amount", resource_id: Id = "resourceId", }
}
record! { GenesisObject {
    datum: Value = "datum",
    ownership: OwnershipGuard = "ownership",
    capability: Option<Capability> = "capability",
} }
record! { GenesisResource {
    kind: ResourceKind = "kind",
    salt: Id = "salt",
    issuer: Id = "issuer",
    max_supply: Option<Amount> = "maxSupply",
    supply_policy: SupplyPolicy = "supplyPolicy",
    metadata_digest: Id = "metadataDigest",
    display_decimals: u32 = "displayDecimals",
    policy: Option<ProgramRef> = "policyPredicateRef",
} }
/// The parts of a genesis as they are written, names and all.
struct Written<'a> {
    objects: Vec<&'a [u8]>,
    accounts: Vec<&'a [u8]>,
    programs: Vec<Canonical>,
    resources: Vec<&'a [u8]>,
}
fn written<'a>(r: &mut Reader<'a>) -> Read<Written<'a>> {
    fn parts<'a>(r: &mut Reader<'a>, name: &str) -> Read<Vec<&'a [u8]>> {
        r.key(name)?;
        (0..r.array()?).map(|_| any(r)).collect()
    }
    r.fields(4)?;
    let (objects, accounts) = (parts(r, "objects")?, parts(r, "accounts")?);
    r.key("programs")?;
    Ok(Written { objects, accounts, programs: Cbor::read(r)?, resources: parts(r, "resources")? })
}

/// The tag around a name: `LEDG`.
const NAME: u64 = 0x4c45_4447;
/// What the names of a genesis stand for.
struct Names<'a> {
    place: &'a Place,
    objects: Vec<Id>,
    /// None yet while the resources themselves are read.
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
            "domainHash" => (1, sha256(self.place.domain_id.as_bytes())),
            "domain" => {
                self.place.domain_id.write(out);
                return ensure(n == 1);
            }
            "object" => (2, which(&self.objects)?),
            "account" => (2, object_principal(&which(&self.objects)?)),
            "resource" => (2, which(&self.resources)?),
            _ => return Err(Malformed),
        };
        id.write(out);
        ensure(n == parts)
    }
    /// Copy the next value, with what its names stand for.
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
    /// Read a part of a genesis with its names filled in. What comes out has to be one record in its one spelling.
    fn read<T: Cbor>(&self, part: &[u8]) -> Read<T> {
        let mut out = Vec::with_capacity(part.len() + 64);
        whole(part, |r| self.fill(r, &mut out, 0))?;
        decode(&out)
    }
    fn all<T: Cbor>(&self, parts: &[&[u8]]) -> Read<Vec<T>> {
        parts.iter().map(|p| self.read(p)).collect()
    }
}
/// The bytes of the next value with names in it, which are looked at when it is filled in.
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

/// What `genesis` says for a ledger at `place`: names filled in, lists in order, and what follows from the rest added.
fn read_genesis(place: &Place, genesis: &[u8]) -> Read<Genesis> {
    let w = whole(genesis, written)?;
    let id = genesis_id(&place.log_id, &place.domain_id);
    let objects = (0..w.objects.len()).map(|i| fresh_object_id(&id, crate::cbor::place(i))).collect();
    let mut names = Names { place, objects, resources: Vec::new() };
    let resources: Vec<Definition> = names.all::<GenesisResource>(&w.resources)?.into_iter().map(|d| place.define(d)).collect();
    names.resources = resources.iter().map(Definition::id).collect();
    let accounts = names.all::<GenesisAccount>(&w.accounts)?;
    let provenance = Provenance { created_tx: id, origin_log_id: place.log_id, origin_domain_id: place.domain_id.clone() };
    let object = |(o, object_id): (GenesisObject, &Id)| {
        let mut o = VersionedObject {
            datum: o.datum.0,
            version: 0,
            domain_id: place.domain_id.clone(),
            object_id: *object_id,
            ownership: o.ownership,
            capability: o.capability,
            provenance: provenance.clone(),
        };
        o.sort();
        o
    };
    let objects = names.all::<GenesisObject>(&w.objects)?.into_iter().zip(&names.objects).map(object).collect();
    Ok(Genesis { domain_id: place.domain_id.clone(), log_id: place.log_id, programs: w.programs, resources, accounts, objects })
}
impl Place {
    fn define(&self, d: GenesisResource) -> Definition {
        Definition {
            origin_log_id: self.log_id,
            origin_domain_id: self.domain_id.clone(),
            kind: d.kind,
            salt: d.salt,
            issuer: d.issuer,
            max_supply: d.max_supply,
            supply_policy: d.supply_policy,
            metadata_digest: d.metadata_digest,
            display_decimals: d.display_decimals,
            policy: d.policy,
        }
    }
}
impl VersionedObject {
    /// Put the ledger's own lists in their order, since nobody can sort names.
    fn sort(&mut self) {
        if let Some(CapabilitySpec::Mint { resources }) = self.capability.as_mut().map(|c| &mut c.spec) {
            resources.sort();
        }
    }
}

/// A genesis for one ledger.
struct Genesis {
    log_id: Id,
    domain_id: DomainId,
    programs: Vec<Canonical>,
    resources: Vec<Definition>,
    accounts: Vec<GenesisAccount>,
    objects: Vec<VersionedObject>,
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
    /// What somebody has at the start, counted as made.
    fn account(&mut self, a: &GenesisAccount, tx: &Id) -> Rule<()> {
        let of = Supply { resource_id: a.resource_id, unit: a.unit };
        let (what, topic) = (of.what(), Topic::Supply(a.resource_id));
        let max = supply::check(&Definitions::new(&[], self.state()), &of)?.max_supply;
        let new = match &of.unit {
            Some(unit) => a.amount == Amount::of(1) && !self.state().has(topic, Table::Units, unit)?,
            None => a.amount > Amount::ZERO && self.state().balance(&a.owner, &what)?.amount == Amount::ZERO,
        };
        require(new, "account:malformed")?;
        let mut s = self.state().supply(&a.resource_id)?.ok_or(Stop::Fault(Fault::State("supply")))?;
        s.circulating = s.circulating.plus(a.amount).filter(|n| n.is_u128() && max.is_none_or(|max| *n <= max)).or_refuse("supply:too_large")?;
        s.total_minted = s.circulating;
        self.put(topic, Table::Supply, &[], &s);
        if let Some(unit) = &of.unit {
            self.put(topic, Table::Units, unit, &UnitMarker { mint_tx: *tx });
        }
        let row = Balance { amount: a.amount }.row().ok_or(Stop::Fault(Fault::State("balances")))?;
        self.rows.insert((Topic::Account(a.owner), Table::Balances, what.to_vec()), row);
        Ok(())
    }
    fn object(&mut self, o: &VersionedObject) -> Rule<()> {
        let elsewhere = matches!(&o.ownership, OwnershipGuard::Shared { domain_id, .. } if *domain_id != self.genesis.domain_id);
        require(!elsewhere, "object:invalid_genesis")?;
        if let Some(p) = o.ownership.program() {
            require(self.state().has(Topic::Program(*p), Table::Programs, &[])?, "predicate:unknown_program")?;
        }
        require(o.datum.len() <= MAX_DATUM_BYTES, "codec:byte_limit")?;
        if let Some(c) = &o.capability {
            check_shape(c)?;
            require(c.lineage.is_empty(), "object:invalid_genesis")?;
            let revoker = root_revoker(&c.spec, |id| Ok(self.state().definition(id)?.map(Rc::new)))?;
            require(c.giver == revoker, "capability:malformed")?;
            self.put(Topic::Account(revoker), Table::Grants, &o.object_id, &issued(c, revoker));
        }
        self.put(o.held().topic(), Table::Objects, &o.object_id, o);
        Ok(())
    }
}

/// The rows a ledger at `place` starts with, if its genesis is a valid one.
pub fn start(place: &Place, genesis: &[u8]) -> Rule<Rows> {
    let genesis = &read_genesis(place, genesis).or_refuse("genesis:malformed")?;
    let mut s = Start { rows: Rows::new(), genesis };
    let views = crl_core::Views::default();
    for p in &genesis.programs {
        require(crl_core::is_program(&views, p), "predicate:invalid_program")?;
        s.rows.insert((Topic::Program(content_ref(p)), Table::Programs, Vec::new()), p.to_vec());
    }
    for d in &genesis.resources {
        let (asset, supply) = (Topic::Asset(d.id()), Topic::Supply(d.id()));
        check_descriptor(d)?;
        require(!s.state().has(asset, Table::Definitions, &[])?, "resource:already_defined")?;
        if let Some(p) = &d.policy {
            require(s.state().has(Topic::Program(p.0), Table::Programs, &[])?, "predicate:unknown_program")?;
        }
        s.put(asset, Table::Definitions, &[], d);
        s.put(supply, Table::Supply, &[], &NO_SUPPLY);
    }
    let tx = genesis_id(&place.log_id, &place.domain_id);
    for a in &genesis.accounts {
        s.account(a, &tx)?;
    }
    for o in &genesis.objects {
        s.object(o)?;
    }
    Ok(s.rows)
}
