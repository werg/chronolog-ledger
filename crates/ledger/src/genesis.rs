//! What a ledger starts from: the predicates it may run, definitions, objects and account balances.
//!
//! The same genesis is right in every log (Spec 05 §4). It has names where a log, its creator or something of the
//! genesis itself would stand, and says nothing that follows from the rest.
use crate::capabilities::{check_shape, issued, root_revoker};
use crate::cbor::{decode, ensure, head, whole, write_text, Canonical, Cbor, Malformed, Read, Reader, MAX_DEPTH};
use crate::conservation::{check_descriptor, check_entries, sum};
use crate::ids::{content_ref, fresh_object_id, genesis_id, object_principal, resource_id, sha256, Amount, DomainId, Id};
use crate::record;
use crate::kernel::{MAX_DATUM_BYTES, MAX_OBJECT_RESOURCES};
use crate::state::{apply, pair, put, require, Fault, OrRefuse, Rows, Rule, State, Stop, Table, Writes};
use crate::types::{
    AccountRecord, Capability, CapabilitySpec, Held, OwnershipGuard, ProgramRef, Provenance, ResourceDescriptor, ResourceEntry, ResourceKind,
    SupplyPolicy, SupplyRecord, UnitMarker, VersionedObject, Withdrawal,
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

record! { GenesisAccount { owner: Id = "owner", amount: Amount = "amount", resource_id: Id = "resourceId", } }
record! { GenesisObject {
    datum: Value = "datum",
    ownership: OwnershipGuard = "ownership",
    resources: Vec<ResourceEntry> = "resources",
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
    let resources: Vec<ResourceDescriptor> = names.all::<GenesisResource>(&w.resources)?.into_iter().map(|d| place.define(d)).collect();
    names.resources = resources.iter().map(|d| d.resource_id).collect();
    let accounts = names.all::<GenesisAccount>(&w.accounts)?;
    let provenance = Provenance { created_tx: id, origin_log_id: place.log_id, origin_domain_id: place.domain_id.clone() };
    let object = |(o, object_id): (GenesisObject, &Id)| {
        let mut o = VersionedObject {
            datum: o.datum.0,
            version: 0,
            domain_id: place.domain_id.clone(),
            object_id: *object_id,
            ownership: o.ownership,
            resources: o.resources,
            capability: o.capability,
            provenance: provenance.clone(),
        };
        o.sort();
        o
    };
    let objects = names.all::<GenesisObject>(&w.objects)?.into_iter().zip(&names.objects).map(object).collect();
    let accounts = accounts.into_iter().map(|a| Withdrawal { amount: a.amount, resource_id: a.resource_id, principal: a.owner }).collect();
    Ok(Genesis { domain_id: place.domain_id.clone(), log_id: place.log_id, programs: w.programs, resources, accounts, objects })
}
impl Place {
    fn define(&self, d: GenesisResource) -> ResourceDescriptor {
        ResourceDescriptor {
            resource_id: resource_id(&self.log_id, &self.domain_id, &d.issuer, &d.salt),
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
        self.resources.sort_by_key(|r| r.resource_id);
        for r in &mut self.resources {
            if let Held::Units(units) = &mut r.held {
                units.sort();
            }
        }
        match self.capability.as_mut().map(|c| &mut c.spec) {
            Some(CapabilitySpec::Spend { resources, recipients, .. }) => {
                resources.sort();
                recipients.iter_mut().for_each(|r| r.sort());
            }
            Some(CapabilitySpec::Mint { resources } | CapabilitySpec::Burn { resources }) => resources.sort(),
            Some(CapabilitySpec::Act { .. }) | None => {}
        }
    }
}

/// A genesis for one ledger.
struct Genesis {
    log_id: Id,
    domain_id: DomainId,
    programs: Vec<Canonical>,
    resources: Vec<ResourceDescriptor>,
    accounts: Vec<Withdrawal>,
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
    fn put(&mut self, table: Table, key: &[u8], row: &impl Cbor) {
        let mut one = Writes::new();
        put(&mut one, table, key, row);
        apply(&mut self.rows, one);
    }
    fn entries(&self, entries: &[ResourceEntry]) -> Rule<()> {
        check_entries(entries, |id| Ok(self.state().definition(id)?.map(Rc::new)))
    }
    /// Count an entry as minted.
    fn supply(&mut self, r: &ResourceEntry) -> Rule<()> {
        let lost = Stop::Fault(Fault::State("supply"));
        let mut s = self.state().supply(&r.resource_id)?.ok_or(lost)?;
        let max = self.state().definition(&r.resource_id)?.and_then(|d| d.max_supply);
        s.circulating = sum(s.circulating, r.quantity())?;
        s.total_minted = s.circulating;
        require(max.is_none_or(|max| s.circulating <= max), "conservation:cap_exceeded")?;
        self.put(Table::Supply, &r.resource_id, &s);
        Ok(())
    }
    fn object(&mut self, o: &VersionedObject) -> Rule<()> {
        let shared_here = !matches!(&o.ownership, OwnershipGuard::Shared { domain_id, .. } if *domain_id != self.genesis.domain_id);
        let ok = shared_here
            && (o.capability.is_none() || o.resources.is_empty())
            && o.resources.len() <= MAX_OBJECT_RESOURCES;
        require(ok, "object:invalid_genesis")?;
        if let Some(p) = o.ownership.program() {
            require(self.state().has(Table::Programs, p)?, "predicate:unknown_program")?;
        }
        require(o.datum.len() <= MAX_DATUM_BYTES, "codec:byte_limit")?;
        if let Some(c) = &o.capability {
            check_shape(c)?;
            require(c.lineage.is_empty(), "object:invalid_genesis")?;
            let revoker = root_revoker(&c.spec, |id| Ok(self.state().definition(id)?.map(Rc::new)))?;
            self.put(Table::Grants, &o.object_id, &issued(c, revoker));
        }
        self.entries(&o.resources)?;
        for r in &o.resources {
            self.supply(r)?;
            for u in r.units() {
                let key = pair(&r.resource_id, u);
                require(!self.state().has(Table::Units, &key)?, "conservation:unit_already_minted")?;
                self.put(Table::Units, &key, &UnitMarker { mint_tx: o.provenance.created_tx });
            }
        }
        self.put(Table::Objects, &o.object_id, o);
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
        s.rows.insert((Table::Programs, content_ref(p).to_vec()), p.to_vec());
    }
    for d in &genesis.resources {
        let id = &d.resource_id;
        check_descriptor(d)?;
        require(!s.state().has(Table::Definitions, id)?, "resource:already_defined")?;
        if let Some(p) = &d.policy {
            require(s.state().has(Table::Programs, &p.0)?, "predicate:unknown_program")?;
        }
        s.put(Table::Definitions, id, d);
        let none = SupplyRecord { resource_id: *id, circulating: Amount::ZERO, total_burned: Amount::ZERO, total_minted: Amount::ZERO };
        s.put(Table::Supply, id, &none);
    }
    for w in &genesis.accounts {
        let entry = ResourceEntry { resource_id: w.resource_id, held: Held::Amount(w.amount) };
        require(s.state().balance(&w.principal, &w.resource_id)?.is_none(), "account:malformed")?;
        s.entries(core::slice::from_ref(&entry))?;
        s.supply(&entry)?;
        s.put(Table::Accounts, &pair(&w.principal, &w.resource_id), &AccountRecord { balance: w.amount });
    }
    for o in &genesis.objects {
        s.object(o)?;
    }
    Ok(s.rows)
}
