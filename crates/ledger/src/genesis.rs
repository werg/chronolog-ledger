//! What a ledger starts from: the predicates it may run, definitions, objects and account balances.
use crate::capabilities::{check_shape, issued, root_revoker};
use crate::cbor::{decode, Canonical, Cbor};
use crate::conservation::{check_descriptor, check_entries, sum};
use crate::ids::{content_ref, Amount, Id};
use crate::kernel::{MAX_DATUM_BYTES, MAX_OBJECT_RESOURCES};
use crate::state::{apply, pair, put, require, Fault, Rows, Rule, State, Stop, Table, Writes};
use crate::types::{
    AccountRecord, Held, OwnershipGuard, ResourceDescriptor, ResourceEntry, SupplyRecord, UnitMarker, VersionedObject, Withdrawal,
};
use alloc::{rc::Rc, vec::Vec};

pub struct Genesis {
    pub log_id: Id,
    pub domain_id: Rc<str>,
    pub programs: Vec<Canonical>,
    pub resources: Vec<ResourceDescriptor>,
    pub accounts: Vec<Withdrawal>,
    pub objects: Vec<VersionedObject>,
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
        let domain = &self.genesis.domain_id;
        let shared_here = !matches!(&o.ownership, OwnershipGuard::Shared { domain_id, .. } if domain_id != domain);
        let ok = o.domain_id == *domain
            && self.state().object(&o.object_id)?.is_none()
            && o.version == 0
            && shared_here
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

/// The rows a ledger starts with, if its genesis is a valid one. Whoever starts it runs this before signing.
pub fn genesis_rows(genesis: &Genesis) -> Rule<Rows> {
    let mut s = Start { rows: Rows::new(), genesis };
    let views = crl_core::Views::default();
    for p in &genesis.programs {
        require(crl_core::is_program(&views, p), "predicate:invalid_program")?;
        s.put(Table::Programs, &content_ref(p), &p.shared());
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

/// Whether `rows` are what `genesis_rows` makes of some genesis of this ledger: the one they describe,
/// validated and built again. Anything else could hold value nobody issued.
pub fn is_genesis(rows: &Rows, log_id: &Id, domain_id: &str) -> bool {
    described(rows, log_id, domain_id).is_some_and(|g| genesis_rows(&g).is_ok_and(|again| again == *rows))
}
fn described(rows: &Rows, log_id: &Id, domain_id: &str) -> Option<Genesis> {
    let mut g = Genesis {
        log_id: *log_id,
        domain_id: domain_id.into(),
        programs: Vec::new(),
        resources: Vec::new(),
        accounts: Vec::new(),
        objects: Vec::new(),
    };
    for ((table, key), row) in rows {
        match table {
            Table::Programs => g.programs.push(Canonical::new(decode::<Rc<[u8]>>(row).ok()?).ok()?),
            Table::Definitions => g.resources.push(decode(row).ok()?),
            Table::Objects => g.objects.push(decode(row).ok()?),
            Table::Accounts => {
                let (principal, resource) = key.split_at_checked(32)?;
                let AccountRecord { balance } = decode(row).ok()?;
                let (principal, resource_id) = (principal.try_into().ok()?, resource.try_into().ok()?);
                g.accounts.push(Withdrawal { amount: balance, resource_id, principal });
            }
            _ => {}
        }
    }
    Some(g)
}
