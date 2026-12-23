//! What a transition may do to the amounts and units there are, whatever any predicate says.
use crate::ids::{resource_id, Amount, Id};
use crate::state::{pair, refuse, require, Fault, OrRefuse, Rule, State, Stop, Table};
use crate::types::{
    Direction, Held, IntentBody, ResourceDescriptor, ResourceEntry, ResourceKind, SupplyPolicy, SupplyRecord, VersionedObject,
};
use alloc::{collections::BTreeMap, rc::Rc, vec::Vec};
use core::{cell::RefCell, cmp::Ordering};

/// As many units as a predicate can be shown of one resource.
pub const MAX_ENTRY_UNITS: usize = 16;

pub fn strictly_sorted(ids: &[Id]) -> bool {
    ids.windows(2).all(|w| w[0] < w[1])
}
pub fn sum(a: Amount, b: Amount) -> Rule<Amount> {
    a.plus(b).or_refuse("conservation:u256_overflow")
}

/// The definitions of a transition: its own, then the ledger's, each read once.
pub struct Definitions<'a> {
    new: &'a [ResourceDescriptor],
    state: State<'a>,
    read: RefCell<BTreeMap<Id, Option<Rc<ResourceDescriptor>>>>,
}
impl<'a> Definitions<'a> {
    pub fn new(new: &'a [ResourceDescriptor], state: State<'a>) -> Self {
        Self { new, state, read: RefCell::default() }
    }
    pub fn is_new(&self, id: &Id) -> bool {
        self.new.iter().any(|d| d.resource_id == *id)
    }
    pub fn get(&self, id: &Id) -> Rule<Option<Rc<ResourceDescriptor>>> {
        if let Some(d) = self.read.borrow().get(id) {
            return Ok(d.clone());
        }
        let d = match self.new.iter().find(|d| d.resource_id == *id) {
            Some(d) => Some(d.clone()),
            None => self.state.definition(id)?,
        };
        let d = d.map(Rc::new);
        self.read.borrow_mut().insert(*id, d.clone());
        Ok(d)
    }
    /// The program that decides every mint and burn of a resource.
    pub fn policy(&self, id: &Id) -> Rule<Option<Id>> {
        Ok(self.get(id)?.and_then(|d| d.policy).map(|p| p.0))
    }
}

/// The rules a definition meets wherever it comes from, a transition or the genesis.
pub fn check_descriptor(d: &ResourceDescriptor) -> Rule<()> {
    let ok = d.resource_id == resource_id(&d.origin_log_id, &d.origin_domain_id, &d.issuer, &d.salt)
        && d.max_supply.is_some() == (d.supply_policy == SupplyPolicy::Capped)
        && (d.kind == ResourceKind::Fungible || d.display_decimals == 0)
        && (d.policy.is_some() || d.supply_policy != SupplyPolicy::Predicate);
    require(ok, "resource:invalid_descriptor")
}

/// Entries are sorted by resource, one each, of the defined kind, and hold something.
pub fn check_entries(entries: &[ResourceEntry], definition: impl Fn(&Id) -> Rule<Option<Rc<ResourceDescriptor>>>) -> Rule<()> {
    for (i, r) in entries.iter().enumerate() {
        match if i == 0 { Ordering::Less } else { entries[i - 1].resource_id.cmp(&r.resource_id) } {
            Ordering::Less => {}
            Ordering::Equal => return refuse("conservation:duplicate_resource"),
            Ordering::Greater => return refuse("conservation:unsorted_resources"),
        }
        let d = definition(&r.resource_id)?.or_refuse("conservation:unknown_resource")?;
        require(r.is_units() == (d.kind == ResourceKind::NonFungible), "conservation:wrong_kind")?;
        require(r.quantity() > Amount::ZERO, "conservation:zero_dust")?;
        require(r.units().len() <= MAX_ENTRY_UNITS && strictly_sorted(r.units()), "conservation:unsorted_units")?;
    }
    Ok(())
}

/// Amounts by resource, and units, each once.
#[derive(Default, PartialEq)]
struct Side {
    amounts: BTreeMap<Id, Amount>,
    units: BTreeMap<(Id, Id), ()>,
}
impl Side {
    fn add(&mut self, r: &ResourceEntry) -> Rule<()> {
        match &r.held {
            Held::Amount(n) => {
                let held = self.amounts.entry(r.resource_id).or_insert(Amount::ZERO);
                *held = sum(*held, *n)?;
            }
            Held::Units(units) => {
                for u in units {
                    require(self.units.insert((r.resource_id, *u), ()).is_none(), "conservation:duplicate_unit")?;
                }
            }
        }
        Ok(())
    }
}

pub struct Conserved {
    pub supply: Vec<SupplyRecord>,
    /// Keys of the units table.
    pub minted: Vec<Vec<u8>>,
}

/// For each fungible resource, consumed plus withdrawn plus minted equals created (payments into accounts
/// included) plus burned; for each unit the same, with every side at most one. Supply follows the deltas and
/// stays within the definition. No unit is ever minted twice.
pub fn check(state: &State, b: &IntentBody, inputs: &[VersionedObject], definitions: &Definitions) -> Rule<Conserved> {
    let entries = |all: &[ResourceEntry]| check_entries(all, |id| definitions.get(id));
    let (mut left, mut right) = (Side::default(), Side::default());
    for all in inputs.iter().map(|o| &o.resources).chain(b.outputs.iter().map(|o| &o.resources)) {
        entries(all)?;
    }
    for r in inputs.iter().flat_map(|o| &o.resources) {
        left.add(r)?;
    }
    for w in &b.withdrawals {
        let taken = ResourceEntry { resource_id: w.resource_id, held: Held::Amount(w.amount) };
        entries(core::slice::from_ref(&taken))?;
        left.add(&taken)?;
    }
    for r in b.outputs.iter().flat_map(|o| &o.resources) {
        right.add(r)?;
    }
    let none = |id: &Id| SupplyRecord { resource_id: *id, circulating: Amount::ZERO, total_burned: Amount::ZERO, total_minted: Amount::ZERO };
    let mut supply: Vec<SupplyRecord> = b.definitions.iter().map(|d| none(&d.resource_id)).collect();
    let mut minted = Vec::new();
    for d in &b.deltas {
        let (entry, id) = (&d.entry, &d.entry.resource_id);
        entries(core::slice::from_ref(entry))?;
        let policy = definitions.get(id)?.map(|d| d.supply_policy);
        let first = definitions.is_new(id) && d.direction == Direction::Mint;
        require(policy != Some(SupplyPolicy::Fixed) || first, "conservation:supply_fixed")?;
        let at = match supply.iter().position(|s| s.resource_id == *id) {
            Some(at) => at,
            None => {
                supply.push(state.supply(id)?.ok_or(Stop::Fault(Fault::State("supply")))?);
                supply.len() - 1
            }
        };
        let s = &mut supply[at];
        if d.direction == Direction::Mint {
            s.total_minted = sum(s.total_minted, entry.quantity())?;
            for u in entry.units() {
                let key = pair(id, u);
                require(!state.has(Table::Units, &key)?, "conservation:unit_already_minted")?;
                minted.push(key);
            }
            left.add(entry)?;
        } else {
            s.total_burned = sum(s.total_burned, entry.quantity())?;
            right.add(entry)?;
        }
    }
    for s in &mut supply {
        s.circulating = s.total_minted.minus(s.total_burned).or_refuse("conservation:mismatch")?;
        let max = definitions.get(&s.resource_id)?.and_then(|d| d.max_supply);
        require(max.is_none_or(|max| s.circulating <= max), "conservation:cap_exceeded")?;
    }
    require(left == right, "conservation:mismatch")?;
    Ok(Conserved { supply, minted })
}
