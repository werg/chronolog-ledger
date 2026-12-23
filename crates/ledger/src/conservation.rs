//! What a transition may do to the amounts and units there are, whatever any predicate says.
use crate::ids::{Amount, Id};
use crate::state::{refuse, require, Fault, OrRefuse, Rule, State, Stop, Table, Topic};
use crate::types::{Definition, Direction, Held, IntentBody, ResourceEntry, ResourceKind, SupplyPolicy, SupplyRecord, VersionedObject};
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
    new: Vec<(Id, Rc<Definition>)>,
    state: State<'a>,
    read: RefCell<BTreeMap<Id, Option<Rc<Definition>>>>,
}
impl<'a> Definitions<'a> {
    pub fn new(new: &[Definition], state: State<'a>) -> Self {
        Self { new: new.iter().map(|d| (d.id(), Rc::new(d.clone()))).collect(), state, read: RefCell::default() }
    }
    /// Those that come with the transition, with their ids.
    pub fn brought(&self) -> &[(Id, Rc<Definition>)] {
        &self.new
    }
    pub fn new_one(&self, id: &Id) -> Option<Rc<Definition>> {
        self.new.iter().find(|(x, _)| x == id).map(|(_, d)| d.clone())
    }
    pub fn is_new(&self, id: &Id) -> bool {
        self.new_one(id).is_some()
    }
    pub fn get(&self, id: &Id) -> Rule<Option<Rc<Definition>>> {
        if let Some(d) = self.new_one(id) {
            return Ok(Some(d));
        }
        if let Some(d) = self.read.borrow().get(id) {
            return Ok(d.clone());
        }
        let d = self.state.definition(id)?.map(Rc::new);
        self.read.borrow_mut().insert(*id, d.clone());
        Ok(d)
    }
    /// The program that decides every mint and burn of a resource.
    pub fn policy(&self, id: &Id) -> Rule<Option<Id>> {
        Ok(self.get(id)?.and_then(|d| d.policy).map(|p| p.0))
    }
}

/// The rules a definition meets wherever it comes from, a transition or the genesis.
pub fn check_descriptor(d: &Definition) -> Rule<()> {
    let ok = d.max_supply.is_some() == (d.supply_policy == SupplyPolicy::Capped)
        && (d.kind == ResourceKind::Fungible || d.display_decimals == 0)
        && (d.policy.is_some() || d.supply_policy != SupplyPolicy::Predicate);
    require(ok, "resource:invalid_descriptor")
}

/// Entries are sorted by resource, one each, and hold something. What a resource is matters only where some of it is made or goes: what is moved was made once.
pub fn check_entries(entries: &[ResourceEntry]) -> Rule<()> {
    for (i, r) in entries.iter().enumerate() {
        match if i == 0 { Ordering::Less } else { entries[i - 1].resource_id.cmp(&r.resource_id) } {
            Ordering::Less => {}
            Ordering::Equal => return refuse("conservation:duplicate_resource"),
            Ordering::Greater => return refuse("conservation:unsorted_resources"),
        }
        require(r.quantity() > Amount::ZERO, "conservation:zero_dust")?;
        require(r.units().len() <= MAX_ENTRY_UNITS && strictly_sorted(r.units()), "conservation:unsorted_units")?;
    }
    Ok(())
}
/// That a resource is known here, and is counted like this.
pub fn check_kind(r: &ResourceEntry, definition: Option<&Definition>) -> Rule<()> {
    let d = definition.or_refuse("conservation:unknown_resource")?;
    require(r.is_units() == (d.kind == ResourceKind::NonFungible), "conservation:wrong_kind")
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
    pub supply: Vec<(Id, SupplyRecord)>,
    /// Units, each after its resource.
    pub minted: Vec<(Id, Id)>,
}
/// Of an asset that nobody has any of yet.
pub const NO_SUPPLY: SupplyRecord = SupplyRecord { circulating: Amount::ZERO, total_burned: Amount::ZERO, total_minted: Amount::ZERO };

/// For each fungible resource, consumed plus withdrawn plus minted equals created (payments into accounts
/// included) plus burned; for each unit the same, with every side at most one. Supply follows the deltas and
/// stays within the definition. No unit is ever minted twice.
pub fn check(state: &State, b: &IntentBody, inputs: &[VersionedObject], definitions: &Definitions) -> Rule<Conserved> {
    let (mut left, mut right) = (Side::default(), Side::default());
    for all in inputs.iter().map(|o| &o.resources).chain(b.outputs.iter().map(|o| &o.resources)) {
        check_entries(all)?;
    }
    for r in inputs.iter().flat_map(|o| &o.resources) {
        left.add(r)?;
    }
    for w in &b.withdrawals {
        left.add(&ResourceEntry { resource_id: w.resource_id, held: Held::Amount(w.amount) })?;
    }
    for r in b.outputs.iter().flat_map(|o| &o.resources) {
        right.add(r)?;
    }
    let mut supply: Vec<(Id, SupplyRecord)> = definitions.brought().iter().map(|(id, _)| (*id, NO_SUPPLY)).collect();
    let mut minted = Vec::new();
    for d in &b.deltas {
        let (entry, id) = (&d.entry, &d.entry.resource_id);
        check_entries(core::slice::from_ref(entry))?;
        let definition = definitions.get(id)?;
        check_kind(entry, definition.as_deref())?;
        let first = definitions.is_new(id) && d.direction == Direction::Mint;
        require(definition.is_none_or(|d| d.supply_policy != SupplyPolicy::Fixed) || first, "conservation:supply_fixed")?;
        let at = match supply.iter().position(|(x, _)| x == id) {
            Some(at) => at,
            None => {
                supply.push((*id, state.supply(id)?.ok_or(Stop::Fault(Fault::State("supply")))?));
                supply.len() - 1
            }
        };
        let (_, s) = &mut supply[at];
        if d.direction == Direction::Mint {
            s.total_minted = sum(s.total_minted, entry.quantity())?;
            for u in entry.units() {
                require(!state.has(Topic::Supply(*id), Table::Units, u)?, "conservation:unit_already_minted")?;
                minted.push((*id, *u));
            }
            left.add(entry)?;
        } else {
            s.total_burned = sum(s.total_burned, entry.quantity())?;
            right.add(entry)?;
        }
    }
    for (id, s) in &mut supply {
        s.circulating = s.total_minted.minus(s.total_burned).or_refuse("conservation:mismatch")?;
        require(s.circulating.is_u128(), "conservation:supply_too_large")?;
        let max = definitions.get(id)?.and_then(|d| d.max_supply);
        require(max.is_none_or(|max| s.circulating <= max), "conservation:cap_exceeded")?;
    }
    require(left == right, "conservation:mismatch")?;
    Ok(Conserved { supply, minted })
}
