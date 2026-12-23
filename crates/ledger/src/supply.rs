//! Assets: what is known of each, and how much of it there is. It grows only by a take from its supply, and falls by one to it.
use crate::ids::{asset_principal, unit_id, Amount, Id};
use crate::rows::{Go, Row, To};
use crate::state::{require, Fault, OrRefuse, Rule, State, Stop, Table, Topic};
use crate::types::{Definition, ResourceKind, SupplyPolicy, SupplyRecord};
use alloc::{collections::BTreeMap, rc::Rc, vec::Vec};
use core::cell::RefCell;

pub fn strictly_sorted(ids: &[Id]) -> bool {
    ids.windows(2).all(|w| w[0] < w[1])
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
    /// The program that decides whenever some of an asset is made or destroyed.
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

/// What a supply is of: an asset that is counted, or one unit of a collection, which is an asset by itself of which there is one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Supply {
    pub resource_id: Id,
    pub unit: Option<Id>,
}
impl Supply {
    /// What lies in rows.
    pub fn what(&self) -> Id {
        self.unit.map_or(self.resource_id, |unit| unit_id(&self.resource_id, &unit))
    }
}
/// The row that a mint takes from: all that isn't there yet. Whether there may be as much, the last look at the supply says.
pub fn unmade(state: &State, definitions: &Definitions, of: &Supply) -> Rule<Row> {
    let id = &of.resource_id;
    let d = check(definitions, of)?;
    require(d.supply_policy != SupplyPolicy::Fixed || definitions.is_new(id), "supply:fixed")?;
    let n = match &of.unit {
        Some(unit) => u128::from(!state.has(Topic::Supply(*id), Table::Units, unit)?),
        None => u128::MAX - record(state, definitions, id)?.circulating.low(),
    };
    Ok(Row { owner: asset_principal(id), what: of.what(), n, laid: None })
}
/// That it is known here, and counted like this.
pub fn check(definitions: &Definitions, of: &Supply) -> Rule<Rc<Definition>> {
    let d = definitions.get(&of.resource_id)?.or_refuse("supply:unknown_resource")?;
    require(of.unit.is_some() == (d.kind == ResourceKind::NonFungible), "supply:wrong_kind")?;
    Ok(d)
}

/// Of an asset that nobody has any of yet.
pub const NO_SUPPLY: SupplyRecord = SupplyRecord { circulating: Amount::ZERO, total_burned: Amount::ZERO, total_minted: Amount::ZERO };
fn record(state: &State, definitions: &Definitions, id: &Id) -> Rule<SupplyRecord> {
    if definitions.is_new(id) {
        return Ok(NO_SUPPLY);
    }
    state.supply(id)?.ok_or(Stop::Fault(Fault::State("supply")))
}
/// The supplies a deal leaves: those of new assets, and of all it makes or destroys some of.
pub fn settle(state: &State, definitions: &Definitions, takes: &[Go]) -> Rule<Vec<(Id, SupplyRecord)>> {
    let mut all: Vec<(Id, SupplyRecord)> = definitions.brought().iter().map(|(id, _)| (*id, NO_SUPPLY)).collect();
    let made = takes.iter().filter_map(|t| t.mints.map(|of| (of.resource_id, t.n, true)));
    let gone = takes.iter().filter_map(|t| match t.to {
        To::Supply(of) => Some((of.resource_id, t.n, false)),
        To::One(_) => None,
    });
    for (id, n, is_made) in made.chain(gone) {
        let at = match all.iter().position(|(x, _)| *x == id) {
            Some(at) => at,
            None => {
                all.push((id, record(state, definitions, &id)?));
                all.len() - 1
            }
        };
        let s = &mut all[at].1;
        let sum = if is_made { &mut s.total_minted } else { &mut s.total_burned };
        *sum = sum.plus(Amount::from_u128(n)).or_refuse("supply:too_large")?;
    }
    for (id, s) in &mut all {
        // Whatever goes was there
        s.circulating = s.total_minted.minus(s.total_burned).ok_or(Stop::Fault(Fault::State("supply")))?;
        let max = definitions.get(id)?.and_then(|d| d.max_supply);
        require(s.circulating.is_u128() && max.is_none_or(|max| s.circulating <= max), "supply:too_large")?;
    }
    Ok(all)
}
