//! Freezing (Spec 13 §6, Spec 05 §1, Spec 03 §2.2): owned exclusively by the rules under `frozen/<id>`.
use book::ids::{can_freeze, frozen_id, hex, unhex, Id};
use book::record;
use book::gives::Source;
use book::state::{refuse, require, Rule};
use book::supply::Supply;
use book::types::{
    BookInput, BookToRules, CheckFreeze, LeftHolder, FREEZE_NOT_ALLOWED, FREEZE_NOT_FREEZABLE, FREEZE_OK,
    FREEZE_UNKNOWN_RESOURCE, FREEZE_WRONG_KIND,
};
use alloc::{collections::BTreeMap, string::String, vec::Vec};

pub const MAX_FREEZES: usize = 8;
pub const FROZEN_PREFIX: &str = "frozen/";
pub const FROZEN_ROW: &str = "frozen";

record! {
    /// Freezes an account in an asset or releases it.
    Freeze {
        unit: Option<Id> = "unit",
        owner: Id = "owner",
        /// False: release it.
        freeze: bool = "freeze",
        /// Hash of text explaining why and where to object.
        reason: Id = "reason",
        resource_id: Id = "resourceId",
    }
}
impl Freeze {
    pub fn of(&self) -> Supply {
        Supply { resource_id: self.resource_id, unit: self.unit }
    }
    pub fn at(&self) -> Id {
        frozen_id(&self.owner, &self.of().what())
    }
    pub fn check_req(&self) -> CheckFreeze {
        CheckFreeze { unit: self.unit, resource_id: self.resource_id }
    }
}

record! {
    /// That somebody is frozen in an asset, stored at `frozen/<id>` under row `"frozen"`.
    Frozen { at_ms: u64 = "atMs", owner: Id = "owner", reason: Id = "reason", resource_id: Id = "resourceId", }
}

pub fn topic_name(id: &Id) -> String {
    [FROZEN_PREFIX, &hex(id)].concat()
}
pub fn parse_topic(name: &str) -> Option<Id> {
    unhex(name.strip_prefix(FROZEN_PREFIX)?)
}

/// Read-only view of `frozen/<id>` presence for the rules.
pub trait FrozenState {
    fn is_frozen(&self, id: &Id) -> Rule<bool>;
}

/// Collect `frozen/<id>` topic uses (`"read"` or `"write"`) for `Own` and `BookInput.deal.from`.
pub fn topic_uses(own: &crate::types::Own, input: &BookInput) -> BTreeMap<Id, &'static str> {
    let mut uses: BTreeMap<Id, &'static str> = BTreeMap::new();
    for r in &input.deal.from {
        if let Source::Account { owner, resource_id } = r {
            if can_freeze(resource_id) {
                uses.entry(frozen_id(owner, resource_id)).or_insert("read");
            }
        }
    }
    for f in &own.freezes {
        uses.insert(f.at(), "write");
    }
    uses
}

/// Stage 1: shape check of `Own.freezes`, and that `book.freeze_assets` declares the exact sorted unique asset set.
pub fn check_shapes(own: &crate::types::Own, input: &BookInput) -> Rule<()> {
    require(own.freezes.len() <= MAX_FREEZES, "bounds:exceeded")?;
    let twice = own.freezes.iter().enumerate().any(|(i, f)| own.freezes[..i].iter().any(|x| x.at() == f.at()));
    let mut expected: Vec<Id> = own.freezes.iter().map(|f| f.resource_id).collect();
    expected.sort();
    expected.dedup();
    require(!twice && input.freeze_assets == expected, "freeze:malformed")
}

/// Settle freezing after `book` returned `BookToRules`: refuse if something left a frozen account in that asset,
/// or if any freeze request failed authorization/state checks; else return the `frozen/<id>` updates to write.
pub fn settle(
    state: &impl FrozenState,
    own: &crate::types::Own,
    up: &BookToRules,
    at_ms: u64,
) -> Rule<Vec<(Id, Option<Frozen>)>> {
    // 1. What left went from where the deal gives from, so its topic `frozen/<id>` is among those read.
    for LeftHolder { at, of } in &up.left {
        require(!state.is_frozen(&frozen_id(at, of))?, "asset:frozen")?;
    }
    // 2. Check each freeze authorization verdict from `book` and produce writes.
    require(up.freezes.len() == own.freezes.len(), "freeze:malformed")?;
    let mut updates = Vec::with_capacity(own.freezes.len());
    for (f, verdict) in own.freezes.iter().zip(up.freezes.iter().copied()) {
        match verdict {
            FREEZE_OK => {}
            FREEZE_NOT_FREEZABLE => return refuse("freeze:not_freezable"),
            FREEZE_NOT_ALLOWED => return refuse("freeze:not_allowed"),
            FREEZE_UNKNOWN_RESOURCE => return refuse("supply:unknown_resource"),
            FREEZE_WRONG_KIND => return refuse("supply:wrong_kind"),
            _ => return refuse("freeze:malformed"),
        }
        if !f.freeze {
            require(state.is_frozen(&f.at())?, "freeze:not_frozen")?;
        }
        let row = Frozen { at_ms, owner: f.owner, reason: f.reason, resource_id: f.of().what() };
        updates.push((f.at(), f.freeze.then_some(row)));
    }
    Ok(updates)
}
