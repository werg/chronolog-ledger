//! Freezing (Spec 13 §6, Spec 05 §1, Spec 03 §2.2): owned exclusively by the rules under `frozen/<id>`.
use book::ids::{can_freeze, frozen_id, hex, unhex, Id};
use book::record;
use book::rows::{Source, MAX_ROWS};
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
    /// Declares a freezable `(owner, asset)` of a laid row that may leave in this entry.
    Holder { owner: Id = "owner", resource_id: Id = "resourceId", }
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

/// Collect `frozen/<id>` topic uses (`"read"` or `"write"`) for `Own` and `BookInput.deal.rows`.
pub fn topic_uses(own: &crate::types::Own, input: &BookInput) -> BTreeMap<Id, &'static str> {
    let mut uses: BTreeMap<Id, &'static str> = BTreeMap::new();
    for r in &input.deal.rows {
        if let Source::Balance { owner, resource_id } = r {
            if can_freeze(resource_id) {
                uses.entry(frozen_id(owner, resource_id)).or_insert("read");
            }
        }
    }
    for h in &own.holders {
        if can_freeze(&h.resource_id) {
            uses.entry(frozen_id(&h.owner, &h.resource_id)).or_insert("read");
        }
    }
    for f in &own.freezes {
        uses.insert(f.at(), "write");
    }
    uses
}

/// Stage 1: shape check of `Own.freezes` and `Own.holders`, and that `book` declared every freeze asset read.
pub fn check_shapes(own: &crate::types::Own, input: &BookInput) -> Rule<()> {
    require(own.freezes.len() <= MAX_FREEZES && own.holders.len() <= MAX_ROWS, "bounds:exceeded")?;
    let twice = own.freezes.iter().enumerate().any(|(i, f)| own.freezes[..i].iter().any(|x| x.at() == f.at()));
    let holders = own.holders.iter().enumerate().all(|(i, h)| can_freeze(&h.resource_id) && !own.holders[..i].contains(h));
    let assets_declared = own.freezes.iter().all(|f| input.freeze_assets.contains(&f.resource_id));
    require(!twice && holders && assets_declared, "freeze:malformed")
}

/// Settle freezing after `book` returned `BookToRules`: refuse if any left holder was unnamed or frozen,
/// or if any freeze request failed authorization/state checks; else return the `frozen/<id>` updates to write.
pub fn settle(
    state: &impl FrozenState,
    own: &crate::types::Own,
    input: &BookInput,
    up: &BookToRules,
    at_ms: u64,
) -> Rule<Vec<(Id, Option<Frozen>)>> {
    // 1. Every left freezable holder must have been declared (as balance source or in `own.holders`) and not frozen.
    for LeftHolder { owner, asset } in &up.left {
        let from_balance = input
            .deal
            .rows
            .iter()
            .any(|r| matches!(r, Source::Balance { owner: o, resource_id: a } if o == owner && a == asset));
        let from_holder = own.holders.iter().any(|h| h.owner == *owner && h.resource_id == *asset);
        require(from_balance || from_holder, "freeze:holder_not_named")?;
        require(!state.is_frozen(&frozen_id(owner, asset))?, "asset:frozen")?;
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
