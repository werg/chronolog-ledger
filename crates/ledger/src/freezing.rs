//! Freezing (Spec 13 §6). Whoever defines an asset may say who can freeze what others have of it, once and for good, and its id tells that there is somebody.
//! Nothing that a frozen account has of the asset leaves it. The freezer can't take it either.
use crate::ids::{can_freeze, frozen_id, Id};
use crate::record;
use crate::rows::{Go, Row, Source, To};
use crate::state::{require, OrRefuse, Rule, State, Table, Topic};
use crate::supply::{self, Definitions, Supply};
use crate::intent::IntentBody;
use crate::topics::{How, Uses};
use alloc::vec::Vec;

pub const MAX_FREEZES: usize = 8;

record! {
    /// Freezes an account in an asset or releases it.
    Freeze {
        unit: Option<Id> = "unit",
        owner: Id = "owner",
        /// False: release it.
        freeze: bool = "freeze",
        /// The hash of a text that says why, and where to object. Nobody here reads it.
        reason: Id = "reason",
        resource_id: Id = "resourceId",
    }
}
impl Freeze {
    fn of(&self) -> Supply {
        Supply { resource_id: self.resource_id, unit: self.unit }
    }
    /// The topic it writes.
    pub fn at(&self) -> Id {
        frozen_id(&self.owner, &self.of().what())
    }
}
record! {
    /// Whose a laid row is, and what lies in it.
    Holder { owner: Id = "owner", resource_id: Id = "resourceId", }
}
record! {
    /// That somebody is frozen, as its topic keeps it.
    Frozen { at_ms: u64 = "atMs", owner: Id = "owner", reason: Id = "reason", resource_id: Id = "resourceId", }
}

/// The topics that say whether those are frozen from whom it takes, told from its bytes alone.
pub fn looked_at(b: &IntentBody) -> impl Iterator<Item = Id> + '_ {
    let own = b.rows.iter().filter_map(|r| match r {
        Source::Balance { owner, resource_id } => Some((owner, resource_id)),
        _ => None,
    });
    own.chain(b.holders.iter().map(|h| (&h.owner, &h.resource_id))).filter(|(_, what)| can_freeze(what)).map(|(owner, what)| frozen_id(owner, what))
}
/// The topics that freezing needs.
pub fn name(b: &IntentBody, uses: &mut Uses) {
    looked_at(b).for_each(|id| uses.note(Topic::Frozen(id), How::Read));
    for f in &b.freezes {
        uses.note(Topic::Frozen(f.at()), How::Write);
        uses.note(Topic::Asset(f.resource_id), How::Read);
    }
}
/// Stage 1: each of them once, and nobody named without need.
pub fn check_shapes(b: &IntentBody) -> Rule<()> {
    let twice = b.freezes.iter().enumerate().any(|(i, f)| b.freezes[..i].iter().any(|x| x.at() == f.at()));
    let holders = b.holders.iter().enumerate().all(|(i, h)| can_freeze(&h.resource_id) && !b.holders[..i].contains(h));
    require(!twice && holders, "freeze:malformed")
}
/// Nothing leaves a frozen account, and nothing is attached to what it has. What its owner had bound before is no longer in their hands.
pub fn check(state: &State, b: &IntentBody, rows: &[Row], takes: &[Go], today: u64) -> Rule<()> {
    for (i, (source, row)) in b.rows.iter().zip(rows).enumerate() {
        if source.supply().is_some() || !can_freeze(&row.what) {
            continue;
        }
        let named = matches!(source, Source::Balance { .. }) || b.holders.iter().any(|h| h.owner == row.owner && h.resource_id == row.what);
        require(named, "freeze:holder_not_named")?;
        let stays = |t: &Go| t.to == To::One(row.owner) && t.laid.is_none();
        let kept = row.is_bound(today) || takes.iter().filter(|t| t.row == i).all(stays);
        require(kept || !state.has(Topic::Frozen(frozen_id(&row.owner, &row.what)), Table::Frozen, &[])?, "asset:frozen")?;
    }
    Ok(())
}
/// What the transition freezes and releases: on the word of the asset's freezer, who signs it or is a thing that decides about all of it.
pub fn settle(state: &State, definitions: &Definitions, freezes: &[Freeze], decides: impl Fn(&Id) -> bool, at_ms: u64) -> Rule<Vec<(Id, Option<Frozen>)>> {
    let one = |f: &Freeze| {
        let freezer = supply::check(definitions, &f.of())?.freezer.or_refuse("freeze:not_freezable")?;
        require(decides(&freezer), "freeze:not_allowed")?;
        require(f.freeze || state.has(Topic::Frozen(f.at()), Table::Frozen, &[])?, "freeze:not_frozen")?;
        let row = Frozen { at_ms, owner: f.owner, reason: f.reason, resource_id: f.of().what() };
        Ok((f.at(), f.freeze.then_some(row)))
    };
    freezes.iter().map(one).collect()
}
