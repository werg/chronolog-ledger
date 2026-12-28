//! What topics below `book` a `Deal` touches, determined from its bytes alone (Spec 14 §3, Spec 05 §1).
use crate::ask::{laid_place, MAX_OF_ASK};
use crate::cbor::place;
use crate::ids::{lane_row_id, row_id, Id};
use crate::rows::{Goes, Source, MAX_LANES};
use crate::state::Topic;
use crate::supply::Supply;
use crate::types::{BookInput, Deal, TopicUse};
use alloc::collections::{BTreeMap, BTreeSet};

/// Maximum topics a single transaction may touch.
pub const MAX_NAMED: usize = 512;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum How {
    Read,
    Add,
    Write,
}

/// Supplies touched by a `Deal` (mints and burns).
pub fn supplies<'a>(d: &'a Deal) -> impl Iterator<Item = Supply> + 'a {
    d.rows.iter().filter_map(Source::supply).chain(d.takes.iter().filter_map(|t| t.to.supply()))
}

/// The topics below `book` that a `Deal` reads, adds to, or writes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Uses {
    all: BTreeMap<Topic, How>,
    asked: BTreeSet<Id>,
    looked: BTreeSet<Id>,
}

impl Uses {
    pub fn note(&mut self, topic: Topic, how: How) {
        self.all.entry(topic).and_modify(|old| *old = if *old == how { how } else { How::Write }).or_insert(how);
    }

    /// Topics the money book itself reads, writes, or adds to for `deal` (plus `state/<at>` for reads of others).
    /// Note: asked accounts' own `state/<id>` topics are declared in `bound.asks`, NOT in book's own `uses`, unless
    /// also read by another ask (`reads`) or changed by `changes`.
    pub fn of(d: &Deal, tx: &Id) -> Self {
        let mut all = Self {
            asked: d.asks.iter().map(|x| x.at).collect(),
            looked: d.asks.iter().flat_map(|x| x.reads.iter().map(|r| r.at)).collect(),
            ..Self::default()
        };
        let mut note = |topic, how| all.note(topic, how);
        let account = |id: &Id| Topic::Account(*id);
        note(account(&d.once.at), How::Write);
        for r in &d.rows {
            match r {
                Source::Balance { owner, .. } => note(account(owner), How::Write),
                Source::Row { id } => note(Topic::Row(*id), How::Write),
                Source::Supply { .. } => {}
            }
        }
        for (i, t) in d.takes.iter().enumerate() {
            if let Some(l) = &t.laid {
                match l.lanes {
                    Some(k) => {
                        for lane in 0..k.min(MAX_LANES) {
                            note(Topic::Row(lane_row_id(tx, place(i), lane)), How::Add);
                        }
                    }
                    None => note(Topic::Row(row_id(tx, place(i))), How::Add),
                }
            } else {
                match &t.to {
                    Goes::One { id } => note(account(id), How::Add),
                    Goes::Supply { .. } => {}
                }
            }
        }
        for (i, x) in d.asks.iter().enumerate() {
            // What an ask reads of another account comes from `state/<at>`
            for r in &x.reads {
                note(Topic::State(r.at), How::Read);
            }
            for p in &x.pays {
                note(account(&p.to.unwrap_or(x.at)), How::Add);
            }
            for j in 0..(x.lays as usize).min(MAX_OF_ASK) {
                note(Topic::Row(row_id(tx, laid_place(i, j))), How::Add);
            }
        }
        for Supply { resource_id, .. } in supplies(d) {
            note(Topic::Asset(resource_id), How::Read);
            note(Topic::Supply(resource_id), How::Write);
        }
        for def in &d.definitions {
            let id = def.id();
            note(Topic::Asset(id), How::Write);
            note(Topic::Supply(id), How::Write);
        }
        all
    }

    /// Topics touched by a full `BookInput` (including extra read assets for freeze checks and write accounts for program changes).
    pub fn of_input(input: &BookInput, tx: &Id) -> Self {
        let mut all = Self::of(&input.deal, tx);
        for asset in &input.freeze_assets {
            all.note(Topic::Asset(*asset), How::Read);
        }
        for thing in &input.changes {
            all.note(Topic::State(*thing), How::Write);
        }
        all
    }

    /// How many topics a step touches in all, those of the contracts that are asked among them.
    pub fn count(&self) -> usize {
        self.all.len() + self.asked.iter().filter(|id| !self.all.contains_key(&Topic::State(**id))).count()
    }
    pub fn how(&self, topic: &Topic) -> Option<How> {
        self.all.get(topic).copied()
    }
    pub fn sees(&self, topic: &Topic) -> bool {
        matches!(self.how(topic), Some(How::Read | How::Write))
    }
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&Topic, How)> {
        self.all.iter().map(|(topic, how)| (topic, *how))
    }
    /// In topic-name order, with `fixed` / `spend` / `add` / `read` / `write` and ordering turns.
    pub fn told(&self) -> impl Iterator<Item = TopicUse> + '_ {
        self.iter().map(|(topic, how)| {
            let how = match (topic, how) {
                (_, How::Add) => "add",
                (Topic::Asset(_), How::Read) => "fixed",
                (_, How::Read) => "read",
                (Topic::Account(id), How::Write) if self.asked.contains(id) || self.looked.contains(id) => "write",
                (Topic::State(_), How::Write) => "write",
                (_, How::Write) => "spend",
            };
            let turn = match topic {
                _ if !matches!(how, "write" | "spend") => 0,
                Topic::Account(id) => self.asked.iter().position(|asked| asked == id).map_or(0, |i| i + 1),
                _ => self.asked.len() + 1,
            };
            TopicUse { name: topic.name().into(), how: how.into(), turn: turn as u64 }
        })
    }
}
