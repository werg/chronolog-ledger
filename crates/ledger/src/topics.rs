//! What a transaction may touch, told from its bytes alone (Spec 14 §3): every topic it can reach, and what it does there. So whoever puts entries in order
//! knows which of them can go side by side, and needs no state for it.
use crate::cbor::place;
use crate::ask::{laid_place, thing_of, MAX_OF_ASK};
use crate::findings::StateAt;
use crate::ids::{content_ref, row_id, thing_id, Id};
use crate::rows::{Goes, Source};
use crate::state::Topic;
use crate::supply::Supply;
use crate::types::IntentBody;
use alloc::{collections::BTreeMap, vec::Vec};

/// How many topics a transaction may name. What names more is refused, and needs none of them.
const MAX_NAMED: usize = 512;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum How {
    /// The outcome may rest on what is there.
    Read,
    /// Something is put there, and nothing rests on what was there before.
    Add,
    /// Both, or something there changes.
    Write,
}
impl How {
    pub fn name(self) -> &'static str {
        match self {
            Self::Read => "read",
            Self::Add => "add",
            Self::Write => "write",
        }
    }
}

/// What follows from a transaction alone, worked out once for all who need it: most of that is hashing.
pub struct Named {
    pub tx_id: Id,
    /// The programs it brings, in its order.
    pub programs: Vec<Id>,
    /// The rows of this ledger that its evidence rests on.
    pub looks: Vec<StateAt>,
    pub uses: Uses,
}
impl Named {
    /// What it says that makes no sense is left out here, and refused when it is judged.
    pub fn of(b: &IntentBody, looks: Vec<StateAt>) -> Self {
        let (tx_id, programs) = (b.tx_id(), b.programs.iter().map(|p| content_ref(p)).collect::<Vec<_>>());
        let uses = Uses::of(b, &tx_id, &programs, &looks);
        Self { uses: if uses.iter().len() <= MAX_NAMED { uses } else { Uses::default() }, tx_id, programs, looks }
    }
}

/// What a transaction makes or destroys some of.
pub fn supplies(b: &IntentBody) -> impl Iterator<Item = Supply> + '_ {
    b.rows.iter().filter_map(Source::supply).chain(b.takes.iter().filter_map(|t| t.to.supply()))
}
/// The topics of one transaction, by name.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Uses(BTreeMap<Topic, How>);
impl Uses {
    fn of(b: &IntentBody, tx: &Id, brought: &[Id], looks: &[StateAt]) -> Self {
        let mut all = Self::default();
        let mut note = |topic, how| {
            all.0.entry(topic).and_modify(|old| *old = if *old == how { how } else { How::Write }).or_insert(how);
        };
        let account = |id: &Id| Topic::Account(*id);
        note(account(&b.once.at), How::Write);
        for (thing, _) in looks {
            note(account(thing), How::Read);
        }
        for r in &b.rows {
            match r {
                Source::Balance { owner, .. } => note(account(owner), How::Write),
                Source::Row { id } => note(Topic::Row(*id), How::Write),
                Source::Supply { .. } => {}
            }
        }
        for (i, t) in b.takes.iter().enumerate() {
            match &t.to {
                _ if t.laid.is_some() => note(Topic::Row(row_id(tx, place(i))), How::Add),
                Goes::One { id } => note(account(id), How::Add),
                Goes::Ask { index } => note(account(&thing_id(tx, *index)), How::Add),
                Goes::Supply { .. } => {}
            }
        }
        for (i, x) in b.asks.iter().enumerate() {
            let me = thing_of(x, tx, i);
            note(account(&me), How::Write);
            for at in x.reads.iter().filter_map(|r| r.at) {
                note(account(&at), How::Read);
            }
            for p in &x.pays {
                note(account(&p.to.unwrap_or(me)), How::Add);
            }
            // No more than its form allows
            for j in 0..(x.lays as usize).min(MAX_OF_ASK) {
                note(Topic::Row(row_id(tx, laid_place(i, j))), How::Add);
            }
        }
        for Supply { resource_id, .. } in supplies(b) {
            note(Topic::Asset(resource_id), How::Read);
            note(Topic::Supply(resource_id), How::Write);
        }
        // What it brings itself need not be read
        for id in brought {
            note(Topic::Program(*id), How::Add);
        }
        for id in b.asks.iter().map(|x| x.program).filter(|id| !brought.contains(id)) {
            note(Topic::Program(id), How::Read);
        }
        for d in &b.definitions {
            let id = d.id();
            note(Topic::Asset(id), How::Write);
            note(Topic::Supply(id), How::Write);
        }
        all
    }
    pub fn how(&self, topic: &Topic) -> Option<How> {
        self.0.get(topic).copied()
    }
    /// Whether its state is needed to judge the transaction.
    pub fn sees(&self, topic: &Topic) -> bool {
        matches!(self.how(topic), Some(How::Read | How::Write))
    }
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&Topic, How)> {
        self.0.iter().map(|(topic, how)| (topic, *how))
    }
}
