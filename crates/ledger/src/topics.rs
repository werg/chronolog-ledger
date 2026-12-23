//! What a transaction may touch, told from its bytes alone (Spec 14 §3): every topic it can reach, and what it does there. So whoever puts entries in order
//! knows which of them can go side by side, and needs no state for it.
use crate::cbor::place;
use crate::ids::{content_ref, row_id, Id};
use crate::kernel::ref_of_output;
use crate::rows::Source;
use crate::state::Topic;
use crate::types::{HeldRef, Identity, IntentBody, ReadOnlyRef};
use alloc::{collections::BTreeMap, vec::Vec};

/// How many topics a transaction may name. What names more is refused by its form, and needs none of them.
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
    /// The objects of this ledger that its evidence rests on.
    pub looks: Vec<HeldRef>,
    pub uses: Uses,
}
impl Named {
    /// What it says that makes no sense is left out here, and refused when it is judged.
    pub fn of(b: &IntentBody, looks: Vec<HeldRef>) -> Self {
        let (tx_id, programs) = (b.tx_id(), b.programs.iter().map(|p| content_ref(p)).collect::<Vec<_>>());
        let uses = Uses::of(b, &tx_id, &programs, &looks);
        Self { uses: if uses.iter().len() <= MAX_NAMED { uses } else { Uses::default() }, tx_id, programs, looks }
    }
}

/// The topics of one transaction, by name.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Uses(BTreeMap<Topic, How>);
impl Uses {
    fn of(b: &IntentBody, tx: &Id, brought: &[Id], looks: &[HeldRef]) -> Self {
        let mut all = Self::default();
        let mut note = |topic, how| {
            all.0.entry(topic).and_modify(|old| *old = if *old == how { how } else { How::Write }).or_insert(how);
        };
        let account = |id: &Id| Topic::Account(*id);
        note(account(&b.once.at), How::Write);
        for r in &b.inputs {
            note(r.topic(), How::Write);
        }
        for r in &b.refs {
            if let ReadOnlyRef::Object { object } = r {
                note(object.topic(), How::Read);
            }
        }
        for r in looks {
            note(r.topic(), How::Read);
        }
        for w in &b.withdrawals {
            note(account(&w.principal), How::Write);
        }
        for r in &b.rows {
            note(
                match r {
                    Source::Balance { owner, .. } => account(owner),
                    Source::Row { id } => Topic::Row(*id),
                },
                How::Write,
            );
        }
        for (i, t) in b.takes.iter().enumerate() {
            note(if t.laid.is_some() { Topic::Row(row_id(tx, place(i))) } else { account(&t.to) }, How::Add);
        }
        // What it brings itself need not be read
        for id in brought {
            note(Topic::Program(*id), How::Add);
        }
        let named = b.definitions.iter().filter_map(|d| d.policy).map(|p| p.0).chain(b.outputs.iter().filter_map(|o| o.ownership.program().copied()));
        for id in named.chain(b.guards.iter().copied()).filter(|id| !brought.contains(id)) {
            note(Topic::Program(id), How::Read);
        }
        for d in &b.definitions {
            let id = d.id();
            note(Topic::Asset(id), How::Write);
            note(Topic::Supply(id), How::Write);
        }
        for (j, o) in b.outputs.iter().enumerate() {
            let Ok(r) = ref_of_output(b, tx, j) else { continue };
            let to = o.ownership.holder(&r.object_id).map_or(Topic::Object(r.object_id), Topic::Account);
            let stays = matches!(o.identity, Identity::Successor { input } if b.inputs.get(input as usize).is_some_and(|r| r.topic() == to));
            if !stays {
                note(to, How::Add);
            }
            if let Some(c) = o.capability.as_ref().filter(|_| o.identity == Identity::Fresh {}) {
                // One that is passed on rests on those before it
                note(account(&c.giver), if c.lineage.is_empty() { How::Add } else { How::Write });
            }
        }
        for d in &b.deltas {
            note(Topic::Asset(d.entry.resource_id), How::Read);
            note(Topic::Supply(d.entry.resource_id), How::Write);
        }
        let used = b.uses.iter().map(|u| &u.capability).chain(b.deltas.iter().filter_map(|d| d.capability.as_ref()));
        for giver in used.map(|c| &c.giver).chain(b.revocations.iter().map(|r| &r.giver)) {
            note(account(giver), How::Write);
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
