//! What a transaction may touch, told from its bytes alone (Spec 14 §3): every topic it can reach, and what it does there. So whoever puts entries in order
//! knows which of them can go side by side, and needs no state for it.
use crate::cbor::place;
use crate::ids::{content_ref, object_principal, row_id, Id};
use crate::kernel::ref_of_output;
use crate::rows::{Goes, Source};
use crate::state::Topic;
use crate::supply::Supply;
use crate::types::{HeldRef, Identity, IntentBody, ReadOnlyRef, Target, TargetKind};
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

/// What a transaction makes or destroys some of.
pub fn supplies(b: &IntentBody) -> impl Iterator<Item = Supply> + '_ {
    b.rows.iter().filter_map(Source::supply).chain(b.takes.iter().filter_map(|t| t.to.supply()))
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
        for x in &b.inputs {
            note(x.object.topic(), How::Write);
        }
        for r in &b.refs {
            match r {
                ReadOnlyRef::Object { object } => note(object.topic(), How::Read),
                // A contract that takes by an import marks it as used up beside its account, also where the value comes from elsewhere
                ReadOnlyRef::Import { target: Target { kind: TargetKind::Take, index }, .. } => {
                    if let Some(t) = b.takes.get(*index as usize) {
                        note(account(&t.by), How::Write);
                    }
                }
                _ => {}
            }
        }
        for r in looks {
            note(r.topic(), How::Read);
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
                Goes::Output { index } => {
                    if let Some(Ok(r)) = b.outputs.get(*index as usize).map(|_| ref_of_output(b, tx, *index as usize)) {
                        note(account(&object_principal(&r.object_id)), How::Add);
                    }
                }
                Goes::Supply { .. } => {}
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
        let named = b.definitions.iter().filter_map(|d| d.program).chain(b.outputs.iter().filter_map(|o| o.ownership.program().copied()));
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
            let stays = matches!(o.identity, Identity::Successor { input } if b.inputs.get(input as usize).is_some_and(|x| x.object.topic() == to));
            if !stays {
                note(to, How::Add);
            }
            if let Some(c) = o.capability.as_ref().filter(|_| o.identity == Identity::Fresh {}) {
                // One that is passed on rests on those before it
                note(account(&c.giver), if c.lineage.is_empty() { How::Add } else { How::Write });
            }
        }
        for giver in b.uses.iter().map(|u| &u.capability.giver).chain(b.revocations.iter().map(|r| &r.giver)) {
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
