//! What a transaction may touch, told from its bytes alone (Spec 14 §3): every topic it can reach, and what it does there. So whoever puts entries in order
//! knows which of them can go side by side, and needs no state for it.
use crate::cbor::place;
use crate::ask::{laid_place, thing_of, MAX_OF_ASK};
use crate::fees::{Fees, Pays};
use crate::findings::StateAt;
use crate::freezing::looked_at;
use crate::ids::{admitted_id, content_ref, lane_row_id, row_id, thing_id, Id};
use crate::rows::{Goes, Source, MAX_LANES};
use crate::state::Topic;
use crate::supply::Supply;
use crate::types::IntentBody;
use alloc::{collections::{BTreeMap, BTreeSet}, string::String, vec::Vec};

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
    pub fn of(b: &IntentBody, looks: Vec<StateAt>, paid: Option<(&Fees, &Pays)>) -> Self {
        let (tx_id, programs) = (b.tx_id(), b.programs.iter().map(|p| content_ref(p)).collect::<Vec<_>>());
        let uses = Uses::of(b, &tx_id, &programs, &looks, paid);
        Self { uses: if uses.iter().len() <= MAX_NAMED { uses } else { Uses::default() }, tx_id, programs, looks }
    }
}

/// What a transaction makes or destroys some of.
pub fn supplies(b: &IntentBody) -> impl Iterator<Item = Supply> + '_ {
    b.rows.iter().filter_map(Source::supply).chain(b.takes.iter().filter_map(|t| t.to.supply()))
}
/// The topics of one transaction, by name.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Uses {
    all: BTreeMap<Topic, How>,
    /// The things it asks.
    asked: BTreeSet<Id>,
    /// Other accounts whose state it looks at.
    looked: BTreeSet<Id>,
}
/// One of these topics as whoever puts entries in order has to know it (Chronolog's docs/BATCH_PROGRAMS.md).
pub struct Told {
    pub name: String,
    pub how: &'static str,
    /// It comes next there only once it stands in what it writes in earlier turns.
    pub turn: u64,
}
impl Uses {
    fn of(b: &IntentBody, tx: &Id, brought: &[Id], looks: &[StateAt], paid: Option<(&Fees, &Pays)>) -> Self {
        let mut all = Self {
            asked: b.asks.iter().enumerate().map(|(i, x)| thing_of(x, tx, i)).collect(),
            looked: looks.iter().map(|(thing, _)| *thing).chain(b.asks.iter().flat_map(|x| x.reads.iter().filter_map(|r| r.at))).collect(),
            ..Self::default()
        };
        let mut note = |topic, how| {
            all.all.entry(topic).and_modify(|old| *old = if *old == how { how } else { How::Write }).or_insert(how);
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
        for id in looked_at(b) {
            note(Topic::Frozen(id), How::Read);
        }
        for f in &b.freezes {
            note(Topic::Frozen(f.at()), How::Write);
            note(Topic::Asset(f.resource_id), How::Read);
        }
        for (i, t) in b.takes.iter().enumerate() {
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
                    Goes::Ask { index } => note(account(&thing_id(tx, *index)), How::Add),
                    Goes::Supply { .. } => {}
                }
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
            for laws in x.laws.iter().chain(&x.next_laws) {
                note(Topic::Admitted(admitted_id(laws, &x.own_program())), How::Read);
                for id in brought {
                    note(Topic::Admitted(admitted_id(laws, id)), How::Read);
                }
            }
        }
        for act in &b.admissions {
            note(Topic::Admitted(act.target()), How::Write);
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
        if let Some((fees, pays)) = paid {
            note(account(pays.payer()), How::Write);
            note(account(&fees.to), How::Add);
            if let Some(member) = pays.member(fees) {
                note(account(&pays.by), How::Write);
                note(member, How::Write);
            }
        }
        all
    }
    pub fn how(&self, topic: &Topic) -> Option<How> {
        self.all.get(topic).copied()
    }
    /// Whether its state is needed to judge the transaction.
    pub fn sees(&self, topic: &Topic) -> bool {
        matches!(self.how(topic), Some(How::Read | How::Write))
    }
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&Topic, How)> {
        self.all.iter().map(|(topic, how)| (topic, *how))
    }
    /// In the order of their names. First come the accounts of its signers and whoever pays, then the things it asks one after the other, so that no two wait for each other, and
    /// then all else together: what can't go through keeps nobody else waiting. So whoever names the seat of somebody else holds up only themselves.
    ///
    /// Programs and assets never change once they are there (`fixed`). Whoever has enough has enough with more as well (`spend`), but what a thing does with more, or
    /// whoever looks at an account, nobody can say beforehand.
    pub fn told(&self) -> impl Iterator<Item = Told> + '_ {
        self.iter().map(|(topic, how)| {
            let how = match (topic, how) {
                (_, How::Add) => "add",
                (Topic::Asset(_) | Topic::Program(_), How::Read) => "fixed",
                (_, How::Read) => "read",
                (Topic::Account(id), How::Write) if self.asked.contains(id) || self.looked.contains(id) => "write",
                (_, How::Write) => "spend",
            };
            let turn = match topic {
                _ if !matches!(how, "write" | "spend") => 0,
                Topic::Account(id) => self.asked.iter().position(|asked| asked == id).map_or(0, |i| i + 1),
                _ => self.asked.len() + 1,
            };
            Told { name: topic.name(), how, turn: turn as u64 }
        })
    }
}
