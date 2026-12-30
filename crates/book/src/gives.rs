//! Gives and wants: a deal is a list of gives out of accounts, said by those who sign and by the programs of the accounts that are asked, and of wants. All count,
//! or none.
//!
//! What is decided here is `Strike.Ok` of `formal/lean/ChronologLedger/Strike.lean`, about which the laws are proved: nothing is made or lost, nothing leaves an
//! account but by its own word, and everybody gets what was asked for them. `conformance/give-scenarios.ts` compares the two.
use crate::ids::{asset_principal, Amount, Id};
use crate::state::{require, OrRefuse, Rule, State};
use crate::supply::{self, Definitions, Supply};
use crate::types::Deal;
use crate::{choice, record};
use alloc::{collections::BTreeMap, vec::Vec};
use book_strike::Move;

pub const MAX_FROM: usize = 32;
pub const MAX_GIVES: usize = 32;
pub const MAX_WANTS: usize = 16;

choice! {
    /// Where a deal gives from: an account in one asset, or what there isn't yet of an asset, or of one unit of a collection. A give from that makes it.
    Source {
        Account = "account" { owner: Id = "owner", resource_id: Id = "resourceId" },
        Supply = "supply" { unit: Option<Id> = "unit", resource_id: Id = "resourceId" },
    }
}
impl Source {
    pub fn supply(&self) -> Option<Supply> {
        match self {
            Self::Supply { unit, resource_id } => Some(Supply { resource_id: *resource_id, unit: *unit }),
            Self::Account { .. } => None,
        }
    }
}
choice! {
    /// Where a give goes: to an account, or back to the supply, which destroys it.
    To {
        Account = "account" { owner: Id = "owner" },
        Supply = "supply" { unit: Option<Id> = "unit", resource_id: Id = "resourceId" },
    }
}
impl To {
    pub fn supply(&self) -> Option<Supply> {
        match self {
            Self::Supply { unit, resource_id } => Some(Supply { resource_id: *resource_id, unit: *unit }),
            Self::Account { .. } => None,
        }
    }
    /// Whose it is then. What went back to a supply is nobody's any more.
    pub fn owner(&self) -> Id {
        match self {
            Self::Account { owner } => *owner,
            Self::Supply { resource_id, .. } => asset_principal(resource_id),
        }
    }
}
record! {
    /// So much goes out of one of those the deal gives from (`from`: its place there). `owed`: it is theirs already, such as what comes back to them: it arrives
    /// like any other money, and pays for nothing that is asked for them here.
    Give { to: To = "to", from: u32 = "from", owed: bool = "owed", amount: Amount = "amount", }
}
record! {
    /// What somebody has to get from others in all. Anybody may be wanted for: all that it can do is to refuse.
    Want { of: Id = "of", to: Id = "to", amount: Amount = "amount", }
}

/// What lies where the deal gives from, as it was before: whose, of what, how much.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Held {
    pub owner: Id,
    pub what: Id,
    pub n: u128,
}

/// Whether an amount is one: something, and no more than there can be of anything.
pub fn some(n: &Amount) -> bool {
    *n > Amount::ZERO && n.is_u128()
}

/// Stage 1: every source once, and every give and want of something.
pub fn check_shapes(d: &Deal) -> Rule<()> {
    let give = |g: &Give| {
        d.from.get(g.from as usize).is_some_and(|from| some(&g.amount) && (g.to.supply().is_none() || from.supply().is_none() && !g.owed))
    };
    let ok = !d.from.iter().enumerate().any(|(i, x)| d.from[..i].contains(x)) && d.gives.iter().all(give) && d.wants.iter().all(|w| some(&w.amount));
    require(ok, "deal:malformed")
}

/// Stage 3 (`admit`): check that every supply source and every signer burn names a known asset of the right kind,
/// without reading account balances (which can never refuse and are read once in `settle`).
pub fn check_sources(definitions: &Definitions, d: &Deal) -> Rule<()> {
    for source in &d.from {
        if let Some(of) = source.supply() {
            supply::check(definitions, &of)?;
        }
    }
    for g in &d.gives {
        if let Some(gone) = g.to.supply() {
            supply::check(definitions, &gone)?;
            let what = match d.from.get(g.from as usize).or_refuse("deal:malformed")? {
                Source::Account { resource_id, .. } => *resource_id,
                Source::Supply { resource_id, unit } => Supply { resource_id: *resource_id, unit: *unit }.what(),
            };
            require(what == gone.what(), "supply:wrong_asset")?;
        }
    }
    Ok(())
}

/// What lies where the deal gives from, with what the signers destroy checked against it.
pub fn load(state: &State, definitions: &Definitions, d: &Deal) -> Rule<Vec<Held>> {
    let of = |source: &Source| match source {
        Source::Supply { unit, resource_id } => supply::unmade(state, definitions, &Supply { resource_id: *resource_id, unit: *unit }),
        Source::Account { owner, resource_id } => Ok(Held { owner: *owner, what: *resource_id, n: state.balance(owner, resource_id)?.amount.low() }),
    };
    let held: Vec<Held> = d.from.iter().map(of).collect::<Rule<_>>()?;
    for g in &d.gives {
        if let Some(gone) = g.to.supply() {
            supply::check(definitions, &gone)?;
            require(held.get(g.from as usize).or_refuse("deal:malformed")?.what == gone.what(), "supply:wrong_asset")?;
        }
    }
    Ok(held)
}

/// By who gets it and of what. None is more than there can be of anything.
#[derive(Default)]
struct Sums(BTreeMap<(Id, Id), Option<u128>>);
impl Sums {
    fn add(&mut self, to: Id, of: Id, n: u128) {
        let sum = self.0.entry((to, of)).or_insert(Some(0));
        *sum = sum.and_then(|sum| sum.checked_add(n));
    }
}

/// Judges a deal: all that is given is there, and everybody gets what was wanted for them, from others. What is left in each of the sources.
/// That whoever gives has said so, somebody else has looked at.
pub fn strike(held: &[Held], wants: &[Want], gives: &[Give]) -> Rule<Vec<u128>> {
    let amounts: Vec<u128> = held.iter().map(|h| h.n).collect();
    let moves: Vec<Move> = gives.iter().map(|g| Move { from: g.from as usize, n: g.amount.low() }).collect();
    let left = book_strike::strike_moves(&amounts, &moves).or_refuse("deal:too_little")?;
    let mut paid = Sums::default();
    for g in gives {
        let from = &held[g.from as usize];
        if book_strike::counts(g.to.owner() == from.owner, g.owed) {
            paid.add(g.to.owner(), from.what, g.amount.low());
        }
    }
    let mut due = Sums::default();
    for w in wants {
        due.add(w.to, w.of, w.amount.low());
    }
    let obligations: Vec<book_strike::Obligation> = due
        .0
        .iter()
        .map(|(what, d)| {
            let p = paid.0.get(what).copied().unwrap_or(Some(0));
            book_strike::Obligation { due_ok: d.is_some(), due: d.unwrap_or(0), paid_ok: p.is_some(), paid: p.unwrap_or(0) }
        })
        .collect();
    require(book_strike::all_covered(&obligations), "deal:underpaid")?;
    Ok(left)
}
