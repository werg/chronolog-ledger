//! A pool of two assets. Anybody trades one for the other at the price that what lies in it makes, or puts some in and takes it out again. Who has a part
//! in it has shares, which are an asset that the pool issues.
//!
//! What is done here is only to read the question and write the answer. What a share is worth, the base decides, whatever the terms say.
use contract::{choice, decode, record, Amount, Goes, Id, Look, No, Question, Yes, MALFORMED};
use pool::{leave, open, trade, Pool, Terms};

record! {
    /// What stands in its state.
    Book { of: Vec<Id> = "of", has: Vec<u64> = "has", share: Id = "share", shares: u64 = "shares", }
}
// `payee`: who gets what the pool lets go. Whoever brings something says it, and signs or is asked for that.
choice! { Wish {
    /// The first one brings both, and says which asset the shares are: one that the pool issues, defined in the same entry.
    Open = "open" { payee: Id = "payee", share: Id = "share", of: Vec<Id> = "assets", puts: Vec<u64> = "brings" },
    /// So much of one for at least so much of the other. `side`: which one they bring.
    Swap = "swap" { side: u32 = "side", least: u64 = "least", payee: Id = "payee", brings: u64 = "brings" },
    /// The part of everything for so many shares, which the entry destroys.
    Leave = "leave" { payee: Id = "payee", shares: u64 = "shares" },
    /// It begins, with nothing in it.
    Begin = "begin" {},
} }

const NOT_LET: No = No(3);
const TOO_LITTLE: No = No(4);

/// What was brought counts for one part in 332 less, which stays with everybody.
struct Swap { brings: usize }
impl Terms for Swap {
    fn answer(&self, pool: &Pool, puts: &Vec<u64>) -> Option<Vec<u64>> {
        let (i, o) = if self.brings == 0 { (0, 1) } else { (1, 0) };
        let x = puts[i] as u128 * 997;
        let out = pool.has[o] as u128 * x / (pool.has[i] as u128 * 1000 + x);
        let mut gets = vec![0, 0];
        gets[o] = u64::try_from(out).ok()?;
        Some(gets)
    }
}

contract::program!(answer);
fn answer(q: &Question) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let (at, book) = q.own::<Book>(b"book")?;
    let mut yes = Yes::default();
    let next = match (wish, book) {
        (Wish::Begin {}, None) => return Ok(yes),
        (Wish::Open { payee, of, share, puts }, None) => {
            let mine = q.defined.iter().any(|d| d.id == share && d.definition.issuer == q.me);
            if !mine || of.len() != 2 || puts.len() != 2 || of[0] == of[1] || puts[1] == 0 || of.contains(&share) {
                return Err(MALFORMED);
            }
            yes.want(of[0], puts[0].into());
            yes.want(of[1], puts[1].into());
            let pool = open(puts).ok_or(MALFORMED)?;
            yes.give(q.unmade(&share)?, pool.shares.into(), Goes::One { id: payee });
            Book { of, has: pool.has, share, shares: pool.shares }
        }
        (Wish::Swap { side, least, payee, brings }, Some(b)) => {
            let (i, o) = if side == 0 { (0, 1) } else { (1, 0) };
            let mut puts = vec![0, 0];
            puts[i] = brings;
            let (pool, gets) = trade(&Swap { brings: i }, Pool { has: b.has, shares: b.shares }, &puts).ok_or(NOT_LET)?;
            if gets[o] < least || gets[o] == 0 {
                return Err(TOO_LITTLE);
            }
            yes.want(b.of[i], brings.into());
            yes.give(q.mine(&b.of[o])?, gets[o].into(), Goes::One { id: payee });
            Book { of: b.of, has: pool.has, shares: pool.shares, share: b.share }
        }
        (Wish::Leave { payee, shares }, Some(b)) => {
            let share = b.share;
            let gone = q.takes.iter().filter(|t| t.to == Goes::Supply { unit: None, resource_id: share }).try_fold(Amount::ZERO, |sum, t| sum.plus(t.amount));
            if gone != Some(Amount::of(shares)) {
                return Err(MALFORMED);
            }
            let (pool, out) = leave(Pool { has: b.has, shares: b.shares }, shares).ok_or(NOT_LET)?;
            for (what, n) in b.of.iter().zip(out) {
                if n > 0 {
                    yes.give(q.mine(what)?, n.into(), Goes::One { id: payee });
                }
            }
            Book { of: b.of, has: pool.has, shares: pool.shares, share: b.share }
        }
        _ => return Err(MALFORMED),
    };
    yes.put(at, &next);
    Ok(yes)
}
