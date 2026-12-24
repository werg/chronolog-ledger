//! Keeps an asset here while claims on it go about on another ledger (`claims`). It pays what is given back there.
//!
//! The way out. When the other ledger goes silent, anybody can start closing the vault. For `wait_ms` anybody can show it a later state than it knows; one from
//! after closing began opens it again. Without one it is closed for good, and the latest state it was shown is the last: whoever has claims in that is paid, so
//! are those who left in it, and a deposit that it hadn't let in goes back. Nobody needs the other ledger for this, only a copy of its last state.
//! - Whatever is paid from a state shows that one too. So the last is never older than any that was paid from, and there is enough for all of them.
//! - Somebody has to look here once every `wait_ms`, or an old state can win.
//! - Claims that a contract over there holds can't be taken out like this.
//! - It is for a ledger that stopped. A committee that goes on signing can keep the vault open while it leaves out somebody's exit.
use bridge::{row_of, said, shown, Deposit, Exit, Peer, Shown, Word, IN, NOT_CLOSED, NOT_KNOWN, NOT_OPEN, NOT_YOURS, OTHER_ROW, OUT, TOO_MUCH};
use contract::account::says;
use contract::{choice, decode, encode, record, state_import, Amount, Goes, Id, ImportedRow, Look, No, Question, Yes, MALFORMED};
use passage::{fits, is_closed, show, Clock};

record! { Claims { asset: Id = "asset", thing: Id = "thing", } }
record! { Vault {
    peer: Peer = "peer",
    asset: Id = "asset",
    limit: Amount = "limit",
    /// Whose claims it answers for. None until its founder says so, once: nothing can be deposited before.
    claims: Option<Claims> = "claims",
    /// The latest state of the other ledger that it was shown.
    latest: Option<Shown> = "latest",
    wait_ms: u64 = "waitMs",
    /// Since when it is closing.
    closing: Option<u64> = "closing",
    founder: Id = "founder",
} }
choice! { Wish {
    Begin = "begin" { peer: Peer = "peer", asset: Id = "asset", limit: Amount = "limit", wait_ms: u64 = "waitMs", founder: Id = "founder" },
    Answer = "answer" { claims: Claims = "claims" },
    /// `payee` gets as much over there. Should it never arrive, `refund` has it again. `name`: any that isn't in use here.
    Deposit = "deposit" { name: Id = "name", payee: Id = "payee", amount: Amount = "amount", refund: Id = "refund" },
    /// To whom an exit names.
    Pay = "pay" {},
    /// Who signs for the other ledger next.
    Follow = "follow" {},
    Close = "close" {},
    /// A state, by anything of it.
    Show = "show" {},
    /// Once it is closed: what somebody has of the claim, on their word.
    Leave = "leave" { payee: Id = "payee" },
    /// Once it is closed: a deposit that never arrived.
    Return = "return" { name: Id = "name" },
} }

impl Vault {
    fn clock(&self) -> Clock {
        Clock { latest: self.latest.map(|s| s.through_ms), closing: self.closing }
    }
    /// It goes by this state from now on, if it is the latest.
    fn note(&mut self, q: &Question, s: Shown) -> Result<(), No> {
        let next = show(self.clock(), self.wait_ms, q.at_ms, s.through_ms).ok_or(NOT_OPEN)?;
        if self.latest.is_none_or(|l| l.through_ms < s.through_ms) {
            self.latest = Some(s);
        }
        self.closing = next.closing;
        Ok(())
    }
    fn closed(&self, q: &Question) -> bool {
        is_closed(&self.clock(), self.wait_ms, q.at_ms)
    }
}

contract::program!(answer);
fn answer(q: &Question) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let (at, vault) = q.own::<Vault>(b"vault")?;
    let mut yes = Yes::default();
    let (wish, mut v) = match (wish, vault) {
        (Wish::Begin { peer, asset, limit, wait_ms, founder }, None) => {
            let fresh = matches!(peer.by, Word::Signed { since: None, .. } | Word::Thing { .. });
            if !fresh || !limit.is_u128() || limit == Amount::ZERO {
                return Err(MALFORMED);
            }
            yes.put(at, &Vault { peer, asset, limit, claims: None, latest: None, wait_ms, closing: None, founder });
            return Ok(yes);
        }
        (Wish::Begin { .. }, _) | (_, None) => return Err(MALFORMED),
        (wish, Some(v)) => (wish, v),
    };
    match (wish, v.claims.clone()) {
        (Wish::Answer { claims }, None) => {
            if !says(q, &v.founder) {
                return Err(NOT_YOURS);
            }
            v.claims = Some(claims);
        }
        (Wish::Answer { .. }, Some(_)) => return Err(MALFORMED),
        (_, None) => return Err(NOT_OPEN),
        (Wish::Deposit { name, payee, amount, refund }, Some(_)) => {
            let (row, None) = q.own::<Deposit>(&row_of(IN, &name))? else { return Err(MALFORMED) };
            if v.closed(q) {
                return Err(NOT_OPEN);
            }
            if !amount.is_u128() || !fits(v.limit.low(), q.rows[q.mine(&v.asset)? as usize].amount.low(), amount.low()) {
                return Err(TOO_MUCH);
            }
            yes.want(v.asset, amount.low());
            // Nothing else changes
            yes.put(row, &Deposit { to: payee, back: refund, amount });
            return Ok(yes);
        }
        (Wish::Pay {}, Some(c)) => {
            let x = shown(q)?;
            if v.closed(q) {
                last(&v, v.peer.from(x)?)?;
            } else {
                let s = v.peer.sees(q, x)?;
                v.note(q, s)?;
            }
            let e: Exit = decode(said(x, &c.thing, OUT)?).map_err(|_| MALFORMED)?;
            yes.give(q.mine(&v.asset)?, e.amount.low(), Goes::One { id: e.to });
        }
        (Wish::Follow {}, Some(_)) => {
            let s = v.peer.follow(q, shown(q)?)?;
            // The one that signs next goes on from there, so there may be nothing later
            if v.latest.is_some_and(|l| l.through_ms > s.through_ms) {
                return Err(NOT_KNOWN);
            }
            v.note(q, s)?;
        }
        (Wish::Show {}, Some(_)) => {
            let s = v.peer.sees(q, shown(q)?)?;
            v.note(q, s)?;
        }
        (Wish::Close {}, Some(_)) => {
            if v.closing.is_some() {
                return Err(NOT_OPEN);
            }
            v.closing = Some(q.at_ms);
        }
        (Wish::Leave { payee }, Some(c)) => {
            let x = shown(q)?;
            is_last(q, &v, v.peer.from(x)?)?;
            match x.row {
                ImportedRow::Account { balance, resource_id, principal } if resource_id == c.asset => {
                    if !says(q, &principal) {
                        return Err(NOT_YOURS);
                    }
                    yes.give(q.mine(&v.asset)?, balance.low(), Goes::One { id: payee });
                }
                _ => return Err(OTHER_ROW),
            }
        }
        (Wish::Return { name }, Some(c)) => {
            let key = row_of(IN, &name);
            let (row, Some(d)) = q.own::<Deposit>(&key)? else { return Err(MALFORMED) };
            if v.latest.is_none() {
                // It never showed a state at all
                if !v.closed(q) {
                    return Err(NOT_CLOSED);
                }
            } else {
                let x = shown(q)?;
                is_last(q, &v, v.peer.from(x)?)?;
                let missing = ImportedRow::Unused { actor: c.thing, import_id: state_import(&q.log, &q.domain, q.me, &key, &encode(&d)) };
                if x.row != missing {
                    return Err(OTHER_ROW);
                }
            }
            yes.give(q.mine(&v.asset)?, d.amount.low(), Goes::One { id: d.back });
            yes.drop(row);
        }
        (Wish::Begin { .. }, _) => return Err(MALFORMED),
    }
    yes.put(at, &v);
    Ok(yes)
}
fn last(v: &Vault, s: Shown) -> Result<(), No> {
    (v.latest == Some(s)).then_some(()).ok_or(NOT_KNOWN)
}
fn is_last(q: &Question, v: &Vault, s: Shown) -> Result<(), No> {
    if v.closed(q) { last(v, s) } else { Err(NOT_CLOSED) }
}
