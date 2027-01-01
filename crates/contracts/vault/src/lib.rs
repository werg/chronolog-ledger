//! Keeps an asset here while claims on it go about on another ledger (`claims`).
//!
//! Once closed, whoever has claims in the last state leaves with them: a key by its signature, and an account about which several decide (`account`) on that of
//! as many of its members as it takes, by the rules that its state there shows. Members who are accounts themselves, or units of an asset, can't speak here.
use bridge::{row_of, shown, Deposit, Exit, Peer, Shown, Word as Vouches, CAN_BE_FROZEN, IN, LEFT, NOT_CLOSED, NOT_KNOWN, NOT_OPEN, NOT_YOURS, OTHER_ROW, OUT, TOO_MUCH};
use contract::account::{Opening as AccountOpening, Rules};
use contract::{account_id, can_freeze, choice, decode, record, yes, Amount, Begins, First, To, Id, Look, Mine, Needs, No, Question, ShownPart, State, Word, WordExt, MALFORMED};
use passage::{fits, is_closed, show, Clock};
use rights::decided;

record! { Claims { at: Id = "at", asset: Id = "asset", } }
record! { Vault {
    /// What has been deposited and not paid out again. Anything else that somebody sends is a gift, which nothing here counts.
    held: Amount = "held",
    peer: Peer = "peer",
    asset: Id = "asset",
    limit: Amount = "limit",
    claims: Option<Claims> = "claims",
    latest: Option<Shown> = "latest",
    wait_ms: u64 = "waitMs",
    closing: Option<u64> = "closing",
    founder: Id = "founder",
    /// The program of accounts that several decide about, whose words for who speaks it reads over there.
    accounts: Id = "accounts",
} }
record! {
    /// What one begins with, and so what its id stands for.
    Opening { peer: Peer = "peer", asset: Id = "asset", limit: Amount = "limit", wait_ms: u64 = "waitMs", founder: Id = "founder", accounts: Id = "accounts", }
}
choice! { Wish {
    Answer = "answer" { claims: Claims = "claims" },
    Deposit = "deposit" { name: Id = "name", payee: Id = "payee", amount: Amount = "amount", refund: Id = "refund" },
    Arrived = "arrived" { name: Id = "name" },
    Pay = "pay" { name: Id = "name" },
    Close = "close" {},
    Show = "show" {},
    /// `first`: what `principal` began with, where it is an account and no key.
    Leave = "leave" { first: Option<Begins> = "first", payee: Id = "payee", principal: Id = "principal" },
    Return = "return" { name: Id = "name" },
} }

impl Vault {
    fn clock(&self) -> Clock {
        Clock { latest: self.latest.map(|s| s.through_ms), closing: self.closing }
    }
    fn note(&mut self, q: &Question, s: Shown) -> Result<(), No> {
        let next = show(self.clock(), self.wait_ms, q.at_ms, s.through_ms).ok_or(NOT_OPEN)?;
        if self.latest.is_none_or(|l| l.through_ms < s.through_ms) {
            self.latest = Some(s);
        }
        self.closing = next.closing;
        Ok(())
    }
    /// So much of what was taken in leaves again.
    fn pays(&mut self, amount: Amount) -> Result<(), No> {
        if !amount.is_u128() {
            return Err(MALFORMED);
        }
        self.held = self.held.low().checked_sub(amount.low()).map(Amount::from_u128).ok_or(TOO_MUCH)?;
        Ok(())
    }
    fn closed(&self, q: &Question) -> bool {
        is_closed(&self.clock(), self.wait_ms, q.at_ms)
    }
}

/// Whether those who sign speak for the account `principal` over there. It began with `first`, which its id says, and goes by the rules that the shown state has
/// for it, or, where that state shows that it never began, by those that it began with.
fn speak_for(v: &Vault, x: &ShownPart, mine: &Mine, principal: &Id, first: &Begins) -> Result<bool, No> {
    if account_id(&First { program: v.accounts, salt: first.salt, input: first.input.clone() }) != *principal {
        return Ok(false);
    }
    let rules = match v.peer.state_row(x, principal, b"rules")? {
        Some(row) => decode::<Rules>(row),
        None => decode::<AccountOpening>(&first.input).map(|o| o.rules),
    }
    .map_err(|_| MALFORMED)?;
    let (weights, said): (Vec<u64>, Vec<bool>) = rules.own.members.iter().map(|m| (m.weight, mine.signers.contains(&m.who))).unzip();
    Ok(rules.own.threshold > 0 && decided(&weights, &said, rules.own.threshold))
}

contract::program!(needs, begin, run);
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    Needs::of(600, first, input)
}
fn begin(first: &[u8], _: &Question, _: &Mine, state: &mut State) -> Result<Word, No> {
    let Opening { peer, asset, limit, wait_ms, founder, accounts } = decode(first).map_err(|_| MALFORMED)?;
    if !limit.is_u128() || limit == Amount::ZERO {
        return Err(MALFORMED);
    }
    state.set(b"vault", &Vault { held: Amount::ZERO, peer, asset, limit, claims: None, latest: None, wait_ms, closing: None, founder, accounts })?;
    Ok(yes())
}
fn run(input: &[u8], q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let wish: Wish = decode(input).map_err(|_| MALFORMED)?;
    let mut v = state.get::<Vault>(b"vault")?.ok_or(MALFORMED)?;
    let mut said = yes();
    match (wish, v.claims.clone()) {
        (Wish::Answer { claims }, None) => {
            if !q.speaks(&v.founder, mine, &mut said) {
                return Err(NOT_YOURS);
            }
            // A vault that goes by what is checked here promises everybody their exit, whatever the rules over there say (Spec 07 §5). A freezer over there could hold it up
            if matches!(v.peer.by, Vouches::Account { .. }) && can_freeze(&claims.asset) {
                return Err(CAN_BE_FROZEN);
            }
            v.claims = Some(claims);
        }
        (Wish::Answer { .. }, Some(_)) => return Err(MALFORMED),
        (_, None) => return Err(NOT_OPEN),
        (Wish::Deposit { name, payee, amount, refund }, Some(_)) => {
            let key = row_of(IN, &name);
            if state.has(&key) {
                return Err(MALFORMED);
            }
            if v.closed(q) {
                return Err(NOT_OPEN);
            }
            if !amount.is_u128() || !fits(v.limit.low(), v.held.low(), amount.low()) {
                return Err(TOO_MUCH);
            }
            said.want(mine.me, v.asset, amount.low());
            v.held = Amount::from_u128(v.held.low() + amount.low());
            state.set(&key, &Deposit { to: payee, back: refund, amount })?;
        }
        (Wish::Pay { name }, Some(c)) => {
            let key = row_of(OUT, &name);
            if state.has(&key) {
                return Err(MALFORMED);
            }
            let x = shown(q)?;
            if v.closed(q) {
                let last = v.latest.ok_or(NOT_KNOWN)?;
                v.peer.matches_root(x, &last.root)?;
            } else {
                let s = v.peer.sees(mine, x)?;
                v.note(q, s)?;
            }
            let e: Exit = decode(v.peer.said(x, &c.at, &key)?).map_err(|_| MALFORMED)?;
            v.pays(e.amount)?;
            said.pays_out(q.mine(&mine.me, &v.asset)?, e.amount.low(), To::Account { owner: e.to });
            state.set(&key, &1u64)?;
        }
        (Wish::Arrived { name }, Some(c)) => {
            let key = row_of(IN, &name);
            if state.get::<Deposit>(&key)?.is_none() {
                return Err(MALFORMED);
            }
            let x = shown(q)?;
            let s = v.peer.sees(mine, x)?;
            v.note(q, s)?;
            v.peer.said(x, &c.at, &key)?;
            // Shrink the deposit body to a 1-byte mark so the name can never be reused on this side either
            state.set(&key, &1u64)?;
        }
        (Wish::Show {}, Some(_)) => {
            let s = v.peer.sees(mine, shown(q)?)?;
            v.note(q, s)?;
        }
        (Wish::Close {}, Some(_)) => {
            if v.closing.is_some() {
                return Err(NOT_OPEN);
            }
            v.closing = Some(q.at_ms);
        }
        (Wish::Leave { payee, principal, first }, Some(c)) => {
            if !v.closed(q) {
                return Err(NOT_CLOSED);
            }
            let key = row_of(LEFT, &principal);
            if state.has(&key) {
                return Err(MALFORMED);
            }
            let last = v.latest.ok_or(NOT_KNOWN)?;
            let x = shown(q)?;
            v.peer.matches_root(x, &last.root)?;
            // An account's id is the same on every ledger, so whoever has its first words can begin it here, by the rules that it began with. Who speaks for it
            // over there may be others by now, and that is who counts
            let speaks = match &first {
                None => mine.signers.contains(&principal),
                Some(first) => speak_for(&v, x, mine, &principal, first)?,
            };
            if !speaks {
                return Err(NOT_YOURS);
            }
            let balance = v.peer.balance_of(x, &principal, &c.asset)?;
            v.pays(balance)?;
            // It is their own money from there, and goes where they say: to themselves it is theirs already
            let row = q.mine(&mine.me, &v.asset)?;
            if payee == principal {
                said.pays_out(row, balance.low(), To::Account { owner: payee });
            } else {
                said.spends(row, balance.low(), To::Account { owner: payee });
            }
            state.set(&key, &1u64)?;
        }
        (Wish::Return { name }, Some(c)) => {
            let key = row_of(IN, &name);
            let Some(d) = state.get::<Deposit>(&key)? else { return Err(MALFORMED) };
            if !v.closed(q) {
                return Err(NOT_CLOSED);
            }
            if let Some(last) = v.latest {
                let x = shown(q)?;
                v.peer.matches_root(x, &last.root)?;
                if v.peer.state_row(x, &c.at, &key)?.is_some() {
                    return Err(OTHER_ROW);
                }
            }
            v.pays(d.amount)?;
            said.pays_out(q.mine(&mine.me, &v.asset)?, d.amount.low(), To::Account { owner: d.back });
            state.drop(&key);
        }
    }
    state.set(b"vault", &v)?;
    Ok(said)
}
