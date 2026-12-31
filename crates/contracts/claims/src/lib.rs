//! Lets claims go about here on what a vault keeps on another ledger.
use bridge::{row_of, shown, Deposit, Exit, Peer, IN, OUT};
use contract::{choice, decode, record, yes, Amount, To, Id, Look, Mine, MintedBy, Needs, No, Question, State, Word, WordExt, MALFORMED};

record! { Book {
    peer: Peer = "peer",
    asset: Id = "asset",
    vault: Id = "vault",
} }
record! {
    /// What one begins with, and so what its id stands for.
    Opening { peer: Peer = "peer", asset: Id = "asset", limit: Amount = "limit", vault: Id = "vault", }
}
choice! { Wish {
    Enter = "enter" { name: Id = "name" },
    Leave = "leave" { name: Id = "name", payee: Id = "payee", amount: Amount = "amount" },
    Paid = "paid" { name: Id = "name" },
} }

contract::program!(needs, begin, run);
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    Needs::of(600, first, input)
}
fn begin(first: &[u8], q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let Opening { peer, asset, limit, vault } = decode(first).map_err(|_| MALFORMED)?;
    let mut said = yes();
    let all = q.defined.iter().any(|d| d.id == asset && d.definition.minted_by == MintedBy::Nobody && d.definition.max_supply == Some(limit));
    if !all || !limit.is_u128() {
        return Err(MALFORMED);
    }
    said.want(mine.me, asset, limit.low());
    state.set(b"claims", &Book { peer, asset, vault })?;
    Ok(said)
}
fn run(input: &[u8], q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let wish: Wish = decode(input).map_err(|_| MALFORMED)?;
    let book = state.get::<Book>(b"claims")?;
    let mut said = yes();
    match (wish, book) {
        (Wish::Enter { name }, Some(b)) => {
            let key = row_of(IN, &name);
            if state.has(&key) {
                return Err(MALFORMED);
            }
            let x = shown(q)?;
            b.peer.sees(mine, x)?;
            let d: Deposit = decode(b.peer.said(x, &b.vault, &key)?).map_err(|_| MALFORMED)?;
            if !d.amount.is_u128() {
                return Err(MALFORMED);
            }
            said.pays_out(q.mine(&mine.me, &b.asset)?, d.amount.low(), To::Account { owner: d.to });
            state.set(&key, &1u64)?;
        }
        (Wish::Leave { name, payee, amount }, Some(b)) => {
            let key = row_of(OUT, &name);
            if state.has(&key) || amount == Amount::ZERO || !amount.is_u128() {
                return Err(MALFORMED);
            }
            said.want(mine.me, b.asset, amount.low());
            state.set(&key, &Exit { to: payee, amount })?;
        }
        (Wish::Paid { name }, Some(b)) => {
            let key = row_of(OUT, &name);
            if state.get::<Exit>(&key)?.is_none() {
                return Err(MALFORMED);
            }
            let x = shown(q)?;
            b.peer.sees(mine, x)?;
            b.peer.said(x, &b.vault, &key)?;
            // Shrink the exit body to a 1-byte mark so the name can never be reused on this side either
            state.set(&key, &1u64)?;
        }
        _ => return Err(MALFORMED),
    }
    Ok(said)
}
