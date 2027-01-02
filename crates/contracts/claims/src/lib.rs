//! Lets claims go about here on what a vault keeps on another ledger.
use bridge::{row_of, shown, Deposit, Exit, Peer, IN, OUT};
use contract::{choice, decode, record, yes, Amount, To, Id, Look, Mine, MintedBy, Needs, No, Question, State, Word, WordExt, MALFORMED};

record! { Book {
    peer: Peer = "peer" as "The ledger where the vault is",
    asset: Id = "asset" as "The claims" (asset),
    vault: Id = "vault" as "The vault over there",
} }
record! {
    /// What one begins with, and so what its id stands for.
    Opening { peer: Peer = "peer" as "The ledger where the vault is", asset: Id = "asset" as "The claims" (asset), limit: Amount = "limit" as "All claims that there can be" (sum "asset"), vault: Id = "vault" as "The vault over there", }
}
choice! { Wish {
    Enter = "enter" as "Take out claims on a deposit over there" { name: Id = "name" as "The name of the deposit" },
    Leave = "leave" as "Give claims back to be paid over there" { name: Id = "name" as "The name of the exit", payee: Id = "payee" as "Who is paid over there", amount: Amount = "amount" as "How much" (sum "claims:asset") },
    Paid = "paid" as "Say that an exit has been paid over there" { name: Id = "name" as "The name of the exit" (row "out/") },
} }

contract::rows! { ROWS;
    CLAIMS = "claims": Book,
    _(id) = "in/": u64 as "A deposit whose claims were taken out",
    _(id) = "out/": Exit as "Claims that were given back",
    _(id) = "out/": u64 as "An exit that was paid",
}
contract::program! { needs, begin, run, first: Opening, input: Wish, rows: ROWS }
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    Needs::of(600, first, input)
}
fn begin(Opening { peer, asset, limit, vault }: Opening, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let mut said = yes();
    let all = q.defined.iter().any(|d| d.id == asset && d.definition.minted_by == MintedBy::Nobody && d.definition.max_supply == Some(limit));
    if !all || !limit.is_u128() {
        return Err(MALFORMED);
    }
    said.want(mine.me, asset, limit.low());
    state.set(CLAIMS, &Book { peer, asset, vault })?;
    Ok(said)
}
fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let book = state.get::<Book>(CLAIMS)?;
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
