//! Lets claims go about here on what a vault keeps on another ledger. All claims there can ever be are made once, for this thing, as many as the vault may hold.
//! It lets go what a deposit says, and whoever leaves gives theirs back. So more than was deposited is never about, and nobody can make any.
use bridge::{row_of, shown, Deposit, Exit, Peer, IN, OUT};
use contract::{choice, decode, record, Amount, Goes, Id, Look, MintedBy, No, Question, Yes, MALFORMED};

record! { Book {
    peer: Peer = "peer",
    asset: Id = "asset",
    vault: Id = "vault",
} }
choice! { Wish {
    /// `asset`: defined in this entry, and never more of it than `limit`, which all comes here.
    Begin = "begin" { peer: Peer = "peer", asset: Id = "asset", limit: Amount = "limit", vault: Id = "vault" },
    /// As much as deposit `name` says that is shown here, for whom it names.
    Enter = "enter" { name: Id = "name" },
    /// Somebody gives theirs back, so that the vault pays `payee`. `name`: 32 random bytes not in use here.
    Leave = "leave" { name: Id = "name", payee: Id = "payee", amount: Amount = "amount" },
    /// The vault has paid it, as is shown here, so nobody needs its row any more.
    Paid = "paid" { name: Id = "name" },
} }

contract::program!(answer);
fn answer(q: &Question) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let (at, book) = q.own::<Book>(b"claims")?;
    let mut yes = Yes::default();
    match (wish, book) {
        (Wish::Begin { peer, asset, limit, vault }, None) => {
            let all = q.defined.iter().any(|d| d.id == asset && d.definition.minted_by == MintedBy::Nobody && d.definition.max_supply == Some(limit));
            if !all || !limit.is_u128() {
                return Err(MALFORMED);
            }
            yes.want(asset, limit.low());
            yes.put(at, &Book { peer, asset, vault });
        }
        (Wish::Enter { name }, Some(b)) => {
            let key = row_of(IN, &name);
            let (entered, None) = q.own::<u64>(&key)? else { return Err(MALFORMED) };
            let x = shown(q)?;
            b.peer.sees(q, x)?;
            let d: Deposit = decode(b.peer.said(x, &b.vault, &key)?).map_err(|_| MALFORMED)?;
            yes.give(q.mine(&b.asset)?, d.amount.low(), Goes::One { id: d.to });
            yes.put(entered, &1u64);
        }
        (Wish::Leave { name, payee, amount }, Some(b)) => {
            let (row, None) = q.own::<Exit>(&row_of(OUT, &name))? else { return Err(MALFORMED) };
            if amount == Amount::ZERO || !amount.is_u128() {
                return Err(MALFORMED);
            }
            yes.want(b.asset, amount.low());
            yes.put(row, &Exit { to: payee, amount });
        }
        (Wish::Paid { name }, Some(b)) => {
            let key = row_of(OUT, &name);
            let (row, Some(_)) = q.own::<Exit>(&key)? else { return Err(MALFORMED) };
            let x = shown(q)?;
            b.peer.sees(q, x)?;
            b.peer.said(x, &b.vault, &key)?;
            yes.drop(row);
        }
        _ => return Err(MALFORMED),
    }
    Ok(yes)
}
