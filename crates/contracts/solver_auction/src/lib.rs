//! Sealed bids for one lot, and one price for everybody who wins (`auction` has the proved arithmetic).
use auction::{ceil_cost, clear_uniform_batch, forfeited, Bid};
use contract::{choice, prefixed, record, yes, Amount, To, Id, Look, Mine, Needs, No, Question, Word, WordExt, State, MALFORMED};

pub const MAX_BIDDERS: usize = 6;
const BID_TAG: &str = "chronolog-ledger/bid-commit/v1";

const NOT_AUTHORIZED: No = No(3);
const BAD_PHASE: No = No(4);
const ROUND_EXISTS: No = No(5);
const ROUND_ABSENT: No = No(6);
const ROUND_FULL: No = No(7);
const ALREADY_COMMITTED: No = No(8);
const BAD_COMMITMENT: No = No(9);
const INSUFFICIENT_DEPOSIT: No = No(10);
const ALREADY_REVEALED: No = No(11);
const ALREADY_CLEARED: No = No(12);
const BELOW_RESERVE: No = No(13);
const NO_BID: No = No(14);

record! {
    Sealed {
        bidder: Id = "bidder",
        deposit: Amount = "deposit",
        quantity: u64 = "quantity",
        commit_hash: Id = "commitHash" as "The seal on the bid",
        max_price_num: u64 = "maxPriceNum",
    }
}
record! {
    Round {
        bids: Vec<Sealed> = "bids",
        seller: Id = "seller",
        supply: u64 = "supply" as "How much is sold" (sum "sellAsset"),
        cleared: bool = "cleared",
        forfeit: Amount = "forfeit" as "Lost by who does not open a bid" (sum "payAsset"),
        pay_asset: Id = "payAsset" as "Paid in" (asset),
        sell_asset: Id = "sellAsset" as "What is sold" (asset),
        commit_end_ms: u64 = "commitEndMs" as "Sealed bids until" (time),
        reveal_end_ms: u64 = "revealEndMs" as "Bids are opened until" (time),
        reserve_price: u64 = "reservePrice" as "The least price",
        clearing_price: u64 = "clearingPrice" as "The price that all who won pay",
    }
}

choice! { Wish {
    OpenRound = "openRound" as "Put something up for auction" {
        seller: Id = "seller" as "Who sells",
        supply: u64 = "supply" as "How much is sold" (sum "sellAsset"),
        forfeit: Amount = "forfeit" as "Lost by who does not open a bid" (sum "payAsset"),
        round_id: Id = "roundId" as "The name of the auction",
        pay_asset: Id = "payAsset" as "Paid in" (asset),
        sell_asset: Id = "sellAsset" as "What is sold" (asset),
        commit_end_ms: u64 = "commitEndMs" as "Sealed bids until" (time),
        reveal_end_ms: u64 = "revealEndMs" as "Bids are opened until" (time),
        reserve_price: u64 = "reservePrice" as "The least price"
    },
    CommitBid = "commitBid" as "Make a sealed bid, with a deposit" {
        bidder: Id = "bidder" as "Who bids",
        deposit: Amount = "deposit" as "The deposit, which pays the bid",
        round_id: Id = "roundId" as "The auction" (row "round/"),
        commit_hash: Id = "commitHash" as "The seal on the bid"
    },
    RevealBid = "revealBid" as "Open a sealed bid" {
        salt: Id = "salt",
        bidder: Id = "bidder" as "Who bid",
        round_id: Id = "roundId" as "The auction" (row "round/"),
        quantity: u64 = "quantity" as "How much they want",
        max_price_num: u64 = "maxPriceNum" as "The highest price they pay"
    },
    ClearRound = "clearRound" as "Work out who won and pay everybody" { round_id: Id = "roundId" as "The auction" (row "round/") },
} }

fn commitment(round: &Id, bidder: &Id, price: u64, quantity: u64, salt: &Id) -> Id {
    prefixed(BID_TAG, &[&round[..], bidder, &price.to_be_bytes(), &quantity.to_be_bytes(), salt].concat())
}
fn running(state: &State, id: &Id) -> Result<(Vec<u8>, Round), No> {
    let key = round_key(id);
    let round = state.get::<Round>(&key)?.ok_or(ROUND_ABSENT)?;
    if round.cleared {
        return Err(ALREADY_CLEARED);
    }
    Ok((key, round))
}

contract::rows! { ROWS;
    round_key(id) = "round/": Round as "An auction",
}
contract::program! { needs, begin, run, first: (), input: Wish, rows: ROWS }
fn needs(first: Option<&[u8]>, input: Option<&[u8]>) -> Needs {
    Needs::of(400, first, input)
}
/// It keeps nothing of its own to begin with: whoever sells opens a round.
fn begin((): (), _: &Question, _: &Mine, _: &mut State) -> Result<Word, No> {
    Ok(yes())
}
fn run(wish: Wish, q: &Question, mine: &Mine, state: &mut State) -> Result<Word, No> {
    let mut said = yes();
    match wish {
        Wish::OpenRound { seller, supply, forfeit, round_id, pay_asset, sell_asset, commit_end_ms, reveal_end_ms, reserve_price } => {
            if !q.speaks(&seller, mine, &mut said) { return Err(NOT_AUTHORIZED); }
            if supply == 0 || !forfeit.is_u128() || sell_asset == pay_asset || q.at_ms >= commit_end_ms || commit_end_ms >= reveal_end_ms {
                return Err(MALFORMED);
            }
            let key = round_key(&round_id);
            if state.has(&key) { return Err(ROUND_EXISTS); }
            said.want(mine.me, sell_asset, supply as u128);
            state.set(&key, &Round { bids: Vec::new(), seller, supply, cleared: false, forfeit, pay_asset, sell_asset, commit_end_ms, reveal_end_ms, reserve_price, clearing_price: 0 })?;
        }
        Wish::CommitBid { bidder, deposit, round_id, commit_hash } => {
            if !q.speaks(&bidder, mine, &mut said) { return Err(NOT_AUTHORIZED); }
            if !deposit.is_u128() || deposit.low() == 0 { return Err(MALFORMED); }
            let (key, mut round) = running(state, &round_id)?;
            if q.at_ms >= round.commit_end_ms { return Err(BAD_PHASE); }
            if deposit.low() < round.forfeit.low() { return Err(INSUFFICIENT_DEPOSIT); }
            if round.bids.iter().any(|b| b.bidder == bidder) { return Err(ALREADY_COMMITTED); }
            if round.bids.len() >= MAX_BIDDERS {
                let least = (0..round.bids.len()).min_by_key(|i| round.bids[*i].deposit.low()).ok_or(ROUND_FULL)?;
                if round.bids[least].deposit.low() >= deposit.low() { return Err(ROUND_FULL); }
                let gone = round.bids.remove(least);
                said.pays_out(q.mine(&mine.me, &round.pay_asset)?, gone.deposit.low(), To::Account { owner: gone.bidder });
            }
            said.want(mine.me, round.pay_asset, deposit.low());
            round.bids.push(Sealed { bidder, deposit, quantity: 0, commit_hash, max_price_num: 0 });
            state.set(&key, &round)?;
        }
        Wish::RevealBid { salt, bidder, round_id, quantity, max_price_num } => {
            if !q.speaks(&bidder, mine, &mut said) { return Err(NOT_AUTHORIZED); }
            if quantity == 0 || max_price_num == 0 { return Err(MALFORMED); }
            let (key, mut round) = running(state, &round_id)?;
            if q.at_ms < round.commit_end_ms || q.at_ms >= round.reveal_end_ms { return Err(BAD_PHASE); }
            if max_price_num < round.reserve_price { return Err(BELOW_RESERVE); }
            let bid = round.bids.iter_mut().find(|b| b.bidder == bidder).ok_or(NO_BID)?;
            if bid.quantity != 0 { return Err(ALREADY_REVEALED); }
            if commitment(&round_id, &bidder, max_price_num, quantity, &salt) != bid.commit_hash { return Err(BAD_COMMITMENT); }
            if bid.deposit.low() < ceil_cost(quantity, max_price_num) { return Err(INSUFFICIENT_DEPOSIT); }
            bid.quantity = quantity;
            bid.max_price_num = max_price_num;
            state.set(&key, &round)?;
        }
        Wish::ClearRound { round_id } => {
            let (key, mut round) = running(state, &round_id)?;
            if q.at_ms < round.reveal_end_ms { return Err(BAD_PHASE); }
            let bids: Vec<Bid> = round.bids.iter().map(|b| Bid { bidder_id: b.bidder, max_price_num: b.max_price_num, quantity: b.quantity, deposit: b.deposit.low() }).collect();
            let (price, shares) = clear_uniform_batch(round.supply, &bids);

            let lot = q.mine(&mine.me, &round.sell_asset)?;
            let mut left = round.supply;
            for share in &shares {
                left = left.checked_sub(share.filled_qty).ok_or(MALFORMED)?;
                said.pays_out(lot, share.filled_qty as u128, To::Account { owner: share.bidder_id });
            }
            said.pays_out(lot, left as u128, To::Account { owner: round.seller });
            if !shares.is_empty() {
                let paid = q.mine(&mine.me, &round.pay_asset)?;
                let mut proceeds: u128 = 0;
                for share in &shares {
                    let bid = round.bids.iter().find(|b| b.bidder == share.bidder_id).ok_or(MALFORMED)?;
                    let lost = forfeited(bid.quantity, share.refund, round.forfeit.low());
                    proceeds = proceeds.checked_add(share.cost).and_then(|n| n.checked_add(lost)).ok_or(MALFORMED)?;
                    said.pays_out(paid, share.refund - lost, To::Account { owner: share.bidder_id });
                }
                said.pays_out(paid, proceeds, To::Account { owner: round.seller });
            }
            round.bids.clear();
            round.cleared = true;
            round.clearing_price = price;
            state.set(&key, &round)?;
        }
    }
    Ok(said)
}
