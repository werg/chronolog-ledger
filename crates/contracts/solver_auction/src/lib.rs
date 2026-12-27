//! Sealed bids for one lot, and one price for everybody who wins (Spec 26 §3).
//!
//! 1. The seller lays down what is for sale and says the least price.
//! 2. Until `commit_end_ms`, each bidder pays in a deposit and says only the hash of price and quantity.
//! 3. Until `reveal_end_ms`, they say what the hash was of.
//! 4. Then anybody clears the round. `auction` says what the bids come to, and whoever didn't win has everything back. Whoever never revealed loses the forfeit to the seller: otherwise
//!    one could bid, look at what the others reveal, and stay away for nothing.
//!
//! All bids of a round stand in the round's own row. So one round never touches what was paid in for another, and what is cleared once is cleared.
use auction::{ceil_cost, clear_uniform_batch, forfeited, Bid};
use contract::account::says;
use contract::{choice, decode, prefixed, record, Amount, Goes, Id, Look, No, Question, Yes, MALFORMED};

/// One ask may name 16 rows to pay to: the seller and each bidder, in both assets. In a full round a larger deposit takes the place of the smallest.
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
    /// Until it is revealed, a bid's quantity and price are 0.
    Sealed {
        bidder: Id = "bidder",
        deposit: Amount = "deposit",
        quantity: u64 = "quantity",
        commit_hash: Id = "commitHash",
        max_price_num: u64 = "maxPriceNum",
    }
}
record! {
    /// Stands at `round/` and the round's id. Once cleared it has no bids any more, and stays, so that its id is never used again.
    Round {
        bids: Vec<Sealed> = "bids",
        seller: Id = "seller",
        supply: u64 = "supply",
        cleared: bool = "cleared",
        /// What a bid that is never revealed costs. No deposit is less.
        forfeit: Amount = "forfeit",
        pay_asset: Id = "payAsset",
        sell_asset: Id = "sellAsset",
        commit_end_ms: u64 = "commitEndMs",
        reveal_end_ms: u64 = "revealEndMs",
        /// No bid below it counts, so nothing is ever sold for less.
        reserve_price: u64 = "reservePrice",
        clearing_price: u64 = "clearingPrice",
    }
}

choice! { Wish {
    Begin = "begin" {},
    OpenRound = "openRound" {
        seller: Id = "seller",
        supply: u64 = "supply",
        forfeit: Amount = "forfeit",
        round_id: Id = "roundId",
        pay_asset: Id = "payAsset",
        sell_asset: Id = "sellAsset",
        commit_end_ms: u64 = "commitEndMs",
        reveal_end_ms: u64 = "revealEndMs",
        reserve_price: u64 = "reservePrice"
    },
    CommitBid = "commitBid" {
        bidder: Id = "bidder",
        deposit: Amount = "deposit",
        round_id: Id = "roundId",
        commit_hash: Id = "commitHash"
    },
    RevealBid = "revealBid" {
        salt: Id = "salt",
        bidder: Id = "bidder",
        round_id: Id = "roundId",
        quantity: u64 = "quantity",
        max_price_num: u64 = "maxPriceNum"
    },
    ClearRound = "clearRound" { round_id: Id = "roundId" },
} }

fn commitment(round: &Id, bidder: &Id, price: u64, quantity: u64, salt: &Id) -> Id {
    prefixed(BID_TAG, &[&round[..], bidder, &price.to_be_bytes(), &quantity.to_be_bytes(), salt].concat())
}
fn standing(q: &Question, id: &Id) -> Result<(u32, Option<Round>), No> {
    q.own(&[b"round/", &id[..]].concat())
}
/// The round, if it still runs.
fn running(q: &Question, id: &Id) -> Result<(u32, Round), No> {
    let (at, round) = standing(q, id)?;
    let round = round.ok_or(ROUND_ABSENT)?;
    if round.cleared {
        return Err(ALREADY_CLEARED);
    }
    Ok((at, round))
}

contract::program!(answer);
fn answer(q: &Question) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let mut yes = Yes::default();
    match wish {
        Wish::Begin {} => {
            let (at, begun) = q.own::<bool>(b"init")?;
            if begun.is_some() {
                return Err(MALFORMED);
            }
            yes.put(at, &true);
        }
        Wish::OpenRound { seller, supply, forfeit, round_id, pay_asset, sell_asset, commit_end_ms, reveal_end_ms, reserve_price } => {
            if !says(q, &seller) {
                return Err(NOT_AUTHORIZED);
            }
            if supply == 0 || !forfeit.is_u128() || sell_asset == pay_asset || q.at_ms >= commit_end_ms || commit_end_ms >= reveal_end_ms {
                return Err(MALFORMED);
            }
            let (at, None) = standing(q, &round_id)? else { return Err(ROUND_EXISTS) };
            yes.want(sell_asset, supply as u128);
            yes.put(at, &Round { bids: Vec::new(), seller, supply, cleared: false, forfeit, pay_asset, sell_asset, commit_end_ms, reveal_end_ms, reserve_price, clearing_price: 0 });
        }
        Wish::CommitBid { bidder, deposit, round_id, commit_hash } => {
            if !says(q, &bidder) {
                return Err(NOT_AUTHORIZED);
            }
            if !deposit.is_u128() || deposit.low() == 0 {
                return Err(MALFORMED);
            }
            let (at, mut round) = running(q, &round_id)?;
            if q.at_ms >= round.commit_end_ms {
                return Err(BAD_PHASE);
            }
            if deposit.low() < round.forfeit.low() {
                return Err(INSUFFICIENT_DEPOSIT);
            }
            if round.bids.iter().any(|b| b.bidder == bidder) {
                return Err(ALREADY_COMMITTED);
            }
            if round.bids.len() >= MAX_BIDDERS {
                let least = (0..round.bids.len()).min_by_key(|i| round.bids[*i].deposit.low()).ok_or(ROUND_FULL)?;
                if round.bids[least].deposit.low() >= deposit.low() {
                    return Err(ROUND_FULL);
                }
                let gone = round.bids.remove(least);
                yes.give(q.mine(&round.pay_asset)?, gone.deposit.low(), Goes::One { id: gone.bidder });
            }
            yes.want(round.pay_asset, deposit.low());
            round.bids.push(Sealed { bidder, deposit, quantity: 0, commit_hash, max_price_num: 0 });
            yes.put(at, &round);
        }
        Wish::RevealBid { salt, bidder, round_id, quantity, max_price_num } => {
            if !says(q, &bidder) {
                return Err(NOT_AUTHORIZED);
            }
            if quantity == 0 || max_price_num == 0 {
                return Err(MALFORMED);
            }
            let (at, mut round) = running(q, &round_id)?;
            if q.at_ms < round.commit_end_ms || q.at_ms >= round.reveal_end_ms {
                return Err(BAD_PHASE);
            }
            if max_price_num < round.reserve_price {
                return Err(BELOW_RESERVE);
            }
            let bid = round.bids.iter_mut().find(|b| b.bidder == bidder).ok_or(NO_BID)?;
            if bid.quantity != 0 {
                return Err(ALREADY_REVEALED);
            }
            if commitment(&round_id, &bidder, max_price_num, quantity, &salt) != bid.commit_hash {
                return Err(BAD_COMMITMENT);
            }
            if bid.deposit.low() < ceil_cost(quantity, max_price_num) {
                return Err(INSUFFICIENT_DEPOSIT);
            }
            bid.quantity = quantity;
            bid.max_price_num = max_price_num;
            yes.put(at, &round);
        }
        Wish::ClearRound { round_id } => {
            let (at, mut round) = running(q, &round_id)?;
            if q.at_ms < round.reveal_end_ms {
                return Err(BAD_PHASE);
            }
            // A sealed bid is for nothing, so it wins nothing, and its deposit goes back but for the forfeit
            let bids: Vec<Bid> = round.bids.iter().map(|b| Bid { bidder_id: b.bidder, max_price_num: b.max_price_num, quantity: b.quantity, deposit: b.deposit.low() }).collect();
            let (price, shares) = clear_uniform_batch(round.supply, &bids);

            let lot = q.mine(&round.sell_asset)?;
            let mut left = round.supply;
            for share in &shares {
                left = left.checked_sub(share.filled_qty).ok_or(MALFORMED)?;
                yes.give(lot, share.filled_qty as u128, Goes::One { id: share.bidder_id });
            }
            yes.give(lot, left as u128, Goes::One { id: round.seller });
            if !shares.is_empty() {
                let paid = q.mine(&round.pay_asset)?;
                let mut proceeds: u128 = 0;
                for share in &shares {
                    let bid = round.bids.iter().find(|b| b.bidder == share.bidder_id).ok_or(MALFORMED)?;
                    let lost = forfeited(bid.quantity, share.refund, round.forfeit.low());
                    proceeds = proceeds.checked_add(share.cost).and_then(|n| n.checked_add(lost)).ok_or(MALFORMED)?;
                    yes.give(paid, share.refund - lost, Goes::One { id: share.bidder_id });
                }
                yes.give(paid, proceeds, Goes::One { id: round.seller });
            }
            round.bids.clear();
            round.cleared = true;
            round.clearing_price = price;
            yes.put(at, &round);
        }
    }
    Ok(yes)
}
