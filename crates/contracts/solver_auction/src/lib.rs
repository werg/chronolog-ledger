//! MEV-resistant commit-reveal uniform-clearing batch auction contract (Spec 26).
//!
//! Works cleanly on both flat member consensus (Spec 10) and committee-ordered lanes.
//! All clearing arithmetic and canonical order-independent sorting live in the pure `#![no_std]`
//! `auction` base crate; this module only enforces lifecycle transitions, escrow accounting,
//! and commitment verification.
use auction::{bid_commitment, ceil_cost, clear_uniform_batch, Bid};
use contract::account::says;
use contract::{choice, decode, record, Amount, Goes, Id, Look, No, Question, Yes, MALFORMED};

/// Maximum bidders per round so `ClearRound` stays comfortably within `MAX_OF_ASK = 16`:
/// reads = 1 (round) + 6 (bid slots) = 7 <= 16; pays = 2 (seller) + 12 (bidders) = 14 <= 16.
pub const MAX_BIDDERS: usize = 6;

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
const ALREADY_SETTLED: No = No(13);

record! {
    /// Per-round state stored at `b"round/" || round_id`.
    Round {
        seller: Id = "seller",
        supply: u64 = "supply",
        bidders: Vec<Id> = "bidders",
        cleared: bool = "cleared",
        bid_count: u32 = "bidCount",
        pay_asset: Id = "payAsset",
        sell_asset: Id = "sellAsset",
        commit_end_ms: u64 = "commitEndMs",
        reveal_end_ms: u64 = "revealEndMs",
        clearing_price: u64 = "clearingPrice",
    }
}

record! {
    /// Per-bidder slot stored at `b"bid/" || round_id[..16] || bidder[..16]`.
    BidSlot {
        deposit: Amount = "deposit",
        settled: bool = "settled",
        quantity: u64 = "quantity",
        revealed: bool = "revealed",
        commit_hash: Id = "commitHash",
        max_price_num: u64 = "maxPriceNum",
    }
}

choice! { Wish {
    /// Initialize a new solver-auction thing.
    Begin = "begin" {},
    /// Seller deposits `supply` of `sell_asset` and opens a commit-reveal round.
    OpenRound = "openRound" {
        seller: Id = "seller",
        supply: u64 = "supply",
        round_id: Id = "roundId",
        pay_asset: Id = "payAsset",
        sell_asset: Id = "sellAsset",
        commit_end_ms: u64 = "commitEndMs",
        reveal_end_ms: u64 = "revealEndMs"
    },
    /// Bidder deposits `deposit` of `pay_asset` and commits to a sealed bid hash before `commit_end_ms`.
    CommitBid = "commitBid" {
        bidder: Id = "bidder",
        deposit: Amount = "deposit",
        round_id: Id = "roundId",
        commit_hash: Id = "commitHash"
    },
    /// Bidder reveals `(max_price_num, quantity, salt)` between `commit_end_ms` and `reveal_end_ms`.
    RevealBid = "revealBid" {
        salt: Id = "salt",
        bidder: Id = "bidder",
        round_id: Id = "roundId",
        quantity: u64 = "quantity",
        max_price_num: u64 = "maxPriceNum"
    },
    /// Permissionless uniform clearing at `q.at_ms >= reveal_end_ms`.
    ClearRound = "clearRound" {
        round_id: Id = "roundId"
    },
    /// Unconditional exit for an unrevealed bidder after `reveal_end_ms` if not yet settled.
    ReclaimUnrevealed = "reclaimUnrevealed" {
        bidder: Id = "bidder",
        round_id: Id = "roundId"
    },
} }

fn round_key(round_id: &Id) -> [u8; 38] {
    let mut k = [0u8; 38];
    k[..6].copy_from_slice(b"round/");
    k[6..].copy_from_slice(round_id);
    k
}

fn bid_key(round_id: &Id, bidder: &Id) -> [u8; 36] {
    let mut k = [0u8; 36];
    k[..4].copy_from_slice(b"bid/");
    k[4..20].copy_from_slice(&round_id[..16]);
    k[20..36].copy_from_slice(&bidder[..16]);
    k
}

contract::program!(answer);
fn answer(q: &Question) -> Result<Yes, No> {
    let wish: Wish = decode(q.input()).map_err(|_| MALFORMED)?;
    let mut yes = Yes::default();

    match wish {
        Wish::Begin {} => {
            let (at, init) = q.own::<bool>(b"init")?;
            if init.is_some() {
                return Err(MALFORMED);
            }
            yes.put(at, &true);
            Ok(yes)
        }
        Wish::OpenRound {
            seller,
            supply,
            round_id,
            pay_asset,
            sell_asset,
            commit_end_ms,
            reveal_end_ms,
        } => {
            if !says(q, &seller) {
                return Err(NOT_AUTHORIZED);
            }
            if supply == 0 || sell_asset == pay_asset || q.at_ms >= commit_end_ms || commit_end_ms >= reveal_end_ms {
                return Err(MALFORMED);
            }
            let rk = round_key(&round_id);
            let (round_at, existing) = q.own::<Round>(&rk)?;
            if existing.is_some() {
                return Err(ROUND_EXISTS);
            }
            yes.want(sell_asset, supply as u128);
            let round = Round {
                seller,
                supply,
                bidders: Vec::new(),
                cleared: false,
                bid_count: 0,
                pay_asset,
                sell_asset,
                commit_end_ms,
                reveal_end_ms,
                clearing_price: 0,
            };
            yes.put(round_at, &round);
            Ok(yes)
        }
        Wish::CommitBid {
            bidder,
            deposit,
            round_id,
            commit_hash,
        } => {
            if !says(q, &bidder) {
                return Err(NOT_AUTHORIZED);
            }
            if !deposit.is_u128() || deposit.low() == 0 {
                return Err(MALFORMED);
            }
            let rk = round_key(&round_id);
            let (round_at, maybe_round) = q.own::<Round>(&rk)?;
            let mut round = maybe_round.ok_or(ROUND_ABSENT)?;
            if round.cleared {
                return Err(ALREADY_CLEARED);
            }
            if q.at_ms >= round.commit_end_ms {
                return Err(BAD_PHASE);
            }
            if round.bidders.len() >= MAX_BIDDERS {
                return Err(ROUND_FULL);
            }
            if round.bidders.contains(&bidder) {
                return Err(ALREADY_COMMITTED);
            }
            let bk = bid_key(&round_id, &bidder);
            let (slot_at, existing_slot) = q.own::<BidSlot>(&bk)?;
            if existing_slot.is_some() {
                return Err(ALREADY_COMMITTED);
            }
            yes.want(round.pay_asset, deposit.low());
            round.bidders.push(bidder);
            round.bid_count = round.bidders.len() as u32;
            let slot = BidSlot {
                deposit,
                settled: false,
                quantity: 0,
                revealed: false,
                commit_hash,
                max_price_num: 0,
            };
            yes.put(round_at, &round);
            yes.put(slot_at, &slot);
            Ok(yes)
        }
        Wish::RevealBid {
            salt,
            bidder,
            round_id,
            quantity,
            max_price_num,
        } => {
            if !says(q, &bidder) {
                return Err(NOT_AUTHORIZED);
            }
            if quantity == 0 || max_price_num == 0 {
                return Err(MALFORMED);
            }
            let rk = round_key(&round_id);
            let (_, maybe_round) = q.own::<Round>(&rk)?;
            let round = maybe_round.ok_or(ROUND_ABSENT)?;
            if round.cleared {
                return Err(ALREADY_CLEARED);
            }
            if q.at_ms < round.commit_end_ms || q.at_ms >= round.reveal_end_ms {
                return Err(BAD_PHASE);
            }
            let bk = bid_key(&round_id, &bidder);
            let (slot_at, maybe_slot) = q.own::<BidSlot>(&bk)?;
            let mut slot = maybe_slot.ok_or(MALFORMED)?;
            if slot.settled {
                return Err(ALREADY_SETTLED);
            }
            if slot.revealed {
                return Err(ALREADY_REVEALED);
            }
            if !slot.deposit.is_u128() {
                return Err(MALFORMED);
            }
            let expected = bid_commitment(&round_id, &bidder, max_price_num, quantity, &salt);
            if expected != slot.commit_hash {
                return Err(BAD_COMMITMENT);
            }
            let max_cost = ceil_cost(quantity, max_price_num);
            if slot.deposit.low() < max_cost {
                return Err(INSUFFICIENT_DEPOSIT);
            }
            slot.revealed = true;
            slot.max_price_num = max_price_num;
            slot.quantity = quantity;
            yes.put(slot_at, &slot);
            Ok(yes)
        }
        Wish::ClearRound { round_id } => {
            let rk = round_key(&round_id);
            let (round_at, maybe_round) = q.own::<Round>(&rk)?;
            let mut round = maybe_round.ok_or(ROUND_ABSENT)?;
            if round.cleared {
                return Err(ALREADY_CLEARED);
            }
            if q.at_ms < round.reveal_end_ms {
                return Err(BAD_PHASE);
            }

            let mut revealed_bids: Vec<Bid> = Vec::new();
            let mut revealed_deposits: Vec<u128> = Vec::new();
            let mut revealed_slots: Vec<(u32, BidSlot)> = Vec::new();
            let mut unrevealed_refunds: Vec<(Id, u32, BidSlot)> = Vec::new();

            for bidder in &round.bidders {
                let bk = bid_key(&round_id, bidder);
                let (slot_at, maybe_slot) = q.own::<BidSlot>(&bk)?;
                let slot = maybe_slot.ok_or(MALFORMED)?;
                if slot.settled {
                    continue;
                }
                if !slot.deposit.is_u128() {
                    return Err(MALFORMED);
                }
                if slot.revealed {
                    revealed_bids.push(Bid {
                        bidder_id: *bidder,
                        max_price_num: slot.max_price_num,
                        quantity: slot.quantity,
                    });
                    revealed_deposits.push(slot.deposit.low());
                    revealed_slots.push((slot_at, slot));
                } else {
                    unrevealed_refunds.push((*bidder, slot_at, slot));
                }
            }

            let (clearing_price, allocs) = clear_uniform_batch(round.supply, &revealed_bids, &revealed_deposits);
            let sell_row = q.mine(&round.sell_asset)?;
            let need_pay = !unrevealed_refunds.is_empty() || !revealed_deposits.is_empty();
            let pay_row = if need_pay { Some(q.mine(&round.pay_asset)?) } else { None };

            // Refund every unsettled unrevealed bidder in full.
            for (bidder, slot_at, mut slot) in unrevealed_refunds {
                slot.settled = true;
                yes.put(slot_at, &slot);
                if let Some(pr) = pay_row {
                    yes.give(pr, slot.deposit.low(), Goes::One { id: bidder });
                }
            }

            // Settle revealed allocations in canonical order.
            let mut total_sold: u64 = 0;
            let mut total_proceeds: u128 = 0;
            for alloc in &allocs {
                total_sold = total_sold.checked_add(alloc.filled_qty).ok_or(MALFORMED)?;
                total_proceeds = total_proceeds.checked_add(alloc.cost).ok_or(MALFORMED)?;
                yes.give(sell_row, alloc.filled_qty as u128, Goes::One { id: alloc.bidder_id });
                if let Some(pr) = pay_row {
                    yes.give(pr, alloc.refund, Goes::One { id: alloc.bidder_id });
                }
            }
            for (slot_at, mut slot) in revealed_slots {
                slot.settled = true;
                yes.put(slot_at, &slot);
            }

            // Pay seller total proceeds and return any unsold supply.
            let unsold = round.supply.checked_sub(total_sold).ok_or(MALFORMED)?;
            yes.give(sell_row, unsold as u128, Goes::One { id: round.seller });
            if let Some(pr) = pay_row {
                yes.give(pr, total_proceeds, Goes::One { id: round.seller });
            }

            round.cleared = true;
            round.clearing_price = clearing_price;
            yes.put(round_at, &round);
            Ok(yes)
        }
        Wish::ReclaimUnrevealed { bidder, round_id } => {
            let rk = round_key(&round_id);
            let (_, maybe_round) = q.own::<Round>(&rk)?;
            let round = maybe_round.ok_or(ROUND_ABSENT)?;
            if q.at_ms < round.reveal_end_ms {
                return Err(BAD_PHASE);
            }
            let bk = bid_key(&round_id, &bidder);
            let (slot_at, maybe_slot) = q.own::<BidSlot>(&bk)?;
            let mut slot = maybe_slot.ok_or(MALFORMED)?;
            if slot.settled {
                return Err(ALREADY_SETTLED);
            }
            if slot.revealed {
                return Err(ALREADY_REVEALED);
            }
            if !slot.deposit.is_u128() {
                return Err(MALFORMED);
            }
            let pay_row = q.mine(&round.pay_asset)?;
            slot.settled = true;
            yes.put(slot_at, &slot);
            yes.give(pay_row, slot.deposit.low(), Goes::One { id: bidder });
            Ok(yes)
        }
    }
}
