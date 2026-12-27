//! What a batch of bids comes to (Spec 26 §3): one price for everybody, and who gets how much. It depends on the bids alone and not on the order they come in.
#![no_std]
extern crate alloc;
use alloc::vec::Vec;

/// What prices are over.
pub const PRICE_SCALE: u64 = 1_000_000;

/// A bid that was opened, and what was paid in for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bid {
    pub bidder_id: [u8; 32],
    pub max_price_num: u64,
    pub quantity: u64,
    pub deposit: u128,
}

/// What one bidder has of it in the end: so much of the lot, and the rest of their deposit back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Allocation {
    pub bidder_id: [u8; 32],
    pub filled_qty: u64,
    pub cost: u128,
    pub refund: u128,
}

/// What `qty` costs at that price, rounded up. There is room for any.
pub fn ceil_cost(qty: u64, price_num: u64) -> u128 {
    let scale = PRICE_SCALE as u128;
    ((qty as u128) * (price_num as u128) + (scale - 1)) / scale
}

fn id_less(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut i = 0;
    while i < 32 {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    false
}

/// Who is served before whom: the higher price first, and of two that offer the same the smaller id. What is left only tells apart two bids of one bidder, so
/// that the order in which bids come in never counts.
fn precedes(a: &Bid, b: &Bid) -> bool {
    if a.max_price_num != b.max_price_num {
        return a.max_price_num > b.max_price_num;
    }
    if id_less(&a.bidder_id, &b.bidder_id) {
        return true;
    }
    if id_less(&b.bidder_id, &a.bidder_id) {
        return false;
    }
    if a.quantity != b.quantity {
        return a.quantity > b.quantity;
    }
    a.deposit > b.deposit
}

/// The bids in the order in which they are served.
fn sorted(bids: &[Bid]) -> Vec<Bid> {
    let mut out: Vec<Bid> = Vec::new();
    let mut i = 0;
    while i < bids.len() {
        out.push(bids[i]);
        let mut j = i;
        while j > 0 && precedes(&out[j], &out[j - 1]) {
            let before = out[j - 1];
            out[j - 1] = out[j];
            out[j] = before;
            j -= 1;
        }
        i += 1;
    }
    out
}

/// It is for something, and the deposit covers it.
fn counts(bid: &Bid) -> bool {
    bid.quantity > 0 && bid.max_price_num > 0 && bid.deposit >= ceil_cost(bid.quantity, bid.max_price_num)
}

/// How much of a deposit is lost by whoever never opened their bid (`quantity` is 0 then): `forfeit`, or all of a deposit that is less.
pub fn forfeited(quantity: u64, deposit: u128, forfeit: u128) -> u128 {
    if quantity > 0 {
        0
    } else if deposit < forfeit {
        deposit
    } else {
        forfeit
    }
}

/// One price for everybody who gets something: the lowest that any of them offered, or 0 if nobody gets anything. Whoever offers more is served before whoever
/// offers less, until the lot is gone. Everybody has back what they paid in and don't owe. What is proved about it stands in `proof/`.
pub fn clear_uniform_batch(supply: u64, bids: &[Bid]) -> (u64, Vec<Allocation>) {
    let order = sorted(bids);
    let mut left = supply;
    let mut price: u64 = 0;
    let mut fills: Vec<u64> = Vec::new();
    let mut k = 0;
    while k < order.len() {
        let bid = order[k];
        let mut fill = 0;
        if left > 0 && counts(&bid) {
            fill = if bid.quantity <= left { bid.quantity } else { left };
            left -= fill;
            price = bid.max_price_num;
        }
        fills.push(fill);
        k += 1;
    }
    let mut allocs: Vec<Allocation> = Vec::new();
    let mut m = 0;
    while m < order.len() {
        let bid = order[m];
        let cost = ceil_cost(fills[m], price);
        allocs.push(Allocation { bidder_id: bid.bidder_id, filled_qty: fills[m], cost, refund: bid.deposit - cost });
        m += 1;
    }
    (price, allocs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn id(tag: u8) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[0] = tag;
        out[31] = tag;
        out
    }

    fn bid(tag: u8, max_price_num: u64, quantity: u64, deposit: u128) -> Bid {
        Bid { bidder_id: id(tag), max_price_num, quantity, deposit }
    }

    #[test]
    fn clear_uniform_batch_is_order_independent_across_all_permutations() {
        let bids = [
            bid(1, 3_000_000, 40, 150),
            bid(2, 2_000_000, 50, 120),
            bid(3, 2_000_000, 40, 100),
            bid(4, 1_000_000, 60, 70),
        ];
        let supply = 100u64;

        let baseline = clear_uniform_batch(supply, &bids);
        assert_eq!(baseline.0, 2_000_000);
        // Bidder 1 gets 40, bidder 2 gets 50, bidder 3 gets 10 (tied at 2.0, id(2) < id(3)), bidder 4 gets 0.
        assert_eq!(baseline.1[0], Allocation { bidder_id: id(1), filled_qty: 40, cost: 80, refund: 70 });
        assert_eq!(baseline.1[1], Allocation { bidder_id: id(2), filled_qty: 50, cost: 100, refund: 20 });
        assert_eq!(baseline.1[2], Allocation { bidder_id: id(3), filled_qty: 10, cost: 20, refund: 80 });
        assert_eq!(baseline.1[3], Allocation { bidder_id: id(4), filled_qty: 0, cost: 0, refund: 70 });

        // Verify all 24 permutations of the 4 bids yield the exact same (clearing_price, allocations).
        let perms: [[usize; 4]; 24] = [
            [0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
            [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
            [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
            [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0],
        ];
        for p in perms {
            let pb = [bids[p[0]], bids[p[1]], bids[p[2]], bids[p[3]]];
            assert_eq!(clear_uniform_batch(supply, &pb), baseline);
        }
    }

    #[test]
    fn uniform_price_improvement_and_exact_conservation() {
        let bids = vec![
            bid(10, 5_500_000, 30, 200),
            bid(20, 2_500_000, 30, 100),
            bid(30, 1_250_000, 50, 80),
        ];
        let supply = 80u64;

        let (clearing_price, allocs) = clear_uniform_batch(supply, &bids);
        assert_eq!(clearing_price, 1_250_000);

        let mut total_filled = 0u64;
        let mut total_cost = 0u128;
        let mut total_refund = 0u128;
        for a in &allocs {
            total_filled += a.filled_qty;
            total_cost += a.cost;
            total_refund += a.refund;
            let orig = bids.iter().find(|b| b.bidder_id == a.bidder_id).unwrap();
            if a.filled_qty > 0 {
                // Uniform price improvement: winner never pays more than their limit or clearing price
                assert!(clearing_price <= orig.max_price_num);
                assert_eq!(a.cost, ceil_cost(a.filled_qty, clearing_price));
                assert!(a.cost <= ceil_cost(a.filled_qty, orig.max_price_num));
            } else {
                assert_eq!(a.cost, 0);
            }
        }
        assert!(total_filled <= supply);
        assert_eq!(total_filled, 80);
        let total_deps: u128 = bids.iter().map(|b| b.deposit).sum();
        assert_eq!(total_cost + total_refund, total_deps);
    }

    #[test]
    fn empty_or_unfunded_bids_conserve_deposits() {
        let (price_empty, allocs_empty) = clear_uniform_batch(100, &[]);
        assert_eq!(price_empty, 0);
        assert!(allocs_empty.is_empty());

        let bids = [bid(1, 2_000_000, 100, 50)];
        // Deposit 50 < required 200 -> skipped and refunded in full
        let (price, allocs) = clear_uniform_batch(100, &bids);
        assert_eq!(price, 0);
        assert_eq!(allocs, vec![Allocation { bidder_id: id(1), filled_qty: 0, cost: 0, refund: 50 }]);
    }
}
