//! What a batch of bids comes to (Spec 26 §3): one price for everybody, and who gets how much. It depends on the bids alone and not on the order they come in.
#![no_std]
extern crate alloc;
use alloc::vec::Vec;

/// Fixed-point denominator for bid prices (`price = max_price_num / PRICE_SCALE`). Zero floats.
pub const PRICE_SCALE: u64 = 1_000_000;

/// A single revealed bid in a uniform-clearing batch auction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bid {
    pub bidder_id: [u8; 32],
    pub max_price_num: u64,
    pub quantity: u64,
}

/// The settlement outcome for one bidder in a cleared uniform-clearing batch auction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Allocation {
    pub bidder_id: [u8; 32],
    pub filled_qty: u64,
    pub cost: u128,
    pub refund: u128,
}

/// Exact ceiling payment `ceil(qty * price_num / PRICE_SCALE)` in `u128` without overflow.
///
/// Since `u64::MAX as u128 * u64::MAX as u128 + (PRICE_SCALE - 1) < u128::MAX`, this never overflows.
pub fn ceil_cost(qty: u64, price_num: u64) -> u128 {
    let prod = (qty as u128) * (price_num as u128);
    let scale = PRICE_SCALE as u128;
    (prod + (scale - 1)) / scale
}

/// Lexicographical comparison `a < b` on 32-byte identifiers (Aeneas-friendly explicit loop).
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

/// Canonical total order on `(Bid, deposit)` pairs:
/// 1. Higher `max_price_num` first (`DESC`)
/// 2. Smaller `bidder_id` first (`ASC`)
/// 3. Tie-breakers on `(quantity DESC, deposit DESC)` so even duplicate `bidder_id` multisets
///    are strictly permutation-invariant.
fn precedes(a_bid: &Bid, a_dep: u128, b_bid: &Bid, b_dep: u128) -> bool {
    if a_bid.max_price_num != b_bid.max_price_num {
        return a_bid.max_price_num > b_bid.max_price_num;
    }
    if a_bid.bidder_id != b_bid.bidder_id {
        return id_less(&a_bid.bidder_id, &b_bid.bidder_id);
    }
    if a_bid.quantity != b_bid.quantity {
        return a_bid.quantity > b_bid.quantity;
    }
    a_dep > b_dep
}

/// Clears a uniform-price batch auction deterministically and order-independently.
///
/// - Pairs `bids[i]` with `deposits[i]` up to `min(bids.len(), deposits.len())`.
/// - Sorts canonically by `(max_price_num DESC, bidder_id ASC, ...)`, guaranteeing identical
///   `clearing_price` and `Vec<Allocation>` under every permutation of the inputs.
/// - Allocates up to `supply` among eligible bids (`quantity > 0`, `max_price_num > 0`,
///   and `deposit >= ceil_cost(quantity, max_price_num)`).
/// - Charges every filled bidder the uniform `clearing_price` (lowest `max_price_num` among
///   filled bids, or `0` if none fill) and refunds `deposit - cost`.
/// - Guarantees exact conservation: `sum(filled_qty) <= supply` and for every allocation,
///   `cost + refund == deposit`.
pub fn clear_uniform_batch(supply: u64, bids: &[Bid], deposits: &[u128]) -> (u64, Vec<Allocation>) {
    let n = if bids.len() < deposits.len() { bids.len() } else { deposits.len() };
    let mut sorted_bids: Vec<Bid> = Vec::new();
    let mut sorted_deps: Vec<u128> = Vec::new();

    // Canonical insertion sort (strictly deterministic, small bounded N).
    let mut i = 0;
    while i < n {
        let bid = bids[i];
        let dep = deposits[i];
        sorted_bids.push(bid);
        sorted_deps.push(dep);
        let mut j = i;
        while j > 0 && precedes(&sorted_bids[j], sorted_deps[j], &sorted_bids[j - 1], sorted_deps[j - 1]) {
            let tmp_b = sorted_bids[j - 1];
            sorted_bids[j - 1] = sorted_bids[j];
            sorted_bids[j] = tmp_b;
            let tmp_d = sorted_deps[j - 1];
            sorted_deps[j - 1] = sorted_deps[j];
            sorted_deps[j] = tmp_d;
            j -= 1;
        }
        i += 1;
    }

    // Pass 1: allocate supply greedily in canonical order and determine uniform clearing price.
    let mut remaining = supply;
    let mut clearing_price: u64 = 0;
    let mut fills: Vec<u64> = Vec::new();
    let mut k = 0;
    while k < n {
        let bid = sorted_bids[k];
        let dep = sorted_deps[k];
        let eligible = bid.quantity > 0
            && bid.max_price_num > 0
            && dep >= ceil_cost(bid.quantity, bid.max_price_num);
        if remaining > 0 && eligible {
            let fill = if bid.quantity <= remaining { bid.quantity } else { remaining };
            fills.push(fill);
            remaining -= fill;
            clearing_price = bid.max_price_num;
        } else {
            fills.push(0);
        }
        k += 1;
    }

    // Pass 2: compute uniform cost and exact refund for every bidder.
    let mut allocs: Vec<Allocation> = Vec::new();
    let mut m = 0;
    while m < n {
        let bid = sorted_bids[m];
        let dep = sorted_deps[m];
        let filled_qty = fills[m];
        let cost = if filled_qty > 0 { ceil_cost(filled_qty, clearing_price) } else { 0 };
        let refund = dep - cost;
        allocs.push(Allocation {
            bidder_id: bid.bidder_id,
            filled_qty,
            cost,
            refund,
        });
        m += 1;
    }

    (clearing_price, allocs)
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

    #[test]
    fn clear_uniform_batch_is_order_independent_across_all_permutations() {
        let bids = [
            Bid { bidder_id: id(1), max_price_num: 3_000_000, quantity: 40 },
            Bid { bidder_id: id(2), max_price_num: 2_000_000, quantity: 50 },
            Bid { bidder_id: id(3), max_price_num: 2_000_000, quantity: 40 },
            Bid { bidder_id: id(4), max_price_num: 1_000_000, quantity: 60 },
        ];
        let deps = [150u128, 120u128, 100u128, 70u128];
        let supply = 100u64;

        let baseline = clear_uniform_batch(supply, &bids, &deps);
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
            let pd = [deps[p[0]], deps[p[1]], deps[p[2]], deps[p[3]]];
            assert_eq!(clear_uniform_batch(supply, &pb, &pd), baseline);
        }
    }

    #[test]
    fn uniform_price_improvement_and_exact_conservation() {
        let bids = vec![
            Bid { bidder_id: id(10), max_price_num: 5_500_000, quantity: 30 },
            Bid { bidder_id: id(20), max_price_num: 2_500_000, quantity: 30 },
            Bid { bidder_id: id(30), max_price_num: 1_250_000, quantity: 50 },
        ];
        let deps = vec![200u128, 100u128, 80u128];
        let supply = 80u64;

        let (clearing_price, allocs) = clear_uniform_batch(supply, &bids, &deps);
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
        let total_deps: u128 = deps.iter().sum();
        assert_eq!(total_cost + total_refund, total_deps);
    }

    #[test]
    fn empty_or_unfunded_bids_conserve_deposits() {
        let (price_empty, allocs_empty) = clear_uniform_batch(100, &[], &[]);
        assert_eq!(price_empty, 0);
        assert!(allocs_empty.is_empty());

        let bids = [Bid { bidder_id: id(1), max_price_num: 2_000_000, quantity: 100 }];
        // Deposit 50 < required 200 -> skipped and refunded in full
        let (price, allocs) = clear_uniform_batch(100, &bids, &[50]);
        assert_eq!(price, 0);
        assert_eq!(allocs, vec![Allocation { bidder_id: id(1), filled_qty: 0, cost: 0, refund: 50 }]);
    }
}
