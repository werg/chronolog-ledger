//! Pure `#![no_std]` base for MEV-resistant uniform-clearing batch auctions and deterministic
//! intent solver selection (Spec 26).
//!
//! Written in Aeneas-friendly pure Rust with zero external dependencies and zero floating-point
//! arithmetic. Every function is strictly deterministic and permutation-invariant (order-independent):
//! any reordering of input bids or solver offers yields the exact same clearing price, allocations,
//! and winning solver.
#![no_std]
extern crate alloc;
use alloc::vec::Vec;

/// Fixed-point denominator for bid prices (`price = max_price_num / PRICE_SCALE`). Zero floats.
pub const PRICE_SCALE: u64 = 1_000_000;

/// Domain-separation prefix for commit-reveal auction bid commitments (Spec 26 §3.2).
pub const BID_COMMIT_TAG: &[u8] = b"chronolog-ledger/bid-commit/v1";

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

/// Deterministically selects the best intent solver offer satisfying `out_amount >= min_out`.
///
/// Picks the offer with the highest `out_amount`, tie-breaking by smallest `solver_id`.
/// Strictly order-independent across all permutations of `offers`.
pub fn select_best_solver(min_out: u128, offers: &[([u8; 32], u128)]) -> Option<([u8; 32], u128)> {
    let mut best: Option<([u8; 32], u128)> = None;
    let mut i = 0;
    while i < offers.len() {
        let (solver_id, out_amount) = offers[i];
        if out_amount >= min_out {
            match best {
                None => best = Some((solver_id, out_amount)),
                Some((best_id, best_out)) => {
                    if out_amount > best_out || (out_amount == best_out && id_less(&solver_id, &best_id)) {
                        best = Some((solver_id, out_amount));
                    }
                }
            }
        }
        i += 1;
    }
    best
}

/// FIPS 180-4 SHA-256 round constants.
const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_compress(state: &mut [u32; 8], block: &[u8]) {
    let mut w = [0u32; 64];
    let mut i = 0;
    while i < 16 {
        let j = i * 4;
        w[i] = u32::from_be_bytes([block[j], block[j + 1], block[j + 2], block[j + 3]]);
        i += 1;
    }
    while i < 64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        i += 1;
    }

    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];

    let mut r = 0;
    while r < 64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let temp1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[r]).wrapping_add(w[r]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let temp2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(temp1);
        d = c;
        c = b;
        b = a;
        a = temp1.wrapping_add(temp2);
        r += 1;
    }

    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

/// Self-contained `#![no_std]` FIPS 180-4 SHA-256.
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut state: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let mut offset = 0;
    while offset + 64 <= data.len() {
        sha256_compress(&mut state, &data[offset..offset + 64]);
        offset += 64;
    }

    let rest = &data[offset..];
    let mut end = [0u8; 128];
    let mut i = 0;
    while i < rest.len() {
        end[i] = rest[i];
        i += 1;
    }
    end[rest.len()] = 0x80;
    let size = if rest.len() < 56 { 64 } else { 128 };
    let bit_len = (data.len() as u64).wrapping_mul(8).to_be_bytes();
    let mut j = 0;
    while j < 8 {
        end[size - 8 + j] = bit_len[j];
        j += 1;
    }

    sha256_compress(&mut state, &end[0..64]);
    if size == 128 {
        sha256_compress(&mut state, &end[64..128]);
    }

    let mut digest = [0u8; 32];
    let mut k = 0;
    while k < 8 {
        let bytes = state[k].to_be_bytes();
        digest[k * 4] = bytes[0];
        digest[k * 4 + 1] = bytes[1];
        digest[k * 4 + 2] = bytes[2];
        digest[k * 4 + 3] = bytes[3];
        k += 1;
    }
    digest
}

/// Computes the canonical 32-byte SHA-256 bid commitment (Spec 26 §3.2):
/// `SHA-256("chronolog-ledger/bid-commit/v1" || round_id || bidder || be_u64(max_price_num) || be_u64(quantity) || salt)`
pub fn bid_commitment(
    round_id: &[u8; 32],
    bidder: &[u8; 32],
    max_price_num: u64,
    quantity: u64,
    salt: &[u8; 32],
) -> [u8; 32] {
    // 30 (tag) + 32 (round_id) + 32 (bidder) + 8 (max_price_num) + 8 (quantity) + 32 (salt) = 142 bytes
    let mut preimage = [0u8; 142];
    preimage[0..30].copy_from_slice(BID_COMMIT_TAG);
    preimage[30..62].copy_from_slice(round_id);
    preimage[62..94].copy_from_slice(bidder);
    preimage[94..102].copy_from_slice(&max_price_num.to_be_bytes());
    preimage[102..110].copy_from_slice(&quantity.to_be_bytes());
    preimage[110..142].copy_from_slice(salt);
    sha256(&preimage)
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
    fn sha256_matches_nist_vectors() {
        // ""
        assert_eq!(
            sha256(b""),
            [
                0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
                0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55,
            ]
        );
        // "abc"
        assert_eq!(
            sha256(b"abc"),
            [
                0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
                0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad,
            ]
        );
        // 56-byte message crossing two-block padding boundary
        assert_eq!(
            sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            [
                0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8, 0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
                0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67, 0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1,
            ]
        );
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

    #[test]
    fn select_best_solver_is_deterministic_and_order_independent() {
        let a = id(1);
        let b = id(2);
        let c = id(3);
        let offers_1 = [(c, 500u128), (b, 750u128), (a, 750u128)];
        let offers_2 = [(a, 750u128), (c, 500u128), (b, 750u128)];
        let offers_3 = [(b, 750u128), (a, 750u128), (c, 500u128)];

        // Highest out_amount = 750, tie-broken by smallest solver_id (id(1) < id(2))
        assert_eq!(select_best_solver(600, &offers_1), Some((a, 750)));
        assert_eq!(select_best_solver(600, &offers_2), Some((a, 750)));
        assert_eq!(select_best_solver(600, &offers_3), Some((a, 750)));
        // Below min_out -> None
        assert_eq!(select_best_solver(800, &offers_1), None);
    }

    #[test]
    fn bid_commitment_binds_all_fields() {
        let round = id(7);
        let bidder = id(9);
        let salt = id(42);
        let c0 = bid_commitment(&round, &bidder, 2_500_000, 100, &salt);
        assert_eq!(c0, bid_commitment(&round, &bidder, 2_500_000, 100, &salt));
        assert_ne!(c0, bid_commitment(&id(8), &bidder, 2_500_000, 100, &salt));
        assert_ne!(c0, bid_commitment(&round, &id(10), 2_500_000, 100, &salt));
        assert_ne!(c0, bid_commitment(&round, &bidder, 2_500_001, 100, &salt));
        assert_ne!(c0, bid_commitment(&round, &bidder, 2_500_000, 101, &salt));
        assert_ne!(c0, bid_commitment(&round, &bidder, 2_500_000, 100, &id(43)));
    }
}
