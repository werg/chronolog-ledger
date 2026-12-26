//! Pure fixed-point scoring, anti-overfitting query-budget accounting, milestone payout
//! conservation, and FIPS 180-4 SHA-256 key-commitment verification (Spec 25).
//!
//! Written in a `#![no_std]`-compatible, Aeneas-friendly pure Rust subset with zero floats and
//! zero external dependencies.

/// Maximum fixed-point score in parts per million (100.0000% = 1_000_000 ppm).
pub const MAX_SCORE_PPM: u64 = 1_000_000;

/// Monotonically consumes one evaluation query from a principal's per-benchmark cap.
/// Returns `None` when `used >= max_queries`.
pub fn consume_query_budget(used: u32, max_queries: u32) -> Option<u32> {
    if used >= max_queries {
        return None;
    }
    Some(used + 1)
}

/// Checks whether a ZK-verified evaluation score qualifies for bounty payout:
/// - `score_ppm <= MAX_SCORE_PPM` and `threshold_ppm <= MAX_SCORE_PPM`
/// - `fuel_used <= max_fuel`
/// - `score_ppm >= threshold_ppm`
/// - When a prior winner exists (`best_score_ppm > 0`), the score must strictly improve on
///   `best_score_ppm` and clear `best_score_ppm + min_improvement_ppm`.
pub fn qualifies_for_bounty(
    score_ppm: u64,
    threshold_ppm: u64,
    best_score_ppm: u64,
    min_improvement_ppm: u64,
    fuel_used: u64,
    max_fuel: u64,
) -> bool {
    if score_ppm > MAX_SCORE_PPM || threshold_ppm > MAX_SCORE_PPM || fuel_used > max_fuel {
        return false;
    }
    if score_ppm < threshold_ppm {
        return false;
    }
    if best_score_ppm > 0 {
        let floor = best_score_ppm.saturating_add(min_improvement_ppm);
        if score_ppm <= best_score_ppm || score_ppm < floor {
            return false;
        }
    }
    true
}

/// Computes the deterministic integer milestone payout (zero floats, overflow-free for all `u128`):
/// - Returns `0` if inputs are out of range or `score_ppm < threshold_ppm`.
/// - Returns full `remaining_bounty` when `score_ppm >= target_ppm`.
/// - Otherwise returns exact integer `floor(remaining_bounty * score_ppm / target_ppm)`,
///   which is strictly `<= remaining_bounty`.
pub fn milestone_payout(
    remaining_bounty: u128,
    score_ppm: u64,
    threshold_ppm: u64,
    target_ppm: u64,
) -> u128 {
    if remaining_bounty == 0
        || score_ppm > MAX_SCORE_PPM
        || threshold_ppm > target_ppm
        || target_ppm > MAX_SCORE_PPM
        || score_ppm < threshold_ppm
    {
        return 0;
    }
    if score_ppm >= target_ppm {
        return remaining_bounty;
    }
    let denom = target_ppm as u128;
    let numer = score_ppm as u128;
    let q = remaining_bounty / denom;
    let r = remaining_bounty % denom;
    q * numer + (r * numer) / denom
}

/// FIPS 180-4 SHA-256 round constants.
const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// Self-contained FIPS 180-4 SHA-256 digest.
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut state = [
        0x6a09e667u32, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let mut blocks = data.chunks_exact(64);
    for block in &mut blocks {
        compress(&mut state, block);
    }
    let rest = blocks.remainder();
    let mut end = [0u8; 128];
    end[..rest.len()].copy_from_slice(rest);
    end[rest.len()] = 0x80;
    let size = if rest.len() < 56 { 64 } else { 128 };
    let bit_len = (data.len() as u64).wrapping_mul(8);
    end[size - 8..size].copy_from_slice(&bit_len.to_be_bytes());
    for block in end[..size].chunks_exact(64) {
        compress(&mut state, block);
    }
    let mut digest = [0u8; 32];
    for (out, x) in digest.chunks_exact_mut(4).zip(state) {
        out.copy_from_slice(&x.to_be_bytes());
    }
    digest
}

fn compress(state: &mut [u32; 8], block: &[u8]) {
    let mut w = [0u32; 16];
    for (x, bytes) in w.iter_mut().zip(block.chunks_exact(4)) {
        *x = u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    macro_rules! round {
        ($a:ident $b:ident $c:ident $d:ident $e:ident $f:ident $g:ident $h:ident, $k:expr, $w:expr) => {
            let sum = $e.rotate_right(6) ^ $e.rotate_right(11) ^ $e.rotate_right(25);
            let t = $h
                .wrapping_add(sum)
                .wrapping_add($g ^ ($e & ($f ^ $g)))
                .wrapping_add($k)
                .wrapping_add($w);
            let sum = $a.rotate_right(2) ^ $a.rotate_right(13) ^ $a.rotate_right(22);
            $d = $d.wrapping_add(t);
            $h = t.wrapping_add(sum).wrapping_add(($a & $b) | ($c & ($a | $b)));
        };
    }
    macro_rules! rounds {
        ($k:expr, $w:expr; $i0:literal $i1:literal $i2:literal $i3:literal $i4:literal $i5:literal $i6:literal $i7:literal) => {
            round!(a b c d e f g h, $k[$i0], $w[$i0]);
            round!(h a b c d e f g, $k[$i1], $w[$i1]);
            round!(g h a b c d e f, $k[$i2], $w[$i2]);
            round!(f g h a b c d e, $k[$i3], $w[$i3]);
            round!(e f g h a b c d, $k[$i4], $w[$i4]);
            round!(d e f g h a b c, $k[$i5], $w[$i5]);
            round!(c d e f g h a b, $k[$i6], $w[$i6]);
            round!(b c d e f g h a, $k[$i7], $w[$i7]);
        };
    }
    for (n, k) in K.chunks_exact(16).enumerate() {
        if n > 0 {
            for i in 0..16 {
                let (x, y) = (w[(i + 1) % 16], w[(i + 14) % 16]);
                let s = x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3);
                let t = y.rotate_right(17) ^ y.rotate_right(19) ^ (y >> 10);
                w[i] = w[i].wrapping_add(s).wrapping_add(w[(i + 9) % 16]).wrapping_add(t);
            }
        }
        rounds!(k, w; 0 1 2 3 4 5 6 7);
        rounds!(k, w; 8 9 10 11 12 13 14 15);
    }
    for (x, y) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
        *x = x.wrapping_add(y);
    }
}

/// Constant-time verification that `SHA-256(key) == commitment`.
pub fn verify_key_commitment(key: &[u8], commitment: &[u8; 32]) -> bool {
    let digest = sha256(key);
    let mut diff = 0u8;
    let mut i = 0;
    while i < 32 {
        diff |= digest[i] ^ commitment[i];
        i += 1;
    }
    diff == 0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn query_budget_is_monotonic_and_capped() {
        assert_eq!(consume_query_budget(0, 0), None);
        assert_eq!(consume_query_budget(0, 3), Some(1));
        assert_eq!(consume_query_budget(1, 3), Some(2));
        assert_eq!(consume_query_budget(2, 3), Some(3));
        assert_eq!(consume_query_budget(3, 3), None);
        assert_eq!(consume_query_budget(u32::MAX, u32::MAX), None);
    }

    #[test]
    fn bounty_qualification_gates_threshold_improvement_and_fuel() {
        // First winner: threshold & fuel must hold
        assert!(qualifies_for_bounty(700_000, 700_000, 0, 50_000, 100, 1_000));
        assert!(!qualifies_for_bounty(699_999, 700_000, 0, 50_000, 100, 1_000));
        assert!(!qualifies_for_bounty(700_000, 700_000, 0, 50_000, 1_001, 1_000));
        assert!(!qualifies_for_bounty(MAX_SCORE_PPM + 1, 700_000, 0, 50_000, 100, 1_000));

        // Subsequent winner: must strictly beat prior best by min_improvement_ppm
        assert!(!qualifies_for_bounty(749_999, 700_000, 700_000, 50_000, 100, 1_000));
        assert!(qualifies_for_bounty(750_000, 700_000, 700_000, 50_000, 100, 1_000));

        // Even with min_improvement_ppm = 0, equal score does NOT qualify
        assert!(!qualifies_for_bounty(700_000, 700_000, 700_000, 0, 100, 1_000));
        assert!(qualifies_for_bounty(700_001, 700_000, 700_000, 0, 100, 1_000));
    }

    #[test]
    fn milestone_payout_conserves_bounty_and_is_overflow_safe() {
        // Below threshold -> 0
        assert_eq!(milestone_payout(1_000, 699_999, 700_000, 900_000), 0);
        // Partial milestone -> floor(1_000 * 750_000 / 1_000_000) = 750
        assert_eq!(milestone_payout(1_000, 750_000, 700_000, 1_000_000), 750);
        // At or above target -> full remaining bounty
        assert_eq!(milestone_payout(1_000, 900_000, 700_000, 900_000), 1_000);
        assert_eq!(milestone_payout(1_000, 980_000, 700_000, 900_000), 1_000);
        // Invalid score > MAX_SCORE_PPM -> 0
        assert_eq!(milestone_payout(1_000, MAX_SCORE_PPM + 1, 700_000, 900_000), 0);
        // Monotonicity and conservation across scores
        let mut prev = 0u128;
        for score in (700_000..=1_000_000).step_by(25_000) {
            let p = milestone_payout(10_000, score, 700_000, 950_000);
            assert!(p >= prev);
            assert!(p <= 10_000);
            prev = p;
        }
        // Overflow safety at u128::MAX
        let huge = milestone_payout(u128::MAX, 999_999, 500_000, 1_000_000);
        assert!(huge < u128::MAX);
        assert!(huge > u128::MAX - (u128::MAX / 500_000));
    }

    #[test]
    fn sha256_matches_nist_fips_180_4_vectors() {
        // Empty string
        assert_eq!(
            sha256(b""),
            [
                0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14,
                0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
                0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c,
                0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55,
            ]
        );
        // "abc"
        assert_eq!(
            sha256(b"abc"),
            [
                0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
                0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
                0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
                0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad,
            ]
        );
        // 56-byte NIST two-block vector
        assert_eq!(
            sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            [
                0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8,
                0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
                0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67,
                0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1,
            ]
        );
        // Key commitment verification
        let key = b"mode-b-aes256-content-key-32byte";
        let commit = sha256(key);
        assert!(verify_key_commitment(key, &commit));
        assert!(!verify_key_commitment(b"wrong-key", &commit));
        let mut flipped = commit;
        flipped[31] ^= 1;
        assert!(!verify_key_commitment(key, &flipped));
    }
}
