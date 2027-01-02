//! Pure price curve, epoch snapshot, seasoning bucket accounting, slashing/deposit shares,
//! and place state transitions for the `admission` identity tree contract (Design T §§2, 3.3, 4.1–4.2, 6.4).
//!
//! `no_std`, no allocation, no dependencies. What is proved about these functions stands in `proof/AdmissionRulesProof.lean`.
#![no_std]

/// Scale factor for Q16 fixed-point values (`2^16`).
pub const Q: u64 = 65_536;
/// Scale factor `Q` as `u128`.
pub const Q_U128: u128 = 65_536;
/// Maximum allowed base price (`2^64 - 1`).
pub const MAX_BASE: u128 = 18_446_744_073_709_551_615;
/// Maximum allowed exponent `40 * Q` in Q16 fixed point.
pub const MAX_EXPONENT_Q: u128 = 2_621_440;
/// Largest Q16 excess accepted by `price` (`7.569...` layers).
pub const MAX_ACCEPTED_EXCESS: u64 = 496_053;
/// First Q16 excess refused by `price`.
pub const FIRST_REFUSED_EXCESS: u64 = 496_054;
/// Maximum tree depth (`1..=32`).
pub const MAX_DEPTH: usize = 32;
/// Number of layer slots including unused index `0` (`0..=32`).
pub const LAYERS: usize = 33;
/// Maximum number of founder branches.
pub const MAX_BRANCHES: usize = 64;
/// Floor for per-layer subtree mean `M_j`.
pub const MIN_MEAN: u64 = 8;
/// Bond multiple of the admission fee (`bond = 2 * fee`).
pub const BOND_MULTIPLE: u128 = 2;
/// Epochs required before a non-founder place is seasoned.
pub const SEASONING_EPOCHS: u32 = 2;
/// Number of ring-buffer buckets for unseasoned places (`epoch % 4`).
pub const FRESH_BUCKETS: usize = 4;
/// Epochs required before a non-founder place enters `counted`.
pub const COUNTED_EPOCHS: u32 = 1;
/// Epochs required before a bond matures and a place enters `tenured`.
pub const TENURED_EPOCHS: u32 = 13;
/// Epochs a `careless` voucher is barred from vouching.
pub const BAR_CARELESS_EPOCHS: u32 = 6;
/// Epochs a `complicit` voucher (or earlier account of a `double`) is out of `counted` and `tenured`.
pub const PENALTY_COMPLICIT_EPOCHS: u32 = 13;
/// Epochs after a cleared challenge during which a new challenge requires the higher deposit (`8 b`).
pub const COOLING_EPOCHS: u32 = 6;
/// Epochs within which a named founder must claim their place via `found` (§6.4).
pub const FOUNDER_CLAIM_EPOCHS: u32 = 2;
/// Minimum epochs after `return` before a returned place counts or may vouch again (§3.3.1 rule 4).
pub const RETURN_COOLDOWN_EPOCHS: u32 = 1;
/// Standard challenge deposit multiple (`2 b`).
pub const DEPOSIT_MULTIPLE: u128 = 2;
/// Cooling-off challenge deposit multiple (`8 b`).
pub const COOLING_DEPOSIT_MULTIPLE: u128 = 8;
/// Challenger appeal deposit multiple (`4 b`).
pub const APPEAL_DEPOSIT_MULTIPLE: u128 = 4;
/// Maximum `u32` value (`2^32 - 1`).
pub const MAX_U32: u32 = 4_294_967_295;
/// Sentinel `barred_until` value meaning permanently barred from vouching (`complicit`, §3.3).
pub const BARRED_FOREVER: u32 = 4_294_967_295;
/// Maximum `u64` value (`2^64 - 1`).
pub const MAX_U64: u64 = 18_446_744_073_709_551_615;
/// Largest `u128` whose double fits in `u128` (`floor((2^128 - 1) / 2)`).
pub const HALF_U128: u128 = 170_141_183_460_469_231_731_687_303_715_884_105_727;
/// Largest `u128` whose triple fits in `u128` (`(2^128 - 1) / 3`).
pub const THIRD_U128: u128 = 113_427_455_640_312_821_154_458_202_477_256_070_485;

/// Piecewise-linear base-2 logarithm in Q16 fixed point (`Q = 65536`),
/// exact at powers of two and linear between them (§2.6). Returns `0` for `n <= 1`.
pub fn lg(n: u64) -> u64 {
    if n <= 1 {
        return 0;
    }
    let mut k: u64 = 0;
    let mut p: u64 = 1;
    let half = n / 2;
    while p <= half {
        p *= 2;
        k += 1;
    }
    let rem = (n - p) as u128;
    let frac = (rem * Q_U128) / (p as u128);
    k * Q + (frac as u64)
}

fn mul_bit(acc: u128, bit: u128, factor: u128) -> u128 {
    if bit == 1 {
        acc * factor
    } else {
        acc
    }
}

/// Exact `2^i` for `0 <= i < 64` (used by `price` with `0 <= i <= 40`).
fn pow2_u40(i: u128) -> u128 {
    let r1 = mul_bit(1, i % 2, 2);
    let i1 = i / 2;
    let r2 = mul_bit(r1, i1 % 2, 4);
    let i2 = i1 / 2;
    let r3 = mul_bit(r2, i2 % 2, 16);
    let i3 = i2 / 2;
    let r4 = mul_bit(r3, i3 % 2, 256);
    let i4 = i3 / 2;
    let r5 = mul_bit(r4, i4 % 2, 65_536);
    let i5 = i4 / 2;
    mul_bit(r5, i5 % 2, 4_294_967_296)
}

/// Admission fee `base * 2^(E*(E+3)/2)` in integer arithmetic (§2.6).
/// Returns `None` if `base == 0`, `base > MAX_BASE`, or the exponent exceeds `40 * Q`.
pub fn price(base: u128, e: u64) -> Option<u128> {
    if base == 0 || base > MAX_BASE {
        return None;
    }
    let eu = e as u128;
    let sq = eu * eu;
    let sq_q = sq / Q_U128;
    let lin = 3 * eu;
    let sum = sq_q + lin;
    let t = sum / 2;
    if t > MAX_EXPONENT_Q {
        return None;
    }
    let i = t / Q_U128;
    let f = t % Q_U128;
    let qf = Q_U128 + f;
    let pow = pow2_u40(i);
    let prod = base * qf;
    let scaled = prod * pow;
    Some(scaled / Q_U128)
}

/// Bond required for an admission fee (`2 * fee`), or `None` on overflow.
pub fn bond_of(fee: u128) -> Option<u128> {
    if fee > HALF_U128 {
        None
    } else {
        Some(2 * fee)
    }
}

/// Total amount the voucher brings for an admission (`3 * fee = fee + bond`), or `None` on overflow.
pub fn total_cost(fee: u128) -> Option<u128> {
    if fee > THIRD_U128 {
        None
    } else {
        Some(3 * fee)
    }
}

/// Refundable bond `pays - fee` when an admission brings `pays` for computed `fee` (§3.2).
/// Returns `None` if `3 * fee` overflows or `pays < 3 * fee`; any amount above `3 * fee`
/// is added to the refundable bond so nothing paid in is lost.
pub fn admission_bond(fee: u128, pays: u128) -> Option<u128> {
    match total_cost(fee) {
        None => None,
        Some(min_pays) => {
            if pays < min_pays {
                None
            } else {
                Some(pays - fee)
            }
        }
    }
}

/// Whether a founder offer expiring at `until_epoch` may still be claimed at `current_epoch` (§6.4).
pub fn founder_offer_open(until_epoch: u32, current_epoch: u32) -> bool {
    current_epoch < until_epoch
}

/// Result of an epoch snapshot (§2.2, §2.4, §2.6).
#[derive(Copy, Clone)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Snapshot {
    /// Global frontier `x` in Q16 fixed point.
    pub x: u64,
    /// Per-layer subtree means `means[d]` (`means[0] == 0`; `means[1..=32] >= 8`).
    pub means: [u64; 33],
}

fn row_sum(s: &[u32], branches: usize, depth: usize) -> u128 {
    let base = depth * branches;
    let mut sum: u128 = 0;
    let mut r: usize = 0;
    while r < branches {
        sum += s[base + r] as u128;
        r += 1;
    }
    sum
}

fn capped_row_sum(s: &[u32], branches: usize, depth: usize, cap: u128) -> u128 {
    let base = depth * branches;
    let mut sum: u128 = 0;
    let mut r: usize = 0;
    while r < branches {
        let v = s[base + r] as u128;
        sum += if v < cap { v } else { cap };
        r += 1;
    }
    sum
}

/// Compute the epoch snapshot `(x, means)` from a row-major flat table `s` of seasoned filling
/// places where row `d` (`0 <= d < s.len() / branches`, row `0` unused, row `1` founders) has
/// `branches` entries `s[d * branches + r]` (§2.6).
pub fn snapshot(s: &[u32], branches: usize, founders_live: u32) -> Snapshot {
    let mut means = [8u64; 33];
    means[0] = 0;
    if branches == 0 {
        return Snapshot { x: Q, means };
    }
    let rows = s.len() / branches;
    let depth_count = if rows > LAYERS { LAYERS } else { rows };
    let mut below: u128 = 0;
    let mut d: usize = depth_count;
    while d > 1 {
        d -= 1;
        let raw_d = row_sum(s, branches, d);
        below += raw_d;
        if raw_d > 0 {
            let m = below / raw_d;
            let clamped = if m > MAX_U64 as u128 {
                MAX_U64
            } else if m > MIN_MEAN as u128 {
                m as u64
            } else {
                MIN_MEAN
            };
            means[d] = clamped;
        }
    }
    let mut c: u128 = founders_live as u128;
    let mut e: u128 = founders_live as u128;
    let mut g: u128 = Q_U128;
    let mut x: u128 = Q_U128;
    let mut d2: usize = 2;
    let r_u128 = branches as u128;
    while d2 < depth_count && c > 0 && g > 0 {
        let four_e = 4 * e;
        let two_c = 2 * c;
        c = if four_e > two_c { four_e } else { two_c };
        let cap = (c + r_u128 - 1) / r_u128;
        e = capped_row_sum(s, branches, d2, cap);
        let phi_raw = (2 * e * Q_U128) / c;
        let phi = if phi_raw < Q_U128 { phi_raw } else { Q_U128 };
        g = (g * phi) / Q_U128;
        if g > 0 {
            x += g;
        }
        d2 += 1;
    }
    Snapshot { x: x as u64, means }
}

/// Compute layer capacities `c_d` (`d = 1..depth_count`) for the same row-major table `s` (§2.2).
pub fn layer_capacities(s: &[u32], branches: usize, founders_live: u32) -> [u128; 33] {
    let mut caps = [0u128; 33];
    if branches == 0 {
        return caps;
    }
    let rows = s.len() / branches;
    let depth_count = if rows > LAYERS { LAYERS } else { rows };
    if depth_count <= 1 {
        return caps;
    }
    let mut c: u128 = founders_live as u128;
    let mut e: u128 = founders_live as u128;
    caps[1] = c;
    let mut d: usize = 2;
    let r_u128 = branches as u128;
    while d < depth_count && c > 0 {
        let four_e = 4 * e;
        let two_c = 2 * c;
        c = if four_e > two_c { four_e } else { two_c };
        caps[d] = c;
        let cap = (c + r_u128 - 1) / r_u128;
        e = capped_row_sum(s, branches, d, cap);
        d += 1;
    }
    caps
}

/// An ancestor `(depth, size)` of a candidate admission, before the admission.
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct Ancestor {
    pub depth: u8,
    pub size: u32,
}

/// The four excess components and their maximum, all in Q16 fixed point (§2.1–§2.6).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct ExcessParts {
    pub deep: u64,
    pub thin: u64,
    pub fat: u64,
    pub wide: u64,
    pub value: u64,
}

/// Compute all four excess components (`deep`, `thin`, `fat`, `wide`) and their maximum `value` (§2.6).
pub fn excess_parts(
    depth: u8,
    x: u64,
    means: &[u64],
    ancestors: &[Ancestor],
    open_bonds: u32,
) -> ExcessParts {
    let deep = if depth <= 1 {
        0
    } else {
        let target = ((depth - 1) as u64) * Q;
        if target > x { target - x } else { 0 }
    };
    let mut thin: u64 = 0;
    let mut fat: u64 = 0;
    let mut idx: usize = 0;
    while idx < ancestors.len() {
        let anc = ancestors[idx];
        let j = anc.depth;
        let size = if anc.size == 0 { 1u64 } else { anc.size as u64 };
        let j_idx = j as usize;
        let mean = if j_idx < means.len() {
            let m = means[j_idx];
            if m == 0 { MIN_MEAN } else { m }
        } else {
            MIN_MEAN
        };
        if depth > j && depth - j >= 2 {
            let span = ((depth - j - 2) as u64) * Q;
            let ls = lg(size);
            if span > ls {
                let cand = span - ls;
                if cand > thin {
                    thin = cand;
                }
            }
        }
        let ls1 = lg(size + 1);
        let lm = lg(mean) + 2 * Q;
        if ls1 > lm {
            let cand = ls1 - lm;
            if cand > fat {
                fat = cand;
            }
        }
        idx += 1;
    }
    let lw = lg((open_bonds as u64) + 1);
    let wide = if lw > 3 * Q { lw - 3 * Q } else { 0 };
    let m1 = if deep > thin { deep } else { thin };
    let m2 = if fat > wide { fat } else { wide };
    let value = if m1 > m2 { m1 } else { m2 };
    ExcessParts { deep, thin, fat, wide, value }
}

/// Scalar Q16 excess `E = max(deep, thin, fat, wide)` (§2.6).
pub fn excess(
    depth: u8,
    x: u64,
    means: &[u64],
    ancestors: &[Ancestor],
    open_bonds: u32,
) -> u64 {
    excess_parts(depth, x, means, ancestors, open_bonds).value
}

/// Effective epoch number at `at_ms`, clamped below by `stored` so a slow or backward clock
/// never moves the epoch back (§1.1).
pub fn epoch_of(begun_ms: u64, epoch_ms: u64, at_ms: u64, stored: u32) -> u32 {
    if epoch_ms == 0 || at_ms < begun_ms {
        return stored;
    }
    let elapsed = at_ms - begun_ms;
    let raw = elapsed / epoch_ms;
    if raw >= 4_294_967_295 {
        return MAX_U32;
    }
    let now = raw as u32;
    if now > stored { now } else { stored }
}

fn sat_add_u32(a: u32, b: u32) -> u32 {
    let rem = MAX_U32 - b;
    if a > rem {
        MAX_U32
    } else {
        a + b
    }
}

/// Seasoned count and 4-slot ring buffer of unseasoned admissions (`fresh[epoch % 4]`)
/// for a single `(depth, branch)` cell (§1.1, §6.4).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct Buckets {
    pub epoch: u32,
    pub seasoned: u32,
    pub b0: u32,
    pub b1: u32,
    pub b2: u32,
    pub b3: u32,
}

/// Which of the four `fresh` ring-buffer slots come of age during an epoch turn (§6.4).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct Matured {
    pub b0: bool,
    pub b1: bool,
    pub b2: bool,
    pub b3: bool,
}

/// Record `count` newly admitted (unseasoned) places in the current epoch's bucket (`epoch % 4`).
pub fn add_fresh(b: Buckets, count: u32) -> Buckets {
    let m = b.epoch % 4;
    if m == 0 {
        Buckets { epoch: b.epoch, seasoned: b.seasoned, b0: sat_add_u32(b.b0, count), b1: b.b1, b2: b.b2, b3: b.b3 }
    } else if m == 1 {
        Buckets { epoch: b.epoch, seasoned: b.seasoned, b0: b.b0, b1: sat_add_u32(b.b1, count), b2: b.b2, b3: b.b3 }
    } else if m == 2 {
        Buckets { epoch: b.epoch, seasoned: b.seasoned, b0: b.b0, b1: b.b1, b2: sat_add_u32(b.b2, count), b3: b.b3 }
    } else {
        Buckets { epoch: b.epoch, seasoned: b.seasoned, b0: b.b0, b1: b.b1, b2: b.b2, b3: sat_add_u32(b.b3, count) }
    }
}

/// Which `fresh/<slot>` buckets come of age when advancing from `from_epoch` to `to_epoch`.
pub fn matured_buckets(from_epoch: u32, to_epoch: u32) -> Matured {
    if to_epoch <= from_epoch {
        return Matured { b0: false, b1: false, b2: false, b3: false };
    }
    let delta = to_epoch - from_epoch;
    if delta >= 4 {
        return Matured { b0: true, b1: true, b2: true, b3: true };
    }
    let m = from_epoch % 4;
    if delta == 1 {
        Matured { b0: m == 1, b1: m == 2, b2: m == 3, b3: m == 0 }
    } else if delta == 2 {
        // A `match`, as Aeneas gives ill-typed Lean for `==` under `||`
        match m {
            0 => Matured { b0: true, b1: false, b2: false, b3: true },
            1 => Matured { b0: true, b1: true, b2: false, b3: false },
            2 => Matured { b0: false, b1: true, b2: true, b3: false },
            _ => Matured { b0: false, b1: false, b2: true, b3: true },
        }
    } else {
        Matured { b0: m != 2, b1: m != 3, b2: m != 0, b3: m != 1 }
    }
}

/// Advance a bucket cell by one epoch, maturing slot `((epoch % 4) + 3) % 4` into `seasoned`.
/// If `epoch == MAX_U32`, returns `b` unchanged.
pub fn turn_one(b: Buckets) -> Buckets {
    if b.epoch == MAX_U32 {
        return b;
    }
    let m = b.epoch % 4;
    let next_epoch = b.epoch + 1;
    if m == 1 {
        let s = sat_add_u32(b.seasoned, b.b0);
        Buckets { epoch: next_epoch, seasoned: s, b0: 0, b1: b.b1, b2: b.b2, b3: b.b3 }
    } else if m == 2 {
        let s = sat_add_u32(b.seasoned, b.b1);
        Buckets { epoch: next_epoch, seasoned: s, b0: b.b0, b1: 0, b2: b.b2, b3: b.b3 }
    } else if m == 3 {
        let s = sat_add_u32(b.seasoned, b.b2);
        Buckets { epoch: next_epoch, seasoned: s, b0: b.b0, b1: b.b1, b2: 0, b3: b.b3 }
    } else {
        let s = sat_add_u32(b.seasoned, b.b3);
        Buckets { epoch: next_epoch, seasoned: s, b0: b.b0, b1: b.b1, b2: b.b2, b3: 0 }
    }
}

/// Advance a bucket cell from `b.epoch` to `max(b.epoch, to_epoch)` in O(1) work
/// (reading at most 4 buckets however many epochs elapsed; §6.4).
pub fn turn(b: Buckets, to_epoch: u32) -> Buckets {
    if to_epoch <= b.epoch {
        return b;
    }
    let delta = to_epoch - b.epoch;
    if delta >= 4 {
        let s1 = sat_add_u32(b.seasoned, b.b0);
        let s2 = sat_add_u32(s1, b.b1);
        let s3 = sat_add_u32(s2, b.b2);
        let s4 = sat_add_u32(s3, b.b3);
        Buckets { epoch: to_epoch, seasoned: s4, b0: 0, b1: 0, b2: 0, b3: 0 }
    } else if delta == 1 {
        turn_one(b)
    } else if delta == 2 {
        let b1 = turn_one(b);
        turn_one(b1)
    } else {
        let b1 = turn_one(b);
        let b2 = turn_one(b1);
        turn_one(b2)
    }
}

/// State of the bond backing a place (§1.4).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum BondState {
    Held,
    Back,
    Slashed,
}

/// Whether a bond counts in its poster's `open` count (§3.3.1 rule 1).
/// `open` follows `BondState::Held` and nothing else (unaffected by place state or half-slash).
pub fn bond_counts_open(bond_state: BondState) -> bool {
    match bond_state {
        BondState::Held => true,
        BondState::Back | BondState::Slashed => false,
    }
}

/// Split of a slashed bond between the challenger (`reporter`) and the contract pool (§3.3).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct SlashShares {
    pub reporter: u128,
    pub pool: u128,
}

/// Shares of a slashed bond (§3.3, §3.3.1 rule 8): half to the challenger (`floor(bond / 2)`)
/// when `reported` is true, remainder to the pool; all to the pool for a random inspection
/// (`reported == false`).
pub fn slash(bond: u128, reported: bool) -> SlashShares {
    if reported {
        let reporter = bond / 2;
        let pool = bond - reporter;
        SlashShares { reporter, pool }
    } else {
        SlashShares { reporter: 0, pool: bond }
    }
}

/// Split a struck place's own bond (§3.3, §3.3.1 rules 6 & 8): the single reward is paid only
/// if that bond is still `Held`; otherwise returns zero shares.
pub fn slash_held(bond: u128, bond_state: BondState, reported: bool) -> SlashShares {
    match bond_state {
        BondState::Held => slash(bond, reported),
        BondState::Back | BondState::Slashed => SlashShares { reporter: 0, pool: 0 },
    }
}

/// Slash a bond posted for another place (e.g., bonds posted by a struck fake or a complicit
/// voucher; §3.3, §3.3.1 rules 6–7): always goes whole to the pool (zero reporter reward) when
/// `Held`, or zero if already settled/slashed.
pub fn slash_other_bond(bond: u128, bond_state: BondState) -> SlashShares {
    match bond_state {
        BondState::Held => SlashShares { reporter: 0, pool: bond },
        BondState::Back | BondState::Slashed => SlashShares { reporter: 0, pool: 0 },
    }
}

/// Half-bond slash of a `complicit` voucher's own voucher (§3.3, §3.3.1 rules 1, 6 & 8):
/// returns `(to_pool, remaining_held)`, where `to_pool = bond / 2` (rounded down) goes to the
/// pool, `remaining_held = bond - to_pool` stays `Held` (still counting in `open`), and
/// `to_pool + remaining_held == bond`.
pub fn complicit_parent_slash(bond: u128) -> (u128, u128) {
    let slashed = bond / 2;
    (slashed, bond - slashed)
}

/// Outcome of a challenge case for settling its deposit (§4.1, §4.2).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum DepositOutcome {
    /// Challenge was upheld.
    Upheld,
    /// Not upheld, but not frivolous.
    Reasonable,
    /// Called frivolous by the jury (8 of 11).
    Frivolous,
    /// Case expired after 26 weeks without a verdict.
    Expired,
}

/// Distribution of a challenge deposit across challenger, challenged person, and pool (§4.1).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct DepositShares {
    pub challenger: u128,
    pub challenged: u128,
    pub pool: u128,
}

/// Shares of a challenge deposit (§4.1, §4.2): returned in full to the challenger unless
/// `Frivolous`, in which case half goes to the challenged person and the remainder to the pool.
pub fn deposit(outcome: DepositOutcome, amount: u128) -> DepositShares {
    match outcome {
        DepositOutcome::Upheld | DepositOutcome::Reasonable | DepositOutcome::Expired => {
            DepositShares { challenger: amount, challenged: 0, pool: 0 }
        }
        DepositOutcome::Frivolous => {
            let to_challenged = amount / 2;
            let to_pool = amount - to_challenged;
            DepositShares { challenger: 0, challenged: to_challenged, pool: to_pool }
        }
    }
}

/// Lifecycle state of a place in the identity tree (§1.1, §1.4).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum PlaceState {
    Live,
    Dormant,
    Lapsed,
    Left,
    Struck,
}

/// Verdict on the voucher when a place is struck (§3.3, §4.4, §4.5).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum VoucherVerdict {
    Fair,
    Careless,
    Complicit,
    None,
}

/// Events that change or test a place's lifecycle state (§3.3, §3.3.1, §4.2, §4.5, §6.4).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum PlaceEvent {
    Leave,
    Struck,
    Stays,
    Silent,
    Lapse,
    Answered,
}

/// Signed change to filling counts (`size` along ancestors and layer counts).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum FillingDelta {
    /// Leaves `size` and layer counts (`-1`).
    Leave,
    /// No change (`0`).
    Same,
    /// Re-enters `size` and layer counts (`+1`, when a `Lapsed` place answers).
    Enter,
}

/// Effect of a place transition on a held bond.
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum BondAction {
    /// Bond state is unchanged by this transition.
    Keep,
    /// Bond (if held) is slashed per `slash_held(bond, bond_state, reported)`.
    Slash,
    /// Bond (if held) goes whole to the pool on lapse (§3.3.1 rule 5, §4.2).
    ForfeitToPool,
}

/// Effect of a place transition on `silent_since` (§3.3.1 rule 5).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum SilenceAction {
    /// Leave `silent_since` unchanged.
    Keep,
    /// Set `silent_since = Some(epoch)` if currently `None`, preserving an existing start epoch.
    StartIfUnset,
    /// Clear `silent_since` to `None`.
    Clear,
}

/// Result of applying a `PlaceEvent` to a place.
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct PlaceTransition {
    pub next_state: PlaceState,
    pub filling_delta: FillingDelta,
    pub bond_action: BondAction,
    pub silence_action: SilenceAction,
}

/// Apply a `SilenceAction` to a place's `silent_since` at `epoch` (§3.3.1 rule 5).
pub fn apply_silence(silent_since: Option<u32>, action: SilenceAction, epoch: u32) -> Option<u32> {
    match action {
        SilenceAction::Keep => silent_since,
        SilenceAction::StartIfUnset => match silent_since {
            Some(e) => Some(e),
            None => Some(epoch),
        },
        SilenceAction::Clear => None,
    }
}

/// Whether a running silence (`silent_since`) has lasted at least 13 epochs so the bond goes to
/// the pool (and a dormant place lapses; §3.3.1 rule 5, §4.2).
pub fn silence_lapsed(silent_since: Option<u32>, current_epoch: u32) -> bool {
    match silent_since {
        Some(since) => current_epoch >= since && current_epoch - since >= TENURED_EPOCHS,
        None => false,
    }
}

/// Whether a place counts as filling (`live` or `dormant`; §1.1).
pub fn fills(state: PlaceState) -> bool {
    match state {
        PlaceState::Live | PlaceState::Dormant => true,
        PlaceState::Lapsed | PlaceState::Left | PlaceState::Struck => false,
    }
}

/// Apply a lifecycle event to a place, returning `None` if the transition is refused (§3.3.1, §6.4).
pub fn transition_place(
    state: PlaceState,
    has_case: bool,
    event: PlaceEvent,
) -> Option<PlaceTransition> {
    match event {
        PlaceEvent::Leave => {
            if has_case {
                return None;
            }
            match state {
                PlaceState::Live => Some(PlaceTransition {
                    next_state: PlaceState::Left,
                    filling_delta: FillingDelta::Leave,
                    bond_action: BondAction::Keep,
                    silence_action: SilenceAction::Keep,
                }),
                PlaceState::Lapsed => Some(PlaceTransition {
                    next_state: PlaceState::Lapsed,
                    filling_delta: FillingDelta::Same,
                    bond_action: BondAction::Keep,
                    silence_action: SilenceAction::Keep,
                }),
                PlaceState::Dormant | PlaceState::Left | PlaceState::Struck => None,
            }
        }
        PlaceEvent::Struck => match state {
            PlaceState::Live | PlaceState::Dormant => Some(PlaceTransition {
                next_state: PlaceState::Struck,
                filling_delta: FillingDelta::Leave,
                bond_action: BondAction::Slash,
                silence_action: SilenceAction::Clear,
            }),
            PlaceState::Lapsed | PlaceState::Left => Some(PlaceTransition {
                next_state: PlaceState::Struck,
                filling_delta: FillingDelta::Same,
                bond_action: BondAction::Slash,
                silence_action: SilenceAction::Clear,
            }),
            PlaceState::Struck => None,
        },
        PlaceEvent::Stays => match state {
            PlaceState::Struck => None,
            PlaceState::Live | PlaceState::Dormant | PlaceState::Lapsed | PlaceState::Left => {
                Some(PlaceTransition {
                    next_state: state,
                    filling_delta: FillingDelta::Same,
                    bond_action: BondAction::Keep,
                    silence_action: SilenceAction::Clear,
                })
            }
        },
        PlaceEvent::Silent => match state {
            PlaceState::Live | PlaceState::Dormant => Some(PlaceTransition {
                next_state: PlaceState::Dormant,
                filling_delta: FillingDelta::Same,
                bond_action: BondAction::Keep,
                silence_action: SilenceAction::StartIfUnset,
            }),
            PlaceState::Left => Some(PlaceTransition {
                next_state: PlaceState::Left,
                filling_delta: FillingDelta::Same,
                bond_action: BondAction::Keep,
                silence_action: SilenceAction::StartIfUnset,
            }),
            PlaceState::Lapsed | PlaceState::Struck => None,
        },
        PlaceEvent::Lapse => match state {
            PlaceState::Dormant => Some(PlaceTransition {
                next_state: PlaceState::Lapsed,
                filling_delta: FillingDelta::Leave,
                bond_action: BondAction::ForfeitToPool,
                silence_action: SilenceAction::Clear,
            }),
            PlaceState::Left => Some(PlaceTransition {
                next_state: PlaceState::Lapsed,
                filling_delta: FillingDelta::Same,
                bond_action: BondAction::ForfeitToPool,
                silence_action: SilenceAction::Clear,
            }),
            PlaceState::Live | PlaceState::Lapsed | PlaceState::Struck => None,
        },
        PlaceEvent::Answered => match state {
            PlaceState::Live | PlaceState::Dormant => Some(PlaceTransition {
                next_state: PlaceState::Live,
                filling_delta: FillingDelta::Same,
                bond_action: BondAction::Keep,
                silence_action: SilenceAction::Clear,
            }),
            PlaceState::Lapsed | PlaceState::Left => Some(PlaceTransition {
                next_state: PlaceState::Live,
                filling_delta: FillingDelta::Enter,
                bond_action: BondAction::Keep,
                silence_action: SilenceAction::Clear,
            }),
            PlaceState::Struck => None,
        },
    }
}

/// Whether a place may currently be challenged (§3.3.1 rule 3, §6.4).
/// Refused if a case is open, the place is `Struck`, or the place is `Left` with no bond held.
pub fn can_challenge(state: PlaceState, bond_state: BondState, has_case: bool) -> bool {
    if has_case {
        return false;
    }
    match state {
        PlaceState::Live | PlaceState::Dormant | PlaceState::Lapsed => true,
        PlaceState::Left => match bond_state {
            BondState::Held => true,
            BondState::Back | BondState::Slashed => false,
        },
        PlaceState::Struck => false,
    }
}

/// Whether a place may be rekeyed via an `answered` verdict (§3.3.1 rule 4, §6.5).
/// Allowed for `Live`, `Dormant`, `Lapsed`, and `Left` (returning `Left` to `Live`); refused only for `Struck`.
pub fn can_rekey(state: PlaceState) -> bool {
    match state {
        PlaceState::Live | PlaceState::Dormant | PlaceState::Lapsed | PlaceState::Left => true,
        PlaceState::Struck => false,
    }
}

/// Resulting place state when a held bond ends (paid back or slashed by a bad poster) (§3.3.1 rule 4).
/// A `Left` place becomes `Lapsed` so it can return only by being met (`answered`), not by `return`.
pub fn state_after_bond_end(state: PlaceState) -> PlaceState {
    match state {
        PlaceState::Left => PlaceState::Lapsed,
        PlaceState::Live | PlaceState::Dormant | PlaceState::Lapsed | PlaceState::Struck => state,
    }
}

fn sub_or_zero_u32(a: u32, b: u32) -> u32 {
    if a > b { a - b } else { 0 }
}

fn shift_bond_epoch(bond_state: BondState, bond_epoch: u32, away: u32) -> u32 {
    match bond_state {
        BondState::Held => sat_add_u32(bond_epoch, away),
        BondState::Back | BondState::Slashed => bond_epoch,
    }
}

/// Updated fields of a `Left` place returning to `Live` via `return` (§3.3.1 rule 4, §6.4).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct ReturnResult {
    pub next_state: PlaceState,
    pub filling_delta: FillingDelta,
    pub epoch: u32,
    pub bond_epoch: u32,
    pub barred_until: u32,
    pub penalized_until: u32,
}

/// Return a `Left` place to `Live` at `current_epoch` (§3.3.1 rule 4, §6.4).
/// Refused (`None`) if not `Left`, a case is open, `silent_since` is set, or `left_epoch` is `None`.
/// Moves `epoch` and (if `Held`) `bond_epoch` on by `away = current_epoch - left_epoch`, and raises
/// `barred_until` and `penalized_until` to at least `current_epoch + 1` without shortening penalties.
pub fn return_place(
    state: PlaceState,
    has_case: bool,
    silent_since: Option<u32>,
    left_epoch: Option<u32>,
    admitted_epoch: u32,
    bond_state: BondState,
    bond_epoch: u32,
    barred_until: u32,
    penalized_until: u32,
    current_epoch: u32,
) -> Option<ReturnResult> {
    match state {
        PlaceState::Left => {}
        PlaceState::Live | PlaceState::Dormant | PlaceState::Lapsed | PlaceState::Struck => {
            return None;
        }
    }
    if has_case {
        return None;
    }
    match silent_since {
        None => {}
        Some(_) => return None,
    }
    match left_epoch {
        None => None,
        Some(left_at) => {
            let away = sub_or_zero_u32(current_epoch, left_at);
            let new_epoch = sat_add_u32(admitted_epoch, away);
            let new_bond_epoch = shift_bond_epoch(bond_state, bond_epoch, away);
            let next_ep = sat_add_u32(current_epoch, RETURN_COOLDOWN_EPOCHS);
            let new_barred = max_u32(barred_until, next_ep);
            let new_penalized = max_u32(penalized_until, next_ep);
            Some(ReturnResult {
                next_state: PlaceState::Live,
                filling_delta: FillingDelta::Enter,
                epoch: new_epoch,
                bond_epoch: new_bond_epoch,
                barred_until: new_barred,
                penalized_until: new_penalized,
            })
        }
    }
}

/// Whether a held bond posted by `poster` for another place must be sent whole to the pool
/// (by `mark`, or before `settle`) because the poster was struck or found complicit (§3.3, §3.3.1 rules 6–7).
pub fn child_bond_to_pool(poster_state: PlaceState, poster_complicit: bool) -> bool {
    match poster_state {
        PlaceState::Struck => true,
        PlaceState::Live | PlaceState::Dormant | PlaceState::Lapsed | PlaceState::Left => {
            poster_complicit
        }
    }
}

/// Direct consequences on a place that is struck (§3.3, §3.3.1 rules 6–7).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct StruckEffects {
    /// Its own held bond (if still `Held`) is slashed via `slash_held`.
    pub slash_own_bond: bool,
    /// Every held bond it posted for other places goes whole to the pool via `slash_other_bond`.
    pub slash_posted_bonds_to_pool: bool,
    /// Places it vouched for become orphans.
    pub orphan_children: bool,
}

/// Consequences applied when a place is struck (§3.3).
pub fn struck_effects() -> StruckEffects {
    StruckEffects {
        slash_own_bond: true,
        slash_posted_bonds_to_pool: true,
        orphan_children: true,
    }
}

/// Whether a place is seasoned at `current_epoch` (founders from start; others after 2 epochs; §1.1, §1.2).
pub fn is_seasoned(admitted_epoch: u32, current_epoch: u32, is_founder: bool) -> bool {
    if is_founder {
        true
    } else {
        current_epoch >= admitted_epoch && current_epoch - admitted_epoch >= SEASONING_EPOCHS
    }
}

/// Whether a vouching bar (`barred_until`) is still active at `current_epoch`.
pub fn is_barred(barred_until: u32, current_epoch: u32) -> bool {
    barred_until == BARRED_FOREVER || current_epoch < barred_until
}

/// Whether a place belongs in the `counted` set (§1.2, §1.5, §3.3, §4.2).
pub fn is_counted(
    state: PlaceState,
    admitted_epoch: u32,
    current_epoch: u32,
    is_founder: bool,
    orphan: bool,
    penalized_until: u32,
) -> bool {
    if !matches!(state, PlaceState::Live) || orphan || current_epoch < penalized_until {
        return false;
    }
    is_founder || (current_epoch >= admitted_epoch && current_epoch - admitted_epoch >= COUNTED_EPOCHS)
}

/// Whether a place belongs in the `tenured` set (§1.2, §1.5, §3.3.1 rule 2, §6.7).
/// Opening founders (`is_opening_founder == true`) are tenured from epoch 0; founders added later
/// by governance and all other places require `bond_state != Held` (`Back` or `Slashed`, so
/// lapsed-then-live places qualify) and at least 13 epochs since admission.
pub fn is_tenured(
    state: PlaceState,
    admitted_epoch: u32,
    current_epoch: u32,
    is_opening_founder: bool,
    bond_state: BondState,
    orphan: bool,
    penalized_until: u32,
) -> bool {
    match state {
        PlaceState::Live => {}
        PlaceState::Dormant | PlaceState::Lapsed | PlaceState::Left | PlaceState::Struck => {
            return false;
        }
    }
    if orphan || current_epoch < penalized_until {
        return false;
    }
    if is_opening_founder {
        return true;
    }
    match bond_state {
        BondState::Held => return false,
        BondState::Back | BondState::Slashed => {}
    }
    if current_epoch < admitted_epoch {
        return false;
    }
    current_epoch - admitted_epoch >= TENURED_EPOCHS
}

/// Whether a place may vouch for a newcomer (§1.3).
pub fn can_vouch(
    state: PlaceState,
    admitted_epoch: u32,
    current_epoch: u32,
    is_founder: bool,
    has_case: bool,
    orphan: bool,
    barred_until: u32,
) -> bool {
    matches!(state, PlaceState::Live)
        && is_seasoned(admitted_epoch, current_epoch, is_founder)
        && !has_case
        && !orphan
        && !is_barred(barred_until, current_epoch)
}

/// Whether a held bond may be returned to its voucher/guard (§1.4, §3.2, §3.3.1 rule 5, §6.4).
/// `bond_epoch` is when the bond was posted (admission, or adoption by a guard).
/// Refused while a case is open or while `silent_since` is set, however old the bond is.
pub fn bond_releasable(
    bond_state: BondState,
    bond_epoch: u32,
    current_epoch: u32,
    has_case: bool,
    silent_since: Option<u32>,
) -> bool {
    match bond_state {
        BondState::Held => {}
        BondState::Back | BondState::Slashed => return false,
    }
    if has_case {
        return false;
    }
    match silent_since {
        None => {}
        Some(_) => return false,
    }
    if current_epoch < bond_epoch {
        return false;
    }
    current_epoch - bond_epoch >= TENURED_EPOCHS
}

/// Consequences of a struck-place verdict on its voucher (§3.3).
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct VoucherPenalty {
    pub slash_this_bond: bool,
    pub slash_all_open_bonds: bool,
    pub inspect_open_children: bool,
    pub barred_until: u32,
    pub out_of_sets_until: u32,
    pub penalize_parent_voucher: bool,
    pub orphan_children: bool,
}

fn max_u32(a: u32, b: u32) -> u32 {
    if a > b { a } else { b }
}

/// Compute the penalties applied to a voucher on a struck-place verdict (§3.3).
pub fn voucher_penalty(
    verdict: VoucherVerdict,
    epoch: u32,
    current_barred_until: u32,
    current_out_until: u32,
) -> VoucherPenalty {
    match verdict {
        VoucherVerdict::None => VoucherPenalty {
            slash_this_bond: false,
            slash_all_open_bonds: false,
            inspect_open_children: false,
            barred_until: current_barred_until,
            out_of_sets_until: current_out_until,
            penalize_parent_voucher: false,
            orphan_children: false,
        },
        VoucherVerdict::Fair => VoucherPenalty {
            slash_this_bond: true,
            slash_all_open_bonds: false,
            inspect_open_children: false,
            barred_until: current_barred_until,
            out_of_sets_until: current_out_until,
            penalize_parent_voucher: false,
            orphan_children: false,
        },
        VoucherVerdict::Careless => VoucherPenalty {
            slash_this_bond: true,
            slash_all_open_bonds: false,
            inspect_open_children: true,
            barred_until: max_u32(current_barred_until, sat_add_u32(epoch, BAR_CARELESS_EPOCHS)),
            out_of_sets_until: current_out_until,
            penalize_parent_voucher: false,
            orphan_children: false,
        },
        VoucherVerdict::Complicit => VoucherPenalty {
            slash_this_bond: true,
            slash_all_open_bonds: true,
            inspect_open_children: true,
            barred_until: BARRED_FOREVER,
            out_of_sets_until: max_u32(current_out_until, sat_add_u32(epoch, PENALTY_COMPLICIT_EPOCHS)),
            penalize_parent_voucher: true,
            orphan_children: true,
        },
    }
}

/// Penalty on the earlier place of a proven `double` (§3.3): out of `counted` and unable to
/// vouch for 13 epochs. Returns `(new_barred_until, new_out_of_sets_until)`.
pub fn double_earlier_penalty(
    epoch: u32,
    current_barred_until: u32,
    current_out_until: u32,
) -> (u32, u32) {
    let until = sat_add_u32(epoch, PENALTY_COMPLICIT_EPOCHS);
    (max_u32(current_barred_until, until), max_u32(current_out_until, until))
}

#[cfg(test)]
mod tests {
    use super::*;
    extern crate std;
    use std::string::String;
    use std::vec;
    use std::vec::Vec;

    // --- minimal zero-dependency JSON parser for shared vectors ---
    #[derive(Debug, Clone)]
    enum Json {
        Null,
        Bool(bool),
        Int(i128),
        Str(String),
        Arr(Vec<Json>),
        Obj(Vec<(String, Json)>),
    }

    impl Json {
        fn field(&self, key: &str) -> &Json {
            match self {
                Json::Obj(pairs) => {
                    for (k, v) in pairs {
                        if k == key {
                            return v;
                        }
                    }
                    panic!("missing JSON field `{}`", key);
                }
                _ => panic!("expected JSON object for field `{}`", key),
            }
        }
        fn as_arr(&self) -> &[Json] {
            match self {
                Json::Arr(a) => a,
                _ => panic!("expected JSON array"),
            }
        }
        fn as_str(&self) -> &str {
            match self {
                Json::Str(s) => s,
                _ => panic!("expected JSON string"),
            }
        }
        fn as_bool(&self) -> bool {
            match self {
                Json::Bool(b) => *b,
                _ => panic!("expected JSON bool"),
            }
        }
        fn as_u32(&self) -> u32 {
            match self {
                Json::Int(n) => u32::try_from(*n).expect("u32 range"),
                Json::Str(s) => s.parse().expect("u32 string"),
                _ => panic!("expected u32"),
            }
        }
        fn as_u64(&self) -> u64 {
            match self {
                Json::Int(n) => u64::try_from(*n).expect("u64 range"),
                Json::Str(s) => s.parse().expect("u64 string"),
                _ => panic!("expected u64"),
            }
        }
        fn as_u128(&self) -> u128 {
            match self {
                Json::Int(n) => u128::try_from(*n).expect("u128 range"),
                Json::Str(s) => s.parse().expect("u128 string"),
                _ => panic!("expected u128"),
            }
        }
        fn as_opt_u32(&self) -> Option<u32> {
            match self {
                Json::Null => None,
                _ => Some(self.as_u32()),
            }
        }
        fn as_opt_u128(&self) -> Option<u128> {
            match self {
                Json::Null => None,
                _ => Some(self.as_u128()),
            }
        }
        fn is_null(&self) -> bool {
            matches!(self, Json::Null)
        }
    }

    struct Parser<'a> {
        bytes: &'a [u8],
        pos: usize,
    }

    impl<'a> Parser<'a> {
        fn new(s: &'a str) -> Self {
            Self { bytes: s.as_bytes(), pos: 0 }
        }
        fn skip_ws(&mut self) {
            while self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b' ' | b'\n' | b'\r' | b'\t') {
                self.pos += 1;
            }
        }
        fn peek(&mut self) -> u8 {
            self.skip_ws();
            self.bytes[self.pos]
        }
        fn expect(&mut self, ch: u8) {
            self.skip_ws();
            assert_eq!(self.bytes[self.pos], ch, "unexpected byte at {}", self.pos);
            self.pos += 1;
        }
        fn parse_str(&mut self) -> String {
            self.expect(b'"');
            let mut out: Vec<u8> = Vec::new();
            while self.bytes[self.pos] != b'"' {
                let b = self.bytes[self.pos];
                self.pos += 1;
                if b == b'\\' {
                    let esc = self.bytes[self.pos];
                    self.pos += 1;
                    match esc {
                        b'"' => out.push(b'"'),
                        b'\\' => out.push(b'\\'),
                        b'n' => out.push(b'\n'),
                        b'r' => out.push(b'\r'),
                        b't' => out.push(b'\t'),
                        _ => panic!("unsupported escape \\{}", esc as char),
                    }
                } else {
                    out.push(b);
                }
            }
            self.pos += 1;
            String::from_utf8(out).expect("valid utf8 string")
        }
        fn parse_val(&mut self) -> Json {
            match self.peek() {
                b'{' => {
                    self.pos += 1;
                    let mut pairs = Vec::new();
                    if self.peek() == b'}' {
                        self.pos += 1;
                        return Json::Obj(pairs);
                    }
                    loop {
                        let k = self.parse_str();
                        self.expect(b':');
                        let v = self.parse_val();
                        pairs.push((k, v));
                        match self.peek() {
                            b',' => self.pos += 1,
                            b'}' => {
                                self.pos += 1;
                                break;
                            }
                            other => panic!("expected ',' or '}}', got {}", other as char),
                        }
                    }
                    Json::Obj(pairs)
                }
                b'[' => {
                    self.pos += 1;
                    let mut items = Vec::new();
                    if self.peek() == b']' {
                        self.pos += 1;
                        return Json::Arr(items);
                    }
                    loop {
                        items.push(self.parse_val());
                        match self.peek() {
                            b',' => self.pos += 1,
                            b']' => {
                                self.pos += 1;
                                break;
                            }
                            other => panic!("expected ',' or ']', got {}", other as char),
                        }
                    }
                    Json::Arr(items)
                }
                b'"' => Json::Str(self.parse_str()),
                b't' => {
                    assert_eq!(&self.bytes[self.pos..self.pos + 4], b"true");
                    self.pos += 4;
                    Json::Bool(true)
                }
                b'f' => {
                    assert_eq!(&self.bytes[self.pos..self.pos + 5], b"false");
                    self.pos += 5;
                    Json::Bool(false)
                }
                b'n' => {
                    assert_eq!(&self.bytes[self.pos..self.pos + 4], b"null");
                    self.pos += 4;
                    Json::Null
                }
                b'-' | b'0'..=b'9' => {
                    let start = self.pos;
                    if self.bytes[self.pos] == b'-' {
                        self.pos += 1;
                    }
                    while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                        self.pos += 1;
                    }
                    let s = core::str::from_utf8(&self.bytes[start..self.pos]).unwrap();
                    Json::Int(s.parse().unwrap())
                }
                other => panic!("unexpected token {} at {}", other as char, self.pos),
            }
        }
    }

    fn load_vectors() -> Json {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../packages/kit/src/admission.vectors.json");
        let text = std::fs::read_to_string(path).expect("read admission.vectors.json");
        let mut p = Parser::new(&text);
        p.parse_val()
    }

    fn parse_deposit_outcome(s: &str) -> DepositOutcome {
        match s {
            "upheld" => DepositOutcome::Upheld,
            "reasonable" => DepositOutcome::Reasonable,
            "frivolous" => DepositOutcome::Frivolous,
            "expired" => DepositOutcome::Expired,
            _ => panic!("unknown deposit outcome {}", s),
        }
    }

    fn parse_place_state(s: &str) -> PlaceState {
        match s {
            "live" => PlaceState::Live,
            "dormant" => PlaceState::Dormant,
            "lapsed" => PlaceState::Lapsed,
            "left" => PlaceState::Left,
            "struck" => PlaceState::Struck,
            _ => panic!("unknown place state {}", s),
        }
    }

    fn parse_place_event(s: &str) -> PlaceEvent {
        match s {
            "leave" => PlaceEvent::Leave,
            "struck" => PlaceEvent::Struck,
            "stays" => PlaceEvent::Stays,
            "silent" => PlaceEvent::Silent,
            "lapse" => PlaceEvent::Lapse,
            "answered" => PlaceEvent::Answered,
            _ => panic!("unknown place event {}", s),
        }
    }

    fn parse_filling_delta(s: &str) -> FillingDelta {
        match s {
            "leave" => FillingDelta::Leave,
            "same" => FillingDelta::Same,
            "enter" => FillingDelta::Enter,
            _ => panic!("unknown filling delta {}", s),
        }
    }

    fn parse_bond_state(s: &str) -> BondState {
        match s {
            "held" => BondState::Held,
            "back" => BondState::Back,
            "slashed" => BondState::Slashed,
            _ => panic!("unknown bond state {}", s),
        }
    }

    fn parse_bond_action(s: &str) -> BondAction {
        match s {
            "keep" => BondAction::Keep,
            "slash" => BondAction::Slash,
            "forfeit_to_pool" => BondAction::ForfeitToPool,
            _ => panic!("unknown bond action {}", s),
        }
    }

    fn parse_silence_action(s: &str) -> SilenceAction {
        match s {
            "keep" => SilenceAction::Keep,
            "start_if_unset" => SilenceAction::StartIfUnset,
            "clear" => SilenceAction::Clear,
            _ => panic!("unknown silence action {}", s),
        }
    }

    fn parse_buckets(obj: &Json) -> Buckets {
        Buckets {
            epoch: obj.field("epoch").as_u32(),
            seasoned: obj.field("seasoned").as_u32(),
            b0: obj.field("b0").as_u32(),
            b1: obj.field("b1").as_u32(),
            b2: obj.field("b2").as_u32(),
            b3: obj.field("b3").as_u32(),
        }
    }

    fn flatten_layers(rows: &[Vec<u32>], branches: usize) -> Vec<u32> {
        let mut flat = Vec::with_capacity(rows.len() * branches);
        for row in rows {
            assert_eq!(row.len(), branches);
            flat.extend_from_slice(row);
        }
        flat
    }

    fn round_div_u128(num: u128, den: u128) -> u128 {
        (num + den / 2) / den
    }

    #[test]
    fn shared_vectors_match() {
        let v = load_vectors();

        // lg vectors
        for item in v.field("lg").as_arr() {
            let n = item.field("n").as_u64();
            let expected = item.field("expected").as_u64();
            assert_eq!(lg(n), expected, "lg({})", n);
        }

        // price vectors
        for item in v.field("price").as_arr() {
            let base = item.field("base").as_u128();
            let e = item.field("e").as_u64();
            let expected = item.field("expected").as_opt_u128();
            assert_eq!(price(base, e), expected, "price({}, {})", base, e);
        }

        // snapshot vectors
        for item in v.field("snapshot").as_arr() {
            let branches = item.field("branches").as_u32() as usize;
            let founders_live = item.field("founders_live").as_u32();
            let rows: Vec<Vec<u32>> = item
                .field("layers")
                .as_arr()
                .iter()
                .map(|r| r.as_arr().iter().map(|c| c.as_u32()).collect())
                .collect();
            let flat = flatten_layers(&rows, branches);
            let snap = snapshot(&flat, branches, founders_live);
            assert_eq!(snap.x, item.field("x").as_u64());
            let expected_means: Vec<u64> = item.field("means").as_arr().iter().map(|m| m.as_u64()).collect();
            assert_eq!(&snap.means[..expected_means.len()], &expected_means[..]);
        }

        // excess vectors
        for item in v.field("excess").as_arr() {
            let d = item.field("d").as_u32() as u8;
            let x = item.field("x").as_u64();
            let means: Vec<u64> = item.field("means").as_arr().iter().map(|m| m.as_u64()).collect();
            let ancestors: Vec<Ancestor> = item
                .field("ancestors")
                .as_arr()
                .iter()
                .map(|a| {
                    let pair = a.as_arr();
                    Ancestor { depth: pair[0].as_u32() as u8, size: pair[1].as_u32() }
                })
                .collect();
            let open_bonds = item.field("open").as_u32();
            let parts = excess_parts(d, x, &means, &ancestors, open_bonds);
            assert_eq!(parts.deep, item.field("deep").as_u64());
            assert_eq!(parts.thin, item.field("thin").as_u64());
            assert_eq!(parts.fat, item.field("fat").as_u64());
            assert_eq!(parts.wide, item.field("wide").as_u64());
            assert_eq!(parts.value, item.field("expected").as_u64());
            assert_eq!(excess(d, x, &means, &ancestors, open_bonds), parts.value);
        }

        // epoch_of vectors
        for item in v.field("epoch_of").as_arr() {
            let begun_ms = item.field("begun_ms").as_u64();
            let epoch_ms = item.field("epoch_ms").as_u64();
            let at_ms = item.field("at_ms").as_u64();
            let stored = item.field("stored").as_u32();
            let expected = item.field("expected").as_u32();
            assert_eq!(epoch_of(begun_ms, epoch_ms, at_ms, stored), expected);
        }

        // turn vectors
        for item in v.field("turn").as_arr() {
            let before = parse_buckets(item.field("before"));
            let to_epoch = item.field("to_epoch").as_u32();
            let expected = parse_buckets(item.field("after"));
            assert_eq!(turn(before, to_epoch), expected);
        }

        // slash vectors
        for item in v.field("slash").as_arr() {
            let bond = item.field("bond").as_u128();
            let reported = item.field("reported").as_bool();
            let out = slash(bond, reported);
            assert_eq!(out.reporter, item.field("reporter").as_u128());
            assert_eq!(out.pool, item.field("pool").as_u128());
            assert_eq!(out.reporter + out.pool, bond);
            assert!(out.reporter <= out.pool);
        }

        // slash_held vectors (§3.3.1 rule 6)
        for item in v.field("slash_held").as_arr() {
            let bond = item.field("bond").as_u128();
            let bond_state = parse_bond_state(item.field("bond_state").as_str());
            let reported = item.field("reported").as_bool();
            let out = slash_held(bond, bond_state, reported);
            assert_eq!(out.reporter, item.field("reporter").as_u128());
            assert_eq!(out.pool, item.field("pool").as_u128());
        }

        // slash_other_bond vectors (§3.3, §3.3.1 rule 6)
        for item in v.field("slash_other_bond").as_arr() {
            let bond = item.field("bond").as_u128();
            let bond_state = parse_bond_state(item.field("bond_state").as_str());
            let out = slash_other_bond(bond, bond_state);
            assert_eq!(out.reporter, item.field("reporter").as_u128());
            assert_eq!(out.pool, item.field("pool").as_u128());
        }

        // complicit_parent_slash vectors (§3.3.1 rule 8)
        for item in v.field("complicit_parent_slash").as_arr() {
            let bond = item.field("bond").as_u128();
            let (slashed, remaining) = complicit_parent_slash(bond);
            assert_eq!(slashed, item.field("slashed").as_u128());
            assert_eq!(remaining, item.field("remaining").as_u128());
            assert_eq!(slashed + remaining, bond);
            assert!(slashed <= remaining);
        }

        // deposit vectors
        for item in v.field("deposit").as_arr() {
            let outcome = parse_deposit_outcome(item.field("outcome").as_str());
            let amount = item.field("amount").as_u128();
            let out = deposit(outcome, amount);
            assert_eq!(out.challenger, item.field("challenger").as_u128());
            assert_eq!(out.challenged, item.field("challenged").as_u128());
            assert_eq!(out.pool, item.field("pool").as_u128());
            assert_eq!(out.challenger + out.challenged + out.pool, amount);
        }

        // transition_place vectors (§3.3.1)
        for item in v.field("transitions").as_arr() {
            let state = parse_place_state(item.field("state").as_str());
            let has_case = item.field("has_case").as_bool();
            let event = parse_place_event(item.field("event").as_str());
            let res = transition_place(state, has_case, event);
            let exp = item.field("expected");
            if exp.is_null() {
                assert_eq!(res, None);
            } else {
                let tr = res.expect("expected Some transition");
                assert_eq!(tr.next_state, parse_place_state(exp.field("next_state").as_str()));
                assert_eq!(tr.filling_delta, parse_filling_delta(exp.field("filling_delta").as_str()));
                assert_eq!(tr.bond_action, parse_bond_action(exp.field("bond_action").as_str()));
                assert_eq!(tr.silence_action, parse_silence_action(exp.field("silence_action").as_str()));
            }
        }

        // bond_releasable vectors (§3.2, §3.3.1 rule 5)
        for item in v.field("bond_releasable").as_arr() {
            let bond_state = parse_bond_state(item.field("bond_state").as_str());
            let bond_epoch = item.field("bond_epoch").as_u32();
            let current_epoch = item.field("current_epoch").as_u32();
            let has_case = item.field("has_case").as_bool();
            let silent_since = item.field("silent_since").as_opt_u32();
            assert_eq!(
                bond_releasable(bond_state, bond_epoch, current_epoch, has_case, silent_since),
                item.field("expected").as_bool()
            );
        }

        // is_tenured vectors (§1.2, §1.5, §3.3.1 rule 2)
        for item in v.field("tenured").as_arr() {
            let state = parse_place_state(item.field("state").as_str());
            let admitted_epoch = item.field("admitted_epoch").as_u32();
            let current_epoch = item.field("current_epoch").as_u32();
            let is_opening_founder = item.field("is_opening_founder").as_bool();
            let bond_state = parse_bond_state(item.field("bond_state").as_str());
            let orphan = item.field("orphan").as_bool();
            let penalized_until = item.field("penalized_until").as_u32();
            assert_eq!(
                is_tenured(state, admitted_epoch, current_epoch, is_opening_founder, bond_state, orphan, penalized_until),
                item.field("expected").as_bool()
            );
        }

        // admission_bond vectors (§3.2 exact payment with pays)
        for item in v.field("admission_bond").as_arr() {
            let fee = item.field("fee").as_u128();
            let pays = item.field("pays").as_u128();
            let expected = item.field("expected").as_opt_u128();
            assert_eq!(admission_bond(fee, pays), expected, "admission_bond({}, {})", fee, pays);
        }

        // return_place vectors (§3.3.1 rule 4)
        for item in v.field("return_place").as_arr() {
            let state = parse_place_state(item.field("state").as_str());
            let has_case = item.field("has_case").as_bool();
            let silent_since = item.field("silent_since").as_opt_u32();
            let left_epoch = item.field("left_epoch").as_opt_u32();
            let admitted_epoch = item.field("admitted_epoch").as_u32();
            let bond_state = parse_bond_state(item.field("bond_state").as_str());
            let bond_epoch = item.field("bond_epoch").as_u32();
            let barred_until = item.field("barred_until").as_u32();
            let penalized_until = item.field("penalized_until").as_u32();
            let current_epoch = item.field("current_epoch").as_u32();
            let res = return_place(
                state,
                has_case,
                silent_since,
                left_epoch,
                admitted_epoch,
                bond_state,
                bond_epoch,
                barred_until,
                penalized_until,
                current_epoch,
            );
            let exp = item.field("expected");
            if exp.is_null() {
                assert_eq!(res, None);
            } else {
                let rr = res.expect("expected Some ReturnResult");
                assert_eq!(rr.next_state, parse_place_state(exp.field("next_state").as_str()));
                assert_eq!(rr.filling_delta, parse_filling_delta(exp.field("filling_delta").as_str()));
                assert_eq!(rr.epoch, exp.field("epoch").as_u32());
                assert_eq!(rr.bond_epoch, exp.field("bond_epoch").as_u32());
                assert_eq!(rr.barred_until, exp.field("barred_until").as_u32());
                assert_eq!(rr.penalized_until, exp.field("penalized_until").as_u32());
            }
        }
    }

    #[test]
    fn lg_and_price_never_fall() {
        let mut prev_lg = lg(0);
        assert_eq!(prev_lg, 0);
        for n in 1u64..=300_000 {
            let cur = lg(n);
            assert!(cur >= prev_lg, "lg fell at n={}: {} < {}", n, cur, prev_lg);
            prev_lg = cur;
        }
        for k in 0u64..64 {
            assert_eq!(lg(1u64 << k), k * Q);
        }

        for base in [1u128, 1_000_000, MAX_BASE] {
            let mut prev = 0u128;
            for e in 0u64..=MAX_ACCEPTED_EXCESS {
                let p = price(base, e).expect("accepted excess");
                assert!(p >= prev, "price fell for base={} at e={}", base, e);
                prev = p;
            }
            assert_eq!(price(base, FIRST_REFUSED_EXCESS), None);
        }
    }

    #[test]
    fn largest_base_and_excess_do_not_overflow_and_one_more_refused() {
        let max_fee = price(MAX_BASE, MAX_ACCEPTED_EXCESS).expect("max base and max E accepted");
        assert_eq!(max_fee, 20_281_326_406_117_295_715_107_261_644_800u128);
        assert_eq!(bond_of(max_fee), Some(2 * max_fee));
        assert_eq!(total_cost(max_fee), Some(3 * max_fee));

        assert_eq!(price(MAX_BASE, FIRST_REFUSED_EXCESS), None);
        assert_eq!(price(MAX_BASE + 1, 0), None);
        assert_eq!(price(0, 0), None);
        assert_eq!(price(1, MAX_U64), None);
        assert_eq!(bond_of(HALF_U128 + 1), None);
        assert_eq!(total_cost(THIRD_U128 + 1), None);
    }

    struct SimNode {
        parent: Option<usize>,
        depth: u8,
        branch: usize,
        size: u32,
        open: u32,
    }

    struct SimTree {
        branches: usize,
        nodes: Vec<SimNode>,
        seasoned: Vec<Vec<u32>>,
    }

    impl SimTree {
        fn new(branches: usize) -> Self {
            let mut nodes = Vec::with_capacity(branches);
            for r in 0..branches {
                nodes.push(SimNode { parent: None, depth: 1, branch: r, size: 1, open: 0 });
            }
            let seasoned = vec![vec![0; branches], vec![1; branches]];
            Self { branches, nodes, seasoned }
        }

        fn snap(&self) -> Snapshot {
            let flat = flatten_layers(&self.seasoned, self.branches);
            let founders_live: u32 = self.seasoned[1].iter().sum();
            snapshot(&flat, self.branches, founders_live)
        }

        fn ancestors_of(&self, voucher: usize) -> Vec<Ancestor> {
            let mut out = Vec::new();
            let mut cur = Some(voucher);
            while let Some(i) = cur {
                let n = &self.nodes[i];
                out.push(Ancestor { depth: n.depth, size: n.size });
                cur = n.parent;
            }
            out
        }

        fn admit(&mut self, voucher: usize, snap: &Snapshot, base: u128, season_now: bool) -> (usize, u128) {
            let depth = self.nodes[voucher].depth + 1;
            let branch = self.nodes[voucher].branch;
            let ancs = self.ancestors_of(voucher);
            let e = excess(depth, snap.x, &snap.means, &ancs, self.nodes[voucher].open);
            let fee = price(base, e).expect("simulation admission accepted");
            let id = self.nodes.len();
            self.nodes.push(SimNode { parent: Some(voucher), depth, branch, size: 1, open: 0 });
            self.nodes[voucher].open += 1;
            let mut cur = Some(voucher);
            while let Some(i) = cur {
                self.nodes[i].size += 1;
                cur = self.nodes[i].parent;
            }
            if season_now {
                let d = depth as usize;
                while self.seasoned.len() <= d {
                    self.seasoned.push(vec![0; self.branches]);
                }
                self.seasoned[d][branch] += 1;
            }
            (id, fee)
        }

        fn season_all(&mut self) {
            let mut max_d = 1usize;
            for n in &self.nodes {
                if n.depth as usize > max_d {
                    max_d = n.depth as usize;
                }
            }
            self.seasoned = vec![vec![0; self.branches]; max_d + 1];
            for n in &self.nodes {
                self.seasoned[n.depth as usize][n.branch] += 1;
            }
        }

        fn clear_all_open(&mut self) {
            for n in &mut self.nodes {
                n.open = 0;
            }
        }
    }

    fn build_balanced_binary(branches: usize, max_depth: u8) -> SimTree {
        let mut tree = SimTree::new(branches);
        let base = 1_000_000u128;
        let mut prev_layer: Vec<usize> = (0..branches).collect();
        for _d in 2..=max_depth {
            let snap = tree.snap();
            let mut next_layer = Vec::with_capacity(prev_layer.len() * 2);
            for &v in &prev_layer {
                for _ in 0..2 {
                    let (id, fee) = tree.admit(v, &snap, base, false);
                    assert_eq!(fee, base);
                    next_layer.push(id);
                }
            }
            tree.season_all();
            prev_layer = next_layer;
        }
        tree
    }

    #[test]
    fn worked_tables_section_2_7() {
        let b = 1_000_000u128;

        // 1. Balanced trees (12 founders): 2 children to layer 11, 3 to layer 8, 4 to layer 8
        for (k, max_d, expected_last_layer, expected_highest) in [
            (2usize, 11u8, 12_288usize, 1_000_000u128),
            (3usize, 8u8, 26_244usize, 1_000_000u128),
            (4usize, 8u8, 196_608usize, 1_023_559u128),
        ] {
            let mut tree = SimTree::new(12);
            let mut prev_layer: Vec<usize> = (0..12).collect();
            let mut highest = 0u128;
            for _d in 2..=max_d {
                let snap = tree.snap();
                let mut next_layer = Vec::with_capacity(prev_layer.len() * k);
                let mut layer_sum = 0u128;
                for &v in &prev_layer {
                    for _ in 0..k {
                        let (id, fee) = tree.admit(v, &snap, b, false);
                        if fee > highest {
                            highest = fee;
                        }
                        layer_sum += fee;
                        next_layer.push(id);
                    }
                }
                let avg_tenths = round_div_u128(layer_sum * 10, (next_layer.len() as u128) * b);
                assert_eq!(avg_tenths, 10, "balanced k={} layer avg should be 1.0 b", k);
                tree.season_all();
                prev_layer = next_layer;
            }
            assert_eq!(prev_layer.len(), expected_last_layer);
            assert_eq!(highest, expected_highest);
            assert_eq!(round_div_u128(highest * 100, b), if k == 4 { 102 } else { 100 });
        }

        // 2. One long chain in a young tree (12 founders, everything seasoned at once)
        {
            let mut tree = SimTree::new(12);
            let mut tip = 0usize;
            let mut fees = Vec::new();
            for _d in 2..=8 {
                let snap = tree.snap();
                let (next, fee) = tree.admit(tip, &snap, b, true);
                fees.push(fee);
                tip = next;
            }
            assert_eq!(fees[0], 1_000_000); // d=2: 1.0 b
            assert_eq!(round_div_u128(fees[1] * 10, b), 38); // d=3: 3.8 b
            assert_eq!(round_div_u128(fees[2] * 10, b), 296); // d=4: 29.6 b
            assert_eq!(round_div_u128(fees[3], b), 463); // d=5: 463 b
            assert_eq!(round_div_u128(fees[4], b), 14_476); // d=6: 14,476 b
            assert_eq!(fees[5] / b, 904_176); // d=7: 904,176 b (exact integer multiple!)
            assert_eq!(fees[5] % b, 0);
            let d8_units = fees[6] / b;
            assert!((110_000_000..=115_000_000).contains(&d8_units)); // d=8: 1.1 * 10^8 b
        }

        // 3. One long chain in a grown tree (6,132 places, frontier 9) hanging from depth 3
        {
            let mut tree = build_balanced_binary(12, 9);
            assert_eq!(tree.nodes.len(), 6_132);
            let snap = tree.snap();
            assert_eq!(snap.x, 9 * Q);
            let mut tip = tree.nodes.iter().position(|n| n.depth == 3).unwrap();
            let mut fees = Vec::new();
            for _d in 4..=13 {
                let (next, fee) = tree.admit(tip, &snap, b, false);
                fees.push(fee);
                tip = next;
            }
            for i in 0..5 {
                assert_eq!(fees[i], b, "depths 4..=8 should cost 1 b");
            }
            assert_eq!(fees[5], 2_812_500); // d=9: 2.8125 b (2.8 b)
            assert_eq!(fees[6], 11 * b); // d=10: 11 b
            assert_eq!(fees[7], 61 * b); // d=11: 61 b
            assert_eq!(fees[8], 512 * b); // d=12: 512 b
            assert_eq!(fees[9], 10_816 * b); // d=13: 10,816 b
        }

        // 4. Dense clusters below a place of depth 4 (BFS, immediate seasoning)
        {
            let run_cluster = |base_depth: u8, k: usize, total_adds: usize| -> Vec<(usize, u128)> {
                let mut tree = build_balanced_binary(12, base_depth);
                tree.clear_all_open();
                let root = tree.nodes.iter().position(|n| n.depth == 4).unwrap();
                let mut queue = std::collections::VecDeque::new();
                queue.push_back((root, 0usize));
                let mut sum = 0u128;
                let mut checkpoints = Vec::new();
                for added in 1..=total_adds {
                    let (v, used) = queue.pop_front().unwrap();
                    let snap = tree.snap();
                    let (child, fee) = tree.admit(v, &snap, b, true);
                    sum += fee;
                    if used + 1 < k {
                        queue.push_front((v, used + 1));
                    }
                    queue.push_back((child, 0));
                    if matches!(added, 64 | 256 | 512 | 1_024 | 2_048 | 4_096) {
                        checkpoints.push((added, sum));
                    }
                }
                checkpoints
            };

            // 6,132 tree, 4 children each
            let r1 = run_cluster(9, 4, 4_096);
            assert_eq!(round_div_u128(r1[0].1, b), 64);
            assert_eq!(round_div_u128(r1[1].1, b), 267);
            // Larger checkpoints (512..4096) grow super-exponentially near §2.7 Table 4
            assert!(r1[2].1 > 900 * b && r1[2].1 < 1_100 * b);
            assert!(r1[3].1 > 7_000 * b && r1[3].1 < 9_000 * b);
            assert!(r1[4].1 > 90_000 * b && r1[4].1 < 130_000 * b);
            assert!(r1[5].1 > 1_400_000 * b && r1[5].1 < 2_100_000 * b);

            // 6,132 tree, 2 children each
            let r2 = run_cluster(9, 2, 4_096);
            assert_eq!(round_div_u128(r2[0].1, b), 64);
            assert_eq!(round_div_u128(r2[1].1, b), 694);
            assert!(r2[2].1 > 8_500 * b && r2[2].1 < 11_000 * b);
            assert!(r2[3].1 > 260_000 * b && r2[3].1 < 340_000 * b);
            assert!(r2[4].1 > 15_000_000 * b && r2[4].1 < 24_000_000 * b);
            assert!(r2[5].1 > 1_800_000_000 * b && r2[5].1 < 2_900_000_000 * b);

            // 24,564 tree (11-layer binary tree), 4 children each
            let r3 = run_cluster(11, 4, 4_096);
            assert_eq!(round_div_u128(r3[0].1, b), 64);
            assert_eq!(round_div_u128(r3[1].1, b), 256);
            assert_eq!(round_div_u128(r3[2].1, b), 512);
            assert_eq!(round_div_u128(r3[3].1, b), 1_062);
            assert!(r3[4].1 > 3_400 * b && r3[4].1 < 4_400 * b);
            assert!(r3[5].1 > 25_000 * b && r3[5].1 < 36_000 * b);
        }

        // 5. A star: both from open = 0 (§2.5) and from open = 2 (binary-tree voucher, §2.7)
        {
            let means = [0u64, 1_000, 1_000];
            let ancs = [Ancestor { depth: 1, size: 1 }];
            // Fresh voucher (open = 0..63): matches §2.5 ("7 open free, 15 -> 4b, 31 -> 32b")
            let fee_at = |open: u32| price(b, excess(2, Q, &means, &ancs, open)).unwrap();
            assert_eq!(fee_at(0), b);
            assert_eq!(fee_at(7), b);
            assert_eq!(fee_at(9), 1_406_250);
            assert_eq!(fee_at(15), 4 * b);
            assert_eq!(fee_at(31), 32 * b);
            assert_eq!(fee_at(63), 512 * b);

            // Voucher starting with 2 open bonds (matches §2.7 "A star": 1, 1.9, 5.3, 39, 584 b)
            let mut sum_64 = 0u128;
            for k in 1u32..=64 {
                sum_64 += fee_at(2 + k - 1);
            }
            assert_eq!(fee_at(2), b); // 1st: 1 b
            assert_eq!(fee_at(11), 1_875_000); // 10th: 1.875 b (1.9 b)
            assert_eq!(fee_at(17), 5_281_250); // 16th: 5.28125 b (5.3 b)
            assert_eq!(fee_at(33), 39_062_500); // 32nd: 39.0625 b (39 b)
            assert_eq!(fee_at(65), 584_250_000); // 64th: 584.25 b (584 b)
            assert_eq!(round_div_u128(sum_64, b), 7_099);
        }

        // 6. Spread-out attacker table (§2.7): ceil(N * share / (1 - share))
        for (real, expected_5, expected_10, expected_third) in [
            (1_000u128, 53u128, 112u128, 500u128),
            (10_000, 527, 1_112, 5_000),
            (100_000, 5_264, 11_112, 50_000),
        ] {
            let f5 = (real + 18) / 19;
            let f10 = (real + 8) / 9;
            let f3 = (real + 1) / 2;
            assert_eq!((f5, f10, f3), (expected_5, expected_10, expected_third));
            assert_eq!(bond_of(f5 * b), Some(2 * f5 * b));
            assert_eq!(bond_of(f10 * b), Some(2 * f10 * b));
            assert_eq!(bond_of(f3 * b), Some(2 * f3 * b));
        }
    }

    #[test]
    fn one_captured_branch_never_moves_x_above_1_21_with_12_founders() {
        let branches = 12usize;
        // 1.21 * Q = 79298.56 -> strictly below 79299
        let bound_1_21 = (121 * Q) / 100;
        for max_d in 2..=MAX_DEPTH {
            let mut rows = vec![vec![0u32; branches]; max_d + 1];
            rows[1] = vec![1u32; branches];
            for d in 2..=max_d {
                rows[d][0] = MAX_U32;
            }
            let flat = flatten_layers(&rows, branches);
            let snap = snapshot(&flat, branches, 12);
            assert!(snap.x <= 78_640, "depth {} gave x={}", max_d, snap.x);
            assert!(snap.x <= bound_1_21);
        }

        // Check 2, 3, 4, and 6 captured branches of 12 across all 32 layers (§2.8)
        let captured_x = |k: usize| -> u64 {
            let mut rows = vec![vec![0u32; branches]; LAYERS];
            rows[1] = vec![1u32; branches];
            for d in 2..LAYERS {
                for r in 0..k {
                    rows[d][r] = MAX_U32;
                }
            }
            let flat = flatten_layers(&rows, branches);
            snapshot(&flat, branches, 12).x
        };
        // 2 branches: geometric limit 1.50 * Q = 98304
        assert!(captured_x(2) <= (3 * Q) / 2 && captured_x(2) >= (3 * Q) / 2 - 20);
        // 3 branches: geometric limit 2.00 * Q = 131072
        assert!(captured_x(3) <= 2 * Q && captured_x(3) >= 2 * Q - 20);
        // 4 branches: geometric limit 3.00 * Q = 196608 (partial sum to d=32 is ~2.999 * Q)
        assert!(captured_x(4) <= 3 * Q && captured_x(4) >= 196_000);
        // 6 branches (half) at u32::MAX: for d=2..=31, c_d = 12*2^d and cap_d = 2^d <= u32::MAX,
        // giving phi_d = Q; at d=32, cap_32 = 2^32 = u32::MAX + 1 so each branch contributes
        // 2^32 - 1, giving phi_32 = floor((2^32 - 1) * Q / 2^32) = Q - 1 and x = 32*Q - 1.
        // That still yields deep(32) = 0 (since deep(32) only requires x >= 31*Q).
        let x6 = captured_x(6);
        assert_eq!(x6, 32 * Q - 1);
        assert_eq!(excess_parts(32, x6, &[MIN_MEAN; LAYERS], &[], 0).deep, 0);
    }

    #[test]
    fn adding_places_in_one_branch_never_lowers_layer_capacity() {
        for branches in [7usize, 12, 64] {
            let mut rows = vec![vec![0u32; branches]; 10];
            rows[1] = vec![1u32; branches];
            for d in 2..10 {
                for r in 0..branches {
                    rows[d][r] = ((d * 7 + r * 3) % (1 << (d - 1))) as u32;
                }
            }
            let base_flat = flatten_layers(&rows, branches);
            let base_caps = layer_capacities(&base_flat, branches, branches as u32);
            for d_mod in 2..10 {
                for r_mod in [0usize, branches / 2, branches - 1] {
                    for delta in [1u32, 5, 100, 100_000] {
                        let mut next = rows.clone();
                        next[d_mod][r_mod] = next[d_mod][r_mod].saturating_add(delta);
                        let next_flat = flatten_layers(&next, branches);
                        let next_caps = layer_capacities(&next_flat, branches, branches as u32);
                        for d in 1..10 {
                            assert!(
                                next_caps[d] >= base_caps[d],
                                "capacity dropped at d={} (R={}, mod d={}, r={}, +{})",
                                d,
                                branches,
                                d_mod,
                                r_mod,
                                delta
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn unseasoned_place_changes_nothing_in_x() {
        let branches = 12usize;
        let mut cells = vec![
            Buckets { epoch: 0, seasoned: 0, b0: 0, b1: 0, b2: 0, b3: 0 };
            branches
        ];
        let snap_from = |cs: &[Buckets]| -> Snapshot {
            let mut rows = vec![vec![0u32; branches]; 3];
            rows[1] = vec![1u32; branches];
            for r in 0..branches {
                rows[2][r] = cs[r].seasoned;
            }
            snapshot(&flatten_layers(&rows, branches), branches, 12)
        };
        let before = snap_from(&cells);
        assert_eq!(before.x, Q);

        // Admit 2 places per branch in epoch 0 (unseasoned)
        for c in &mut cells {
            *c = add_fresh(*c, 2);
        }
        // Same epoch: x unchanged
        assert_eq!(snap_from(&cells).x, before.x);
        // After 1 epoch turn (epoch 0 -> 1): still unseasoned, x unchanged
        for c in &mut cells {
            *c = turn(*c, 1);
        }
        assert_eq!(snap_from(&cells).x, before.x);
        // After 2nd epoch turn (epoch 1 -> 2): now seasoned, layer 2 fills and x becomes 2 * Q
        for c in &mut cells {
            *c = turn(*c, 2);
        }
        assert_eq!(snap_from(&cells).x, 2 * Q);
    }

    #[test]
    fn turning_1_3_4_and_1000_epochs_matches_one_by_one() {
        let seeds = [
            Buckets { epoch: 0, seasoned: 0, b0: 3, b1: 5, b2: 7, b3: 11 },
            Buckets { epoch: 1, seasoned: 10, b0: 2, b1: 4, b2: 6, b3: 8 },
            Buckets { epoch: 2, seasoned: 100, b0: 11, b1: 13, b2: 17, b3: 19 },
            Buckets { epoch: 3, seasoned: 50, b0: 1, b1: 0, b2: 9, b3: 4 },
            Buckets { epoch: 100, seasoned: MAX_U32 - 5, b0: 3, b1: 3, b2: 3, b3: 3 },
        ];
        for start in seeds {
            for jump in [0u32, 1, 2, 3, 4, 1_000] {
                let target = start.epoch + jump;
                let direct = turn(start, target);
                let mut stepped = start;
                for _ in 0..jump {
                    stepped = turn_one(stepped);
                }
                assert_eq!(direct, stepped, "mismatch for start={:?} jump={}", start, jump);

                let m = matured_buckets(start.epoch, target);
                let probe = turn(
                    Buckets { epoch: start.epoch, seasoned: 0, b0: 1, b1: 1, b2: 1, b3: 1 },
                    target,
                );
                assert_eq!(m.b0, probe.b0 == 0);
                assert_eq!(m.b1, probe.b1 == 0);
                assert_eq!(m.b2, probe.b2 == 0);
                assert_eq!(m.b3, probe.b3 == 0);
                if m.b0 { assert_eq!(direct.b0, 0); } else { assert_eq!(direct.b0, start.b0); }
                if m.b1 { assert_eq!(direct.b1, 0); } else { assert_eq!(direct.b1, start.b1); }
                if m.b2 { assert_eq!(direct.b2, 0); } else { assert_eq!(direct.b2, start.b2); }
                if m.b3 { assert_eq!(direct.b3, 0); } else { assert_eq!(direct.b3, start.b3); }
            }
        }
    }

    #[test]
    fn clock_going_back_changes_nothing() {
        let begun = 1_000_000u64;
        let epoch_ms = 2_419_200_000u64; // 28 days
        let e5 = epoch_of(begun, epoch_ms, begun + 5 * epoch_ms + 123, 0);
        assert_eq!(e5, 5);
        assert_eq!(epoch_of(begun, epoch_ms, begun + 2 * epoch_ms, e5), 5);
        assert_eq!(epoch_of(begun, epoch_ms, 0, e5), 5);
        assert_eq!(epoch_of(begun, 0, begun + 99 * epoch_ms, e5), 5);

        let b = Buckets { epoch: 5, seasoned: 20, b0: 1, b1: 2, b2: 3, b3: 4 };
        assert_eq!(turn(b, 5), b);
        assert_eq!(turn(b, 4), b);
        assert_eq!(turn(b, 0), b);
        assert_eq!(matured_buckets(5, 3), Matured { b0: false, b1: false, b2: false, b3: false });
    }

    #[test]
    fn no_founder_alive_and_7_and_64_founders() {
        // No founder alive: safe, no division by zero, x = Q, all capacities 0
        for branches in [7usize, 12, 64] {
            let mut rows = vec![vec![0u32; branches]; 5];
            rows[2] = vec![2u32; branches];
            let flat = flatten_layers(&rows, branches);
            let snap = snapshot(&flat, branches, 0);
            assert_eq!(snap.x, Q);
            assert_eq!(snap.means[1], MIN_MEAN);
            let caps = layer_capacities(&flat, branches, 0);
            assert_eq!(caps[1], 0);
            assert_eq!(caps[2], 0);
        }
        // Zero branches: safe, x = Q
        let zero_snap = snapshot(&[], 0, 0);
        assert_eq!(zero_snap.x, Q);
        assert_eq!(zero_snap.means[1], MIN_MEAN);

        // 7 and 64 founders: balanced binary trees fill frontier cleanly
        for branches in [7usize, 64] {
            let tree = build_balanced_binary(branches, 5);
            let snap = tree.snap();
            assert_eq!(snap.x, 5 * Q);
            // Depth 6 is at the frontier (deep = 0)
            let v = tree.nodes.iter().position(|n| n.depth == 5).unwrap();
            let ancs = tree.ancestors_of(v);
            assert_eq!(excess(6, snap.x, &snap.means, &ancs, 0), 0);

            // Single captured branch cannot move frontier far
            let mut rows = vec![vec![0u32; branches]; LAYERS];
            rows[1] = vec![1u32; branches];
            for d in 2..LAYERS {
                rows[d][0] = MAX_U32;
            }
            let cap_snap = snapshot(&flatten_layers(&rows, branches), branches, branches as u32);
            if branches == 7 {
                // cap_2 = ceil(28/7) = 4, phi = 2*4/28 = 2/7 -> geometric sum 1/(1-2/7) = 1.4 * Q = 91750.4
                assert!(cap_snap.x <= 91_751 && cap_snap.x >= 91_700);
            } else {
                // R = 64: cap_2 = 4, phi = 2*4/256 = 1/32 -> geometric sum 32/31 * Q = 67650.06
                assert!(cap_snap.x <= 67_651 && cap_snap.x >= 67_640);
            }
        }
    }

    #[test]
    fn shares_sum_to_amount_0_to_1000_and_limits() {
        let mut amounts: Vec<u128> = (0u128..=1_000).collect();
        amounts.push(u128::MAX - 2);
        amounts.push(u128::MAX - 1);
        amounts.push(u128::MAX);
        for amt in amounts {
            let sr = slash(amt, true);
            assert_eq!(sr.reporter + sr.pool, amt);
            assert!(sr.reporter <= sr.pool && sr.pool - sr.reporter <= 1);

            let su = slash(amt, false);
            assert_eq!(su.reporter, 0);
            assert_eq!(su.pool, amt);

            let sh = slash_held(amt, BondState::Held, true);
            assert_eq!(sh, sr);
            assert_eq!(slash_held(amt, BondState::Back, true), SlashShares { reporter: 0, pool: 0 });
            assert_eq!(slash_held(amt, BondState::Slashed, true), SlashShares { reporter: 0, pool: 0 });

            let so = slash_other_bond(amt, BondState::Held);
            assert_eq!(so, SlashShares { reporter: 0, pool: amt });
            assert_eq!(slash_other_bond(amt, BondState::Back), SlashShares { reporter: 0, pool: 0 });
            assert_eq!(slash_other_bond(amt, BondState::Slashed), SlashShares { reporter: 0, pool: 0 });

            let (slashed, rem) = complicit_parent_slash(amt);
            assert_eq!(slashed + rem, amt);
            assert!(slashed <= rem && rem - slashed <= 1);

            for outcome in [
                DepositOutcome::Upheld,
                DepositOutcome::Reasonable,
                DepositOutcome::Frivolous,
                DepositOutcome::Expired,
            ] {
                let d = deposit(outcome, amt);
                assert_eq!(d.challenger + d.challenged + d.pool, amt);
                if matches!(outcome, DepositOutcome::Frivolous) {
                    assert!(d.challenged <= d.pool && d.pool - d.challenged <= 1);
                }
            }
        }
    }

    #[test]
    fn place_state_transitions_and_section_3_3_1_rules() {
        let states = [
            PlaceState::Live,
            PlaceState::Dormant,
            PlaceState::Lapsed,
            PlaceState::Left,
            PlaceState::Struck,
        ];
        let events = [
            PlaceEvent::Leave,
            PlaceEvent::Struck,
            PlaceEvent::Stays,
            PlaceEvent::Silent,
            PlaceEvent::Lapse,
            PlaceEvent::Answered,
        ];
        for st in states {
            for has_case in [false, true] {
                for ev in events {
                    if let Some(tr) = transition_place(st, has_case, ev) {
                        let before = fills(st);
                        let after = fills(tr.next_state);
                        match (before, after) {
                            (true, false) => assert_eq!(tr.filling_delta, FillingDelta::Leave),
                            (false, true) => assert_eq!(tr.filling_delta, FillingDelta::Enter),
                            _ => assert_eq!(tr.filling_delta, FillingDelta::Same),
                        }
                        if matches!(ev, PlaceEvent::Leave) {
                            assert!(!has_case);
                            assert!(!matches!(st, PlaceState::Dormant));
                        }
                        if matches!(ev, PlaceEvent::Lapse) {
                            assert!(matches!(st, PlaceState::Dormant | PlaceState::Left));
                            assert_eq!(tr.next_state, PlaceState::Lapsed);
                            assert_eq!(tr.bond_action, BondAction::ForfeitToPool);
                            assert_eq!(tr.silence_action, SilenceAction::Clear);
                        }
                        if matches!(st, PlaceState::Left) && !matches!(ev, PlaceEvent::Answered) {
                            assert!(!fills(tr.next_state));
                        }
                    }
                }
            }
            assert_eq!(transition_place(PlaceState::Struck, false, PlaceEvent::Answered), None);
            assert_eq!(transition_place(st, true, PlaceEvent::Leave), None);
        }

        // §3.3.1 Rule 1: `open` follows `BondState::Held` and nothing else (unaffected by half-slash or leave)
        assert!(bond_counts_open(BondState::Held));
        assert!(!bond_counts_open(BondState::Back));
        assert!(!bond_counts_open(BondState::Slashed));
        let (half_to_pool, half_still_held) = complicit_parent_slash(101);
        assert_eq!((half_to_pool, half_still_held), (50, 51));
        assert!(bond_counts_open(BondState::Held)); // half-slashed bond remains Held and counts in `open`

        // §3.3.1 Rule 2: Lapsed and back again without a bond, re-enters filling, tenured by age
        let lapse = transition_place(PlaceState::Dormant, false, PlaceEvent::Lapse).unwrap();
        assert_eq!(lapse.next_state, PlaceState::Lapsed);
        assert_eq!(lapse.filling_delta, FillingDelta::Leave);
        assert_eq!(lapse.bond_action, BondAction::ForfeitToPool);
        assert_eq!(lapse.silence_action, SilenceAction::Clear);
        let back = transition_place(PlaceState::Lapsed, false, PlaceEvent::Answered).unwrap();
        assert_eq!(back.next_state, PlaceState::Live);
        assert_eq!(back.filling_delta, FillingDelta::Enter);
        assert_eq!(back.bond_action, BondAction::Keep); // bond stays Slashed; does not re-enter `open`
        assert_eq!(back.silence_action, SilenceAction::Clear);
        assert!(!bond_counts_open(BondState::Slashed));
        assert!(is_counted(PlaceState::Live, 0, 1, false, false, 0));
        assert!(!is_tenured(PlaceState::Live, 0, 12, false, BondState::Slashed, false, 0));
        assert!(is_tenured(PlaceState::Live, 0, 13, false, BondState::Slashed, false, 0));

        // §3.3.1 Rule 3: Leave keeps bond held; Left can be challenged iff bond held; Left -> Struck
        let left = transition_place(PlaceState::Live, false, PlaceEvent::Leave).unwrap();
        assert_eq!(left.next_state, PlaceState::Left);
        assert_eq!(left.filling_delta, FillingDelta::Leave);
        assert_eq!(left.bond_action, BondAction::Keep);
        assert!(can_challenge(PlaceState::Left, BondState::Held, false));
        assert!(!can_challenge(PlaceState::Left, BondState::Held, true));
        assert!(!can_challenge(PlaceState::Left, BondState::Back, false));
        assert!(!can_challenge(PlaceState::Left, BondState::Slashed, false));
        assert!(!can_challenge(PlaceState::Struck, BondState::Held, false));
        let left_struck = transition_place(PlaceState::Left, true, PlaceEvent::Struck).unwrap();
        assert_eq!(left_struck.next_state, PlaceState::Struck);
        assert_eq!(left_struck.filling_delta, FillingDelta::Same);
        assert_eq!(left_struck.bond_action, BondAction::Slash);
        assert_eq!(left_struck.silence_action, SilenceAction::Clear);

        // §3.3.1 Rule 4: One place for life; `return` shifts age & held bond by time away, keeps penalties,
        // counts from next epoch; bond ending while left -> lapsed (`return` refused); lapsed + leave stays lapsed (`return` refused);
        // `answered` and `rekey` bring a Left place back to Live immediately; `stays` keeps Left.
        let rr = return_place(
            PlaceState::Left,
            false,
            None,
            Some(5),
            2,
            BondState::Held,
            3,
            BARRED_FOREVER,
            20,
            10,
        )
        .unwrap();
        assert_eq!(rr.next_state, PlaceState::Live);
        assert_eq!(rr.filling_delta, FillingDelta::Enter);
        assert_eq!(rr.epoch, 7); // 2 + (10 - 5)
        assert_eq!(rr.bond_epoch, 8); // 3 + (10 - 5)
        assert_eq!(rr.barred_until, BARRED_FOREVER); // permanent bar kept
        assert_eq!(rr.penalized_until, 20); // longer penalty kept (> 10 + 1)
        assert!(!is_counted(rr.next_state, rr.epoch, 10, false, false, rr.penalized_until));

        // Return without prior penalties: counted & may vouch only from next epoch (epoch + 1)
        let rr2 = return_place(
            PlaceState::Left,
            false,
            None,
            Some(4),
            0,
            BondState::Back,
            0,
            0,
            0,
            9,
        )
        .unwrap();
        assert_eq!(rr2.epoch, 5); // 0 + (9 - 4)
        assert_eq!(rr2.bond_epoch, 0); // Back bond not shifted
        assert_eq!(rr2.barred_until, 10); // 9 + 1
        assert_eq!(rr2.penalized_until, 10); // 9 + 1
        assert!(!is_counted(rr2.next_state, rr2.epoch, 9, false, false, rr2.penalized_until));
        assert!(is_counted(rr2.next_state, rr2.epoch, 10, false, false, rr2.penalized_until));
        assert!(!can_vouch(rr2.next_state, rr2.epoch, 9, false, false, false, rr2.barred_until));
        assert!(can_vouch(rr2.next_state, rr2.epoch, 10, false, false, false, rr2.barred_until));

        // Return refused with open case or silent_since set
        assert_eq!(return_place(PlaceState::Left, true, None, Some(4), 0, BondState::Held, 0, 0, 0, 9), None);
        assert_eq!(return_place(PlaceState::Left, false, Some(6), Some(4), 0, BondState::Held, 0, 0, 0, 9), None);

        // Left while bond held, bond paid back (or slashed) -> state becomes Lapsed, `return` refused!
        let after_payback = state_after_bond_end(PlaceState::Left);
        assert_eq!(after_payback, PlaceState::Lapsed);
        assert_eq!(return_place(after_payback, false, None, Some(4), 0, BondState::Back, 0, 0, 0, 15), None);
        assert_eq!(state_after_bond_end(PlaceState::Live), PlaceState::Live);

        // Lapsed, leave -> stays Lapsed, `return` refused!
        let lapsed_leave = transition_place(PlaceState::Lapsed, false, PlaceEvent::Leave).unwrap();
        assert_eq!(lapsed_leave.next_state, PlaceState::Lapsed);
        assert_eq!(lapsed_leave.filling_delta, FillingDelta::Same);
        assert_eq!(return_place(lapsed_leave.next_state, false, None, None, 0, BondState::Slashed, 0, 0, 0, 20), None);

        // Left + answered -> Live immediately; can_rekey(Left) == true; Left + stays -> stays Left
        let left_ans = transition_place(PlaceState::Left, true, PlaceEvent::Answered).unwrap();
        assert_eq!(left_ans.next_state, PlaceState::Live);
        assert_eq!(left_ans.filling_delta, FillingDelta::Enter);
        assert_eq!(left_ans.silence_action, SilenceAction::Clear);
        assert!(can_rekey(PlaceState::Left));
        assert!(!can_rekey(PlaceState::Struck));
        assert!(can_rekey(PlaceState::Live));
        assert!(can_rekey(PlaceState::Dormant));
        assert!(can_rekey(PlaceState::Lapsed));
        let left_stays = transition_place(PlaceState::Left, true, PlaceEvent::Stays).unwrap();
        assert_eq!(left_stays.next_state, PlaceState::Left);
        assert_eq!(left_stays.silence_action, SilenceAction::Clear);

        // §3.3.1 Rule 5: Leaving while dormant refused; Left -> Silent -> Lapse sends bond to pool & lapses!
        assert_eq!(transition_place(PlaceState::Dormant, false, PlaceEvent::Leave), None);
        assert_eq!(transition_place(PlaceState::Dormant, true, PlaceEvent::Leave), None);
        let left_silent = transition_place(PlaceState::Left, true, PlaceEvent::Silent).unwrap();
        assert_eq!(left_silent.next_state, PlaceState::Left);
        assert_eq!(left_silent.filling_delta, FillingDelta::Same);
        assert_eq!(left_silent.bond_action, BondAction::Keep);
        assert_eq!(left_silent.silence_action, SilenceAction::StartIfUnset);
        let s10 = apply_silence(None, left_silent.silence_action, 10);
        assert_eq!(s10, Some(10));
        // A second silence preserves the original `silent_since`
        assert_eq!(apply_silence(s10, SilenceAction::StartIfUnset, 15), Some(10));
        // While `silent_since` is set, the bond is never paid back, however old
        assert!(!bond_releasable(BondState::Held, 0, 100, false, s10));
        assert!(!silence_lapsed(s10, 22));
        assert!(silence_lapsed(s10, 23));
        let left_lapse = transition_place(PlaceState::Left, false, PlaceEvent::Lapse).unwrap();
        assert_eq!(left_lapse.next_state, PlaceState::Lapsed);
        assert_eq!(left_lapse.filling_delta, FillingDelta::Same);
        assert_eq!(left_lapse.bond_action, BondAction::ForfeitToPool);
        assert_eq!(left_lapse.silence_action, SilenceAction::Clear);
        assert_eq!(apply_silence(s10, left_lapse.silence_action, 23), None);
        assert_eq!(return_place(left_lapse.next_state, false, None, None, 0, BondState::Slashed, 0, 0, 0, 25), None);
        // Clearing silence via `stays` allows a mature bond to be released again
        let cleared = apply_silence(s10, left_stays.silence_action, 12);
        assert_eq!(cleared, None);
        assert!(bond_releasable(BondState::Held, 0, 13, false, cleared));

        // §3.2 exact payment `admission_bond` and §6.4 `founder_offer_open`
        assert_eq!(admission_bond(1_000, 2_999), None);
        assert_eq!(admission_bond(1_000, 3_000), Some(2_000));
        assert_eq!(admission_bond(1_000, 3_500), Some(2_500));
        assert_eq!(admission_bond(THIRD_U128 + 1, u128::MAX), None);
        assert!(founder_offer_open(2, 0));
        assert!(founder_offer_open(2, 1));
        assert!(!founder_offer_open(2, 2));

        // §3.3.1 Rules 6–7 & §3.3: Struck fake's bonds for others go to pool; never paid back to struck/complicit
        let se = struck_effects();
        assert!(se.slash_own_bond && se.slash_posted_bonds_to_pool && se.orphan_children);
        assert!(child_bond_to_pool(PlaceState::Struck, false));
        assert!(child_bond_to_pool(PlaceState::Live, true));
        assert!(!child_bond_to_pool(PlaceState::Live, false));
        assert!(!child_bond_to_pool(PlaceState::Left, false));

        // §1.4 & §3.2: Adopter's bond matures 13 epochs after `bond_epoch` (adoption), not `admitted_epoch`
        assert!(!bond_releasable(BondState::Held, 10, 22, false, None));
        assert!(bond_releasable(BondState::Held, 10, 23, false, None));
        assert!(!bond_releasable(BondState::Held, 10, 23, true, None));
        assert!(!bond_releasable(BondState::Back, 10, 23, false, None));
        // Admitted at 2, adopted at 10 -> at epoch 15 (13 after admission) still NOT releasable
        assert!(!bond_releasable(BondState::Held, 10, 15, false, None));

        // §1.2: Opening founder tenured at epoch 0; governance-added founder only after 13 epochs
        assert!(is_seasoned(0, 0, true));
        assert!(is_counted(PlaceState::Live, 0, 0, true, false, 0));
        assert!(is_tenured(PlaceState::Live, 0, 0, true, BondState::Back, false, 0));
        // Added founder at epoch 5: seasoned and counted immediately, tenured only from epoch 18
        assert!(is_seasoned(5, 5, true));
        assert!(is_counted(PlaceState::Live, 5, 5, true, false, 0));
        assert!(!is_tenured(PlaceState::Live, 5, 5, false, BondState::Back, false, 0));
        assert!(!is_tenured(PlaceState::Live, 5, 17, false, BondState::Back, false, 0));
        assert!(is_tenured(PlaceState::Live, 5, 18, false, BondState::Back, false, 0));

        // Ordinary eligibility & voucher penalties
        assert!(!is_seasoned(5, 6, false));
        assert!(is_seasoned(5, 7, false));
        assert!(!is_counted(PlaceState::Live, 5, 5, false, false, 0));
        assert!(is_counted(PlaceState::Live, 5, 6, false, false, 0));
        assert!(!is_counted(PlaceState::Live, 5, 6, false, true, 0));
        assert!(!is_counted(PlaceState::Dormant, 5, 6, false, false, 0));
        assert!(can_vouch(PlaceState::Live, 0, 2, false, false, false, 0));
        assert!(!can_vouch(PlaceState::Live, 0, 2, false, true, false, 0));
        assert!(!can_vouch(PlaceState::Live, 0, 2, false, false, true, 0));
        assert!(!can_vouch(PlaceState::Live, 0, 2, false, false, false, 3));
        assert!(!can_vouch(PlaceState::Live, 0, MAX_U32, true, false, false, BARRED_FOREVER));
        assert!(!is_tenured(PlaceState::Live, 10, 23, false, BondState::Held, false, 0));
        assert!(is_tenured(PlaceState::Live, 10, 23, false, BondState::Back, false, 0));

        let fair = voucher_penalty(VoucherVerdict::Fair, 10, 0, 0);
        assert!(fair.slash_this_bond && !fair.slash_all_open_bonds && !fair.inspect_open_children && fair.barred_until == 0);
        let careless = voucher_penalty(VoucherVerdict::Careless, 10, 0, 0);
        assert!(careless.slash_this_bond && !careless.slash_all_open_bonds && careless.inspect_open_children && careless.barred_until == 16);
        let complicit = voucher_penalty(VoucherVerdict::Complicit, 10, 0, 0);
        assert!(complicit.slash_this_bond && complicit.slash_all_open_bonds && complicit.barred_until == BARRED_FOREVER && complicit.out_of_sets_until == 23 && complicit.penalize_parent_voucher && complicit.orphan_children);
        assert_eq!(double_earlier_penalty(10, 0, 0), (23, 23));
    }
}
