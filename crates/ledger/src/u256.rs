//! Numbers of 256 bits, big-endian in 32 bytes as they are written. No product loses a bit before it is
//! divided.
pub type Word = [u8; 32];
/// 32 bits each, the lowest first.
type Limbs<const N: usize> = [u32; N];

fn limbs(a: &Word) -> Limbs<8> {
    core::array::from_fn(|i| u32::from_be_bytes(core::array::from_fn(|j| a[28 - 4 * i + j])))
}
fn word(a: &[u32]) -> Word {
    let mut out = [0; 32];
    for (to, x) in out.rchunks_exact_mut(4).zip(a) {
        to.copy_from_slice(&x.to_be_bytes());
    }
    out
}
/// The lowest 32 bits.
const fn low(x: u64) -> u32 {
    (x & 0xffff_ffff) as u32
}

pub fn widen(n: u64) -> Word {
    let mut x = [0; 32];
    x[24..].copy_from_slice(&n.to_be_bytes());
    x
}

pub fn add(a: &Word, b: &Word) -> Option<Word> {
    let (a, b) = (limbs(a), limbs(b));
    let mut carry = 0;
    let sum: Limbs<8> = core::array::from_fn(|i| {
        let x = a[i] as u64 + b[i] as u64 + carry;
        carry = x >> 32;
        low(x)
    });
    (carry == 0).then(|| word(&sum))
}
pub fn sub(a: &Word, b: &Word) -> Option<Word> {
    let (a, b) = (limbs(a), limbs(b));
    let mut borrow = 0;
    let rest: Limbs<8> = core::array::from_fn(|i| {
        let x = (a[i] as u64).wrapping_sub(b[i] as u64 + borrow);
        borrow = x >> 63;
        low(x)
    });
    (borrow == 0).then(|| word(&rest))
}
fn product(a: &Word, b: &Word) -> Limbs<16> {
    let (a, b) = (limbs(a), limbs(b));
    let mut out = [0; 16];
    for i in 0..8 {
        let mut carry = 0;
        for j in 0..8 {
            let x = a[i] as u64 * b[j] as u64 + out[i + j] as u64 + carry;
            out[i + j] = low(x);
            carry = x >> 32;
        }
        out[i + 8] = low(carry);
    }
    out
}
pub fn mul(a: &Word, b: &Word) -> Option<Word> {
    let p = product(a, b);
    (p[8..] == [0; 8]).then(|| word(&p[..8]))
}
pub fn div(a: &Word, b: &Word) -> Option<Word> {
    let mut n = [0; 17];
    n[..8].copy_from_slice(&limbs(a));
    divide(n, limbs(b))
}
/// `a * b / d`, rounded down.
pub fn mul_div(a: &Word, b: &Word, d: &Word) -> Option<Word> {
    let mut n = [0; 17];
    n[..16].copy_from_slice(&product(a, b));
    divide(n, limbs(d))
}

/// Long division in digits of 32 bits (Knuth, The Art of Computer Programming 2, 4.3.1, algorithm D). None by
/// zero, or when the quotient has more than 256 bits. The highest digit of `n` is 0.
fn divide(mut n: Limbs<17>, mut d: Limbs<8>) -> Option<Word> {
    let len = d.iter().rposition(|x| *x != 0)? + 1;
    if n[8..16].iter().rev().ge(d.iter().rev()) {
        return None;
    }
    // With the divisor's highest bit set, a digit guessed from the highest two is at most two too large
    let shift = d[len - 1].leading_zeros();
    shift_left(&mut d, shift);
    shift_left(&mut n, shift);
    let (d, first) = (&d[..len], d[len - 1] as u64);
    let second = if len > 1 { d[len - 2] as u64 } else { 0 };
    let mut q = [0; 8];
    for at in (0..8).rev() {
        let n = &mut n[at..][..=len];
        let top = (n[len] as u64) << 32 | n[len - 1] as u64;
        let below = if len > 1 { n[len - 2] as u64 } else { 0 };
        let (mut digit, mut rest) = (top / first, top % first);
        while digit >> 32 != 0 || digit * second > (rest << 32 | below) {
            digit -= 1;
            rest += first;
            if rest >> 32 != 0 {
                break;
            }
        }
        let mut carry = 0;
        for (x, y) in n.iter_mut().zip(d) {
            let p = digit * *y as u64 + carry;
            let (rest, less) = x.overflowing_sub(low(p));
            *x = rest;
            carry = (p >> 32) + less as u64;
        }
        let (rest, less) = (n[len] as u64).overflowing_sub(carry);
        n[len] = low(rest);
        if less {
            // Still one too large, which is rare
            digit -= 1;
            let mut carry = 0;
            for (x, y) in n.iter_mut().zip(d) {
                let sum = *x as u64 + *y as u64 + carry;
                *x = low(sum);
                carry = sum >> 32;
            }
            n[len] = n[len].wrapping_add(low(carry));
        }
        q[at] = low(digit);
    }
    Some(word(&q))
}
fn shift_left(a: &mut [u32], by: u32) {
    let mut carry = 0;
    for x in a {
        let wide = (*x as u64) << by | carry;
        *x = low(wide);
        carry = wide >> 32;
    }
}
