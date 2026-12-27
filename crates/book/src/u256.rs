//! Numbers of 256 bits, big-endian in 32 bytes as they are written.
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
