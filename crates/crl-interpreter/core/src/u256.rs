// Big-endian bytes throughout. Keep all 512 product bits until after division.
pub type Word = [u8; 32];

pub fn widen(n: u64) -> Word {
    let mut x = [0; 32];
    x[24..].copy_from_slice(&n.to_be_bytes());
    x
}

pub fn add(a: Word, b: Word) -> Option<Word> {
    let mut out = [0; 32];
    let mut carry = 0u16;
    for i in (0..32).rev() {
        carry += a[i] as u16 + b[i] as u16;
        out[i] = carry as u8;
        carry >>= 8;
    }
    (carry == 0).then_some(out)
}

fn subtract(a: &mut Word, b: Word) -> bool {
    let mut borrow = 0i16;
    for i in (0..32).rev() {
        let diff = a[i] as i16 - b[i] as i16 - borrow;
        a[i] = diff as u8;
        borrow = (diff < 0) as i16;
    }
    borrow != 0
}
pub fn sub(mut a: Word, b: Word) -> Option<Word> {
    (!subtract(&mut a, b)).then_some(a)
}

pub fn product(a: Word, b: Word) -> [u8; 64] {
    let mut out = [0; 64];
    for i in (0..32).rev() {
        let mut carry = 0u16;
        for j in (0..32).rev() {
            let k = i + j + 1;
            carry += a[i] as u16 * b[j] as u16 + out[k] as u16;
            out[k] = carry as u8;
            carry >>= 8;
        }
        out[i] = carry as u8;
    }
    out
}

pub fn divide(numerator: &[u8], d: Word) -> Option<Word> {
    if d == [0; 32] {
        return None;
    }
    let mut rem = [0u8; 32];
    let mut q = [0u8; 32];
    for (i, byte) in numerator.iter().enumerate() {
        for bit in (0..8).rev() {
            let mut carry = (byte >> bit) & 1;
            for r in rem.iter_mut().rev() {
                let next = *r >> 7;
                *r = (*r << 1) | carry;
                carry = next;
            }
            if carry != 0 || rem >= d {
                subtract(&mut rem, d);
                let idx = (32 + i).checked_sub(numerator.len())?;
                q[idx] |= 1 << bit;
            }
        }
    }
    Some(q)
}
