//! SHA-256 (FIPS 180-4).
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


pub fn hash(data: &[u8]) -> [u8; 32] {
    let mut state = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let mut blocks = data.chunks_exact(64);
    for block in &mut blocks {
        compress(&mut state, block);
    }
    // The end: what is left, a bit, and the length in bits
    let rest = blocks.remainder();
    let mut end = [0; 128];
    end[..rest.len()].copy_from_slice(rest);
    end[rest.len()] = 128;
    let size = if rest.len() < 56 { 64 } else { 128 };
    end[size - 8..size].copy_from_slice(&(8 * data.len() as u64).to_be_bytes());
    for block in end[..size].chunks_exact(64) {
        compress(&mut state, block);
    }
    let mut digest = [0; 32];
    for (out, x) in digest.chunks_exact_mut(4).zip(state) {
        out.copy_from_slice(&x.to_be_bytes());
    }
    digest
}

fn compress(state: &mut [u32; 8], block: &[u8]) {
    let mut w = [0; 16];
    for (x, bytes) in w.iter_mut().zip(block.chunks_exact(4)) {
        *x = u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    // The names change places from one round to the next, so that nothing has to be moved
    macro_rules! round {
        ($a:ident $b:ident $c:ident $d:ident $e:ident $f:ident $g:ident $h:ident, $k:expr, $w:expr) => {
            let sum = $e.rotate_right(6) ^ $e.rotate_right(11) ^ $e.rotate_right(25);
            let t = $h.wrapping_add(sum).wrapping_add($g ^ ($e & ($f ^ $g))).wrapping_add($k).wrapping_add($w);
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
