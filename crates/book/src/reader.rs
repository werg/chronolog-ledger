//! Canonical CBOR as the ledger writes it, read piece by piece.
//!
//! The canonical form leaves no choice: every number is as short as it can be, and a map's keys are texts,
//! sorted, shorter ones first. So a record is read field by field in that order, and whatever differs from it
//! is malformed.
use alloc::vec::Vec;

/// What holds many transitions, such as a request.
pub const MAX_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_DEPTH: usize = 32;

/// The tag of a whole number that takes more than 64 bits.
const LARGE: u64 = 2;

/// Bytes that are not what a reader expects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Malformed;
pub type Read<T> = Result<T, Malformed>;
pub fn ensure(so: bool) -> Read<()> {
    if so {
        Ok(())
    } else {
        Err(Malformed)
    }
}

/// Read all of `bytes` by `read`.
pub fn whole<'a, T>(bytes: &'a [u8], read: impl FnOnce(&mut Reader<'a>) -> Read<T>) -> Read<T> {
    ensure(bytes.len() <= MAX_BYTES)?;
    all_of(bytes, read)
}
/// The same without a limit, for a message whose parts have limits of their own.
pub fn all_of<'a, T>(bytes: &'a [u8], read: impl FnOnce(&mut Reader<'a>) -> Read<T>) -> Read<T> {
    let mut r = Reader { rest: bytes };
    let x = read(&mut r)?;
    ensure(r.rest.is_empty())?;
    Ok(x)
}

#[derive(Clone)]
pub struct Reader<'a> {
    rest: &'a [u8],
}
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Read<&'a [u8]> {
        let (a, b) = self.rest.split_at_checked(n).ok_or(Malformed)?;
        self.rest = b;
        Ok(a)
    }
    /// The kind of the next value and its number.
    fn head(&mut self) -> Read<(u8, u64)> {
        let first = self.take(1)?[0];
        let (major, a) = (first >> 5, first & 31);
        if a < 24 {
            return Ok((major, a as u64));
        }
        ensure(a <= 27 && major != 7)?;
        let n = self.take(1 << (a - 24))?.iter().fold(0, |n, b| n << 8 | *b as u64);
        ensure(additional(n) == a)?;
        Ok((major, n))
    }
    fn expect(&mut self, major: u8) -> Read<u64> {
        let (m, n) = self.head()?;
        ensure(m == major)?;
        Ok(n)
    }
    fn chunk(&mut self, major: u8) -> Read<&'a [u8]> {
        let n = self.expect(major)?;
        self.take(usize::try_from(n).map_err(|_| Malformed)?)
    }
    pub fn uint(&mut self) -> Read<u64> {
        self.expect(0)
    }
    pub fn bytes(&mut self) -> Read<&'a [u8]> {
        self.chunk(2)
    }
    pub fn text(&mut self) -> Read<&'a str> {
        core::str::from_utf8(self.chunk(3)?).map_err(|_| Malformed)
    }
    /// A tag.
    pub fn tag(&mut self) -> Read<u64> {
        self.expect(6)
    }
    /// A whole number below 2^128 that isn't below zero: one too large for 64 bits has a tag and its bytes.
    pub fn whole(&mut self) -> Read<u128> {
        if self.kind() != Some(6) {
            return self.uint().map(u128::from);
        }
        ensure(self.tag()? == LARGE)?;
        let bytes = self.bytes()?;
        ensure((9..=16).contains(&bytes.len()) && bytes[0] != 0)?;
        Ok(bytes.iter().fold(0, |n, b| n << 8 | u128::from(*b)))
    }
    pub fn boolean(&mut self) -> Read<bool> {
        match self.take(1)?[0] {
            0xf4 => Ok(false),
            0xf5 => Ok(true),
            _ => Err(Malformed),
        }
    }
    pub fn array(&mut self) -> Read<u64> {
        self.expect(4)
    }
    pub fn map(&mut self) -> Read<u64> {
        self.expect(5)
    }
    pub fn tuple(&mut self, n: u64) -> Read<()> {
        ensure(self.array()? == n)
    }
    pub fn fields(&mut self, n: u64) -> Read<()> {
        ensure(self.map()? == n)
    }
    pub fn key(&mut self, name: &str) -> Read<()> {
        ensure(self.chunk(3)? == name.as_bytes())
    }
    /// The next value when it is not null.
    pub fn some(&mut self) -> bool {
        match self.rest {
            [0xf6, rest @ ..] => {
                self.rest = rest;
                false
            }
            _ => true,
        }
    }
    /// The kind of the next value, as its first three bits say.
    pub fn kind(&self) -> Option<u8> {
        self.rest.first().map(|first| first >> 5)
    }
    /// The bytes of the next value, whatever it is (allowing CBOR tag 2 bignums up to 128 bits, as in balance rows).
    pub fn any(&mut self) -> Read<&'a [u8]> {
        self.taken(|r| r.skip(0, true))
    }
    /// The bytes of the next strict ledger CBOR value (no tags, matching Lean `decodeLedgerCbor`).
    pub fn any_canonical(&mut self) -> Read<&'a [u8]> {
        self.taken(|r| r.skip(0, false))
    }
    /// The bytes that `read` reads.
    pub fn taken(&mut self, read: impl FnOnce(&mut Self) -> Read<()>) -> Read<&'a [u8]> {
        let from = self.rest;
        read(self)?;
        Ok(&from[..from.len() - self.rest.len()])
    }
    fn skip(&mut self, depth: usize, allow_large: bool) -> Read<()> {
        ensure(depth <= MAX_DEPTH)?;
        let at = self.rest;
        match self.head()? {
            (0, _) | (7, 20..=22) => Ok(()),
            // A whole number above 64 bits (up to 128 bits), only allowed in non-strict contexts such as balance rows
            (6, LARGE) if allow_large => {
                let bytes = self.bytes()?;
                ensure((9..=16).contains(&bytes.len()) && bytes[0] != 0)
            }
            (2, _) => {
                self.rest = at;
                self.bytes().map(|_| ())
            }
            (3, _) => {
                self.rest = at;
                self.text().map(|_| ())
            }
            (4, n) => {
                for _ in 0..n {
                    self.skip(depth + 1, allow_large)?;
                }
                Ok(())
            }
            (5, n) => {
                let mut last: Option<&str> = None;
                for _ in 0..n {
                    ensure(depth < MAX_DEPTH)?;
                    let key = self.text()?;
                    ensure(last.is_none_or(|last| before(last, key)))?;
                    last = Some(key);
                    self.skip(depth + 1, allow_large)?;
                }
                Ok(())
            }
            _ => Err(Malformed),
        }
    }
}
/// The order of keys: a text's head is its length, so shorter ones come first.
pub const fn before(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return a.len() < b.len();
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    false
}

fn additional(n: u64) -> u8 {
    match n {
        0..=23 => (n & 31) as u8,
        24..=0xff => 24,
        0x100..=0xffff => 25,
        0x1_0000..=0xffff_ffff => 26,
        _ => 27,
    }
}
/// A place in a list that is held in memory, or its length. Whatever machine runs this, none has 2^32 parts:
/// all of them were read from fewer bytes.
pub fn place(n: usize) -> u32 {
    u32::try_from(n).expect("a list has fewer than 2^32 parts")
}
pub fn head(out: &mut Vec<u8>, major: u8, n: u64) {
    let a = additional(n);
    out.push(major << 5 | a);
    if a >= 24 {
        out.extend_from_slice(&n.to_be_bytes()[8 - (1 << (a - 24))..]);
    }
}
/// A whole number, as `Reader::whole` reads it.
pub fn write_whole(out: &mut Vec<u8>, n: u128) {
    if let Ok(n) = u64::try_from(n) {
        return head(out, 0, n);
    }
    head(out, 6, LARGE);
    let bytes = n.to_be_bytes();
    write_bytes(out, &bytes[n.leading_zeros() as usize / 8..]);
}
pub fn write_text(out: &mut Vec<u8>, s: &str) {
    head(out, 3, s.len() as u64);
    out.extend_from_slice(s.as_bytes());
}
pub fn write_bytes(out: &mut Vec<u8>, b: &[u8]) {
    head(out, 2, b.len() as u64);
    out.extend_from_slice(b);
}
