//! Canonical ledger CBOR, read straight into the ledger's types.
//!
//! The canonical form leaves no choice: a map's keys are texts, sorted, shorter ones first. So a
//! record is read field by field in that order, and whatever differs from it is malformed.
use alloc::{rc::Rc, vec::Vec};
use core::ops::Deref;

/// What holds many transitions, such as a request.
pub const MAX_BYTES: usize = 16 * 1024 * 1024;
/// One transition, statement, import or piece of evidence.
pub const MAX_PART_BYTES: usize = 1024 * 1024;
pub const MAX_DEPTH: usize = 32;

/// Bytes that are not what a reader expects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Malformed;
pub type Read<T> = Result<T, Malformed>;

pub trait Cbor: Sized {
    fn read(r: &mut Reader) -> Read<Self>;
    fn write(&self, out: &mut Vec<u8>);
}

pub fn encode(x: &impl Cbor) -> Vec<u8> {
    let mut out = Vec::new();
    x.write(&mut out);
    out
}
pub fn decode<T: Cbor>(bytes: &[u8]) -> Read<T> {
    whole(bytes, T::read)
}
/// One transition, statement, import or piece of evidence.
pub fn decode_part<T: Cbor>(bytes: &[u8]) -> Read<T> {
    if bytes.len() > MAX_PART_BYTES {
        return Err(Malformed);
    }
    decode(bytes)
}
/// Read all of `bytes` by `read`.
pub fn whole<T>(bytes: &[u8], read: impl FnOnce(&mut Reader) -> Read<T>) -> Read<T> {
    if bytes.len() > MAX_BYTES {
        return Err(Malformed);
    }
    let mut r = Reader { rest: bytes };
    let x = read(&mut r)?;
    if r.rest.is_empty() {
        Ok(x)
    } else {
        Err(Malformed)
    }
}

pub struct Reader<'a> {
    rest: &'a [u8],
}
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Read<&'a [u8]> {
        let (a, b) = self.rest.split_at_checked(n).ok_or(Malformed)?;
        self.rest = b;
        Ok(a)
    }
    /// The kind of the next value and its number, which must be written as short as it can be.
    fn head(&mut self) -> Read<(u8, u64)> {
        let first = self.take(1)?[0];
        let (major, a) = (first >> 5, first & 31);
        if a < 24 {
            return Ok((major, a as u64));
        }
        if a > 27 || major == 7 {
            return Err(Malformed);
        }
        let n = self.take(1 << (a - 24))?.iter().fold(0, |n, b| n << 8 | *b as u64);
        if additional(n) == a {
            Ok((major, n))
        } else {
            Err(Malformed)
        }
    }
    fn expect(&mut self, major: u8) -> Read<u64> {
        match self.head()? {
            (m, n) if m == major => Ok(n),
            _ => Err(Malformed),
        }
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
    pub fn array(&mut self) -> Read<u64> {
        self.expect(4)
    }
    pub fn map(&mut self) -> Read<u64> {
        self.expect(5)
    }
    pub fn tuple(&mut self, n: u64) -> Read<()> {
        self.exact(4, n)
    }
    pub fn fields(&mut self, n: u64) -> Read<()> {
        self.exact(5, n)
    }
    fn exact(&mut self, major: u8, n: u64) -> Read<()> {
        if self.expect(major)? == n {
            Ok(())
        } else {
            Err(Malformed)
        }
    }
    pub fn key(&mut self, name: &str) -> Read<()> {
        if self.text()? == name {
            Ok(())
        } else {
            Err(Malformed)
        }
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
    /// Whether the next value is this text, which is not read.
    pub fn next_is(&self, name: &str) -> bool {
        Reader { rest: self.rest }.text() == Ok(name)
    }
    /// Pass over any canonical value.
    fn skip(&mut self, depth: usize) -> Read<()> {
        if depth > MAX_DEPTH {
            return Err(Malformed);
        }
        let at = self.rest;
        match self.head()? {
            (0, _) | (7, 20..=22) => Ok(()),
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
                    self.skip(depth + 1)?;
                }
                Ok(())
            }
            (5, n) => {
                let mut last: Option<&str> = None;
                for _ in 0..n {
                    if depth == MAX_DEPTH {
                        return Err(Malformed);
                    }
                    let key = self.text()?;
                    if last.is_some_and(|last| !before(last, key)) {
                        return Err(Malformed);
                    }
                    last = Some(key);
                    self.skip(depth + 1)?;
                }
                Ok(())
            }
            _ => Err(Malformed),
        }
    }
}
/// The order of keys: a text's head is its length, so shorter ones come first.
const fn before(a: &str, b: &str) -> bool {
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
pub const fn sorted(keys: &[&str]) -> bool {
    let mut i = 1;
    while i < keys.len() {
        if !before(keys[i - 1], keys[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn additional(n: u64) -> u8 {
    match n {
        0..=23 => n as u8,
        24..=0xff => 24,
        0x100..=0xffff => 25,
        0x1_0000..=0xffff_ffff => 26,
        _ => 27,
    }
}
pub fn head(out: &mut Vec<u8>, major: u8, n: u64) {
    let a = additional(n);
    out.push(major << 5 | a);
    if a >= 24 {
        out.extend_from_slice(&n.to_be_bytes()[8 - (1 << (a - 24))..]);
    }
}
pub fn write_text(out: &mut Vec<u8>, s: &str) {
    head(out, 3, s.len() as u64);
    out.extend_from_slice(s.as_bytes());
}
pub fn write_bytes(out: &mut Vec<u8>, b: &[u8]) {
    head(out, 2, b.len() as u64);
    out.extend_from_slice(b);
}
pub fn write_all<'a, T: Cbor + 'a>(out: &mut Vec<u8>, xs: impl ExactSizeIterator<Item = &'a T>) {
    head(out, 4, xs.len() as u64);
    xs.for_each(|x| x.write(out));
}

impl Cbor for u64 {
    fn read(r: &mut Reader) -> Read<Self> {
        r.uint()
    }
    fn write(&self, out: &mut Vec<u8>) {
        head(out, 0, *self);
    }
}
impl Cbor for u32 {
    fn read(r: &mut Reader) -> Read<Self> {
        r.uint()?.try_into().map_err(|_| Malformed)
    }
    fn write(&self, out: &mut Vec<u8>) {
        head(out, 0, *self as u64);
    }
}
impl Cbor for u16 {
    fn read(r: &mut Reader) -> Read<Self> {
        r.uint()?.try_into().map_err(|_| Malformed)
    }
    fn write(&self, out: &mut Vec<u8>) {
        head(out, 0, *self as u64);
    }
}
impl Cbor for bool {
    fn read(r: &mut Reader) -> Read<Self> {
        match r.take(1)?[0] {
            0xf4 => Ok(false),
            0xf5 => Ok(true),
            _ => Err(Malformed),
        }
    }
    fn write(&self, out: &mut Vec<u8>) {
        out.push(0xf4 + *self as u8);
    }
}
impl Cbor for Rc<str> {
    fn read(r: &mut Reader) -> Read<Self> {
        Ok(r.text()?.into())
    }
    fn write(&self, out: &mut Vec<u8>) {
        write_text(out, self);
    }
}
impl Cbor for Rc<[u8]> {
    fn read(r: &mut Reader) -> Read<Self> {
        Ok(r.bytes()?.into())
    }
    fn write(&self, out: &mut Vec<u8>) {
        write_bytes(out, self);
    }
}
impl<const N: usize> Cbor for [u8; N] {
    fn read(r: &mut Reader) -> Read<Self> {
        r.bytes()?.try_into().map_err(|_| Malformed)
    }
    fn write(&self, out: &mut Vec<u8>) {
        write_bytes(out, self);
    }
}
impl<T: Cbor> Cbor for Option<T> {
    fn read(r: &mut Reader) -> Read<Self> {
        r.some().then(|| T::read(r)).transpose()
    }
    fn write(&self, out: &mut Vec<u8>) {
        match self {
            None => out.push(0xf6),
            Some(x) => x.write(out),
        }
    }
}
impl<T: Cbor> Cbor for Vec<T> {
    fn read(r: &mut Reader) -> Read<Self> {
        (0..r.array()?).map(|_| T::read(r)).collect()
    }
    fn write(&self, out: &mut Vec<u8>) {
        write_all(out, self.iter());
    }
}

/// Bytes that are themselves canonical CBOR.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Canonical(Rc<[u8]>);
impl Canonical {
    pub fn new(bytes: Rc<[u8]>) -> Read<Self> {
        whole(&bytes, |r| r.skip(0))?;
        Ok(Self(bytes))
    }
    pub fn shared(&self) -> Rc<[u8]> {
        self.0.clone()
    }
}
impl Deref for Canonical {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.0
    }
}
impl Cbor for Canonical {
    fn read(r: &mut Reader) -> Read<Self> {
        Self::new(r.bytes()?.into())
    }
    fn write(&self, out: &mut Vec<u8>) {
        write_bytes(out, self);
    }
}

/// A record: its fields with their names on the wire, in the order of the canonical form.
#[macro_export]
macro_rules! record {
    ($(#[$doc:meta])* $name:ident { $($(#[$note:meta])* $field:ident: $ty:ty = $key:literal,)* }) => {
        $(#[$doc])*
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $name { $($(#[$note])* pub $field: $ty,)* }
        const _: () = assert!($crate::cbor::sorted(&[$($key),*]));
        impl $crate::cbor::Cbor for $name {
            fn read(r: &mut $crate::cbor::Reader) -> $crate::cbor::Read<Self> {
                r.fields([$($key),*].len() as u64)?;
                Ok(Self { $($field: { r.key($key)?; $crate::cbor::Cbor::read(r)? },)* })
            }
            fn write(&self, out: &mut alloc::vec::Vec<u8>) {
                $crate::cbor::head(out, 5, [$($key),*].len() as u64);
                $($crate::cbor::write_text(out, $key); self.$field.write(out);)*
            }
        }
    };
}
/// One of several records, told apart by `kind`, which is the shortest name in each and so the first.
#[macro_export]
macro_rules! choice {
    ($(#[$doc:meta])* $name:ident { $($(#[$note:meta])* $case:ident = $tag:literal { $($field:ident: $ty:ty = $key:literal),* },)* }) => {
        $(#[$doc])*
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub enum $name { $($(#[$note])* $case { $($field: $ty),* },)* }
        const _: () = { $(assert!($crate::cbor::sorted(&["kind" $(, $key)*]));)* };
        impl $crate::cbor::Cbor for $name {
            fn read(r: &mut $crate::cbor::Reader) -> $crate::cbor::Read<Self> {
                let n = r.map()?;
                r.key("kind")?;
                let (kind, count) = match r.text()? {
                    $($tag => ($tag, ["kind" $(, $key)*].len()),)*
                    _ => return Err($crate::cbor::Malformed),
                };
                if n != count as u64 { return Err($crate::cbor::Malformed); }
                match kind {
                    $($tag => Ok(Self::$case { $($field: { r.key($key)?; $crate::cbor::Cbor::read(r)? }),* }),)*
                    _ => Err($crate::cbor::Malformed),
                }
            }
            fn write(&self, out: &mut alloc::vec::Vec<u8>) {
                match self {
                    $(Self::$case { $($field),* } => {
                        $crate::cbor::head(out, 5, ["kind" $(, $key)*].len() as u64);
                        $crate::cbor::write_text(out, "kind");
                        $crate::cbor::write_text(out, $tag);
                        $($crate::cbor::write_text(out, $key); $field.write(out);)*
                    })*
                }
            }
        }
    };
}
/// One of several names.
#[macro_export]
macro_rules! names {
    ($(#[$doc:meta])* $name:ident { $($(#[$note:meta])* $case:ident = $tag:literal,)* }) => {
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $name { $($(#[$note])* $case,)* }
        impl $crate::cbor::Cbor for $name {
            fn read(r: &mut $crate::cbor::Reader) -> $crate::cbor::Read<Self> {
                match r.text()? { $($tag => Ok(Self::$case),)* _ => Err($crate::cbor::Malformed) }
            }
            fn write(&self, out: &mut alloc::vec::Vec<u8>) {
                $crate::cbor::write_text(out, match self { $(Self::$case => $tag,)* });
            }
        }
    };
}
