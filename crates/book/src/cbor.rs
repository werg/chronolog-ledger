//! Canonical ledger CBOR, read straight into the ledger's types.
//!
//! The canonical form leaves no choice: a map's keys are texts, sorted, shorter ones first. So a
//! record is read field by field in that order, and whatever differs from it is malformed.
use crate::described::Shape;
use alloc::{boxed::Box, rc::Rc, vec::Vec};
use core::ops::Deref;

pub use crate::reader::{all_of, ensure, head, place, whole, write_bytes, write_text, write_whole, Malformed, Read, Reader, MAX_DEPTH};

/// One transition, statement, import or piece of evidence.
pub const MAX_PART_BYTES: usize = 1024 * 1024;

/// What is written, for the macros here, which others use too.
pub type Buffer = Vec<u8>;
pub trait Cbor: Sized {
    /// How it is written, for whoever reads it without this program (`described`).
    const SHAPE: Shape;
    /// Where its type stands in the source, for one of a program's own.
    const NAME: &'static str = "";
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
    ensure(bytes.len() <= MAX_PART_BYTES)?;
    decode(bytes)
}
pub const fn sorted(keys: &[&str]) -> bool {
    let mut i = 1;
    while i < keys.len() {
        if !crate::reader::before(keys[i - 1], keys[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub fn write_all<'a, T: Cbor + 'a>(out: &mut Vec<u8>, xs: impl ExactSizeIterator<Item = &'a T>) {
    head(out, 4, xs.len() as u64);
    xs.for_each(|x| x.write(out));
}

/// Of a program that is begun with nothing.
impl Cbor for () {
    const SHAPE: Shape = Shape::Empty;
    fn read(_: &mut Reader) -> Read<Self> {
        Ok(())
    }
    fn write(&self, _: &mut Vec<u8>) {}
}
/// For a description alone: bytes that are no such value, which a program keeps and reads as they are.
pub struct Raw;
impl Cbor for Raw {
    const SHAPE: Shape = Shape::Raw;
    fn read(_: &mut Reader) -> Read<Self> {
        Err(Malformed)
    }
    fn write(&self, _: &mut Vec<u8>) {}
}
impl Cbor for u64 {
    const SHAPE: Shape = Shape::Uint;
    fn read(r: &mut Reader) -> Read<Self> {
        r.uint()
    }
    fn write(&self, out: &mut Vec<u8>) {
        head(out, 0, *self);
    }
}
impl Cbor for u32 {
    const SHAPE: Shape = Shape::Uint;
    fn read(r: &mut Reader) -> Read<Self> {
        r.uint()?.try_into().map_err(|_| Malformed)
    }
    fn write(&self, out: &mut Vec<u8>) {
        head(out, 0, *self as u64);
    }
}
impl Cbor for u16 {
    const SHAPE: Shape = Shape::Uint;
    fn read(r: &mut Reader) -> Read<Self> {
        r.uint()?.try_into().map_err(|_| Malformed)
    }
    fn write(&self, out: &mut Vec<u8>) {
        head(out, 0, *self as u64);
    }
}
impl Cbor for bool {
    const SHAPE: Shape = Shape::Flag;
    fn read(r: &mut Reader) -> Read<Self> {
        r.boolean()
    }
    fn write(&self, out: &mut Vec<u8>) {
        out.push(0xf4 + *self as u8);
    }
}
impl Cbor for Rc<str> {
    const SHAPE: Shape = Shape::Text;
    fn read(r: &mut Reader) -> Read<Self> {
        Ok(r.text()?.into())
    }
    fn write(&self, out: &mut Vec<u8>) {
        write_text(out, self);
    }
}
impl Cbor for Rc<[u8]> {
    const SHAPE: Shape = Shape::Bytes;
    fn read(r: &mut Reader) -> Read<Self> {
        Ok(r.bytes()?.into())
    }
    fn write(&self, out: &mut Vec<u8>) {
        write_bytes(out, self);
    }
}
impl<const N: usize> Cbor for [u8; N] {
    const SHAPE: Shape = Shape::Sized(N);
    fn read(r: &mut Reader) -> Read<Self> {
        r.bytes()?.try_into().map_err(|_| Malformed)
    }
    fn write(&self, out: &mut Vec<u8>) {
        write_bytes(out, self);
    }
}
impl<T: Cbor> Cbor for Option<T> {
    const SHAPE: Shape = Shape::Maybe(&T::SHAPE);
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
    const SHAPE: Shape = Shape::List(&T::SHAPE);
    fn read(r: &mut Reader) -> Read<Self> {
        (0..r.array()?).map(|_| T::read(r)).collect()
    }
    fn write(&self, out: &mut Vec<u8>) {
        write_all(out, self.iter());
    }
}
/// A value inside another of its own type.
impl<T: Cbor> Cbor for Box<T> {
    const SHAPE: Shape = Shape::Again(T::NAME);
    fn read(r: &mut Reader) -> Read<Self> {
        T::read(r).map(Box::new)
    }
    fn write(&self, out: &mut Vec<u8>) {
        (**self).write(out);
    }
}

/// Bytes that are themselves canonical CBOR.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Canonical(Rc<[u8]>);
impl Canonical {
    pub fn new(bytes: Rc<[u8]>) -> Read<Self> {
        whole(&bytes, |r| r.any_canonical().map(|_| ()))?;
        Ok(Self(bytes))
    }
}
impl Deref for Canonical {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.0
    }
}
impl Cbor for Canonical {
    const SHAPE: Shape = Shape::Bytes;
    fn read(r: &mut Reader) -> Read<Self> {
        Self::new(r.bytes()?.into())
    }
    fn write(&self, out: &mut Vec<u8>) {
        write_bytes(out, self);
    }
}

/// A record: its fields with their names on the wire, in the order of the canonical form. What a field is for people may stand after its name, and then in brackets what
/// its value stands for (`unit!`): `until_ms: u64 = "untilMs" as "Ends" (time)`.
#[macro_export]
macro_rules! record {
    ($(#[$doc:meta])* $name:ident { $($(#[$note:meta])* $field:ident: $ty:ty = $key:literal $(as $label:literal)? $(($($unit:tt)+))?,)* }) => {
        $(#[$doc])*
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $name { $($(#[$note])* pub $field: $ty,)* }
        const _: () = assert!($crate::cbor::sorted(&[$($key),*]), "the keys of a record stand in order: shorter ones first, then by their letters");
        impl $crate::cbor::Cbor for $name {
            const NAME: &'static str = concat!(module_path!(), "::", stringify!($name));
            const SHAPE: $crate::described::Shape = $crate::described!($name, $crate::described::Form::Record($crate::fields![$($key $ty, ($($label)?) ($($($unit)+)?);)*]));
            fn read(r: &mut $crate::cbor::Reader) -> $crate::cbor::Read<Self> {
                r.fields([$($key),*].len() as u64)?;
                Ok(Self { $($field: { r.key($key)?; $crate::cbor::Cbor::read(r)? },)* })
            }
            fn write(&self, out: &mut $crate::cbor::Buffer) {
                $crate::cbor::head(out, 5, [$($key),*].len() as u64);
                $($crate::cbor::write_text(out, $key); self.$field.write(out);)*
            }
        }
    };
}
/// One of several records, told apart by `kind`, which is the shortest name in each and so the first.
#[macro_export]
macro_rules! choice {
    ($(#[$doc:meta])* $name:ident { $($(#[$note:meta])* $case:ident = $tag:literal $(as $about:literal)? { $($(#[$said:meta])* $field:ident: $ty:ty = $key:literal $(as $label:literal)? $(($($unit:tt)+))?),* },)* }) => {
        $(#[$doc])*
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub enum $name { $($(#[$note])* $case { $($(#[$said])* $field: $ty),* },)* }
        const _: () = { $(assert!($crate::cbor::sorted(&["kind" $(, $key)*]), "the keys of a case stand in order after `kind`: so each is longer than that, or comes after it in the alphabet");)* };
        impl $crate::cbor::Cbor for $name {
            const NAME: &'static str = concat!(module_path!(), "::", stringify!($name));
            const SHAPE: $crate::described::Shape = $crate::described!($name, $crate::described::Form::Choice(&[$($crate::described::Case {
                tag: $tag, label: concat!($($about)?), fields: $crate::fields![$($key $ty, ($($label)?) ($($($unit)+)?);)*],
            }),*]));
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
            fn write(&self, out: &mut $crate::cbor::Buffer) {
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
    ($(#[$doc:meta])* $name:ident { $($(#[$note:meta])* $case:ident = $tag:literal $(as $about:literal)?,)* }) => {
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $name { $($(#[$note])* $case,)* }
        impl $crate::cbor::Cbor for $name {
            const NAME: &'static str = concat!(module_path!(), "::", stringify!($name));
            const SHAPE: $crate::described::Shape = $crate::described!($name, $crate::described::Form::Names(&[$($crate::described::Case { tag: $tag, label: concat!($($about)?), fields: &[] }),*]));
            fn read(r: &mut $crate::cbor::Reader) -> $crate::cbor::Read<Self> {
                match r.text()? { $($tag => Ok(Self::$case),)* _ => Err($crate::cbor::Malformed) }
            }
            fn write(&self, out: &mut $crate::cbor::Buffer) {
                $crate::cbor::write_text(out, match self { $(Self::$case => $tag,)* });
            }
        }
    };
}
