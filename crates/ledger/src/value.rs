//! Any canonical value, for the few places that make or change one without a type for it.
use crate::cbor::{decode, encode, ensure, head, write_all, write_bytes, write_text, Cbor, Malformed, Read, Reader, MAX_DEPTH};
use alloc::{rc::Rc, vec::Vec};

#[derive(Clone, PartialEq, Eq)]
pub enum V {
    Uint(u64),
    Bytes(Rc<[u8]>),
    Text(Rc<str>),
    Bool(bool),
    Null,
    Array(Rc<[V]>),
    Map(Rc<[(V, V)]>),
}
impl V {
    pub fn text(s: &str) -> Self {
        Self::Text(s.into())
    }
    pub fn bytes(b: &[u8]) -> Self {
        Self::Bytes(b.into())
    }
    pub fn array(xs: Vec<V>) -> Self {
        Self::Array(xs.into())
    }
    /// A map with these texts as its keys, in whatever order.
    pub fn map(mut xs: Vec<(V, V)>) -> Self {
        xs.sort_unstable_by_key(|(k, _)| encode(k));
        Self::Map(xs.into())
    }
    pub fn field(&self, name: &str) -> Read<&V> {
        self.fields()?.iter().find(|(k, _)| matches!(k, V::Text(s) if &**s == name)).map(|(_, v)| v).ok_or(Malformed)
    }
    pub fn fields(&self) -> Read<&[(V, V)]> {
        match self {
            V::Map(xs) => Ok(xs),
            _ => Err(Malformed),
        }
    }
    pub fn items(&self) -> Read<&[V]> {
        match self {
            V::Array(xs) => Ok(xs),
            _ => Err(Malformed),
        }
    }
    pub fn raw(&self) -> Read<&[u8]> {
        match self {
            V::Bytes(b) => Ok(b),
            _ => Err(Malformed),
        }
    }
    pub fn string(&self) -> Read<&str> {
        match self {
            V::Text(s) => Ok(s),
            _ => Err(Malformed),
        }
    }
    pub fn num(&self) -> Read<u64> {
        match self {
            V::Uint(n) => Ok(*n),
            _ => Err(Malformed),
        }
    }
    pub fn boolean(&self) -> Read<bool> {
        match self {
            V::Bool(b) => Ok(*b),
            _ => Err(Malformed),
        }
    }
    pub fn encode(&self) -> Vec<u8> {
        encode(self)
    }
    pub fn decode(bytes: &[u8]) -> Read<Self> {
        decode(bytes)
    }
    fn at(r: &mut Reader, depth: usize) -> Read<Self> {
        ensure(depth <= MAX_DEPTH)?;
        Ok(match r.kind() {
            Some(0) => V::Uint(r.uint()?),
            Some(2) => V::bytes(r.bytes()?),
            Some(3) => V::text(r.text()?),
            Some(4) => V::array((0..r.array()?).map(|_| Self::at(r, depth + 1)).collect::<Read<_>>()?),
            // Its keys are in order, as `any` has found before
            Some(5) => V::Map((0..r.map()?).map(|_| Ok((V::text(r.text()?), Self::at(r, depth + 1)?))).collect::<Read<_>>()?),
            _ if r.some() => V::Bool(r.boolean()?),
            _ => V::Null,
        })
    }
}
impl Cbor for V {
    fn read(r: &mut Reader) -> Read<Self> {
        r.clone().any()?;
        Self::at(r, 0)
    }
    fn write(&self, out: &mut Vec<u8>) {
        match self {
            V::Uint(n) => head(out, 0, *n),
            V::Bytes(b) => write_bytes(out, b),
            V::Text(s) => write_text(out, s),
            V::Bool(b) => b.write(out),
            V::Null => out.push(0xf6),
            V::Array(xs) => write_all(out, xs.iter()),
            V::Map(xs) => {
                head(out, 5, xs.len() as u64);
                for (k, v) in xs.iter() {
                    k.write(out);
                    v.write(out);
                }
            }
        }
    }
}
