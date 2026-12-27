//! Canonical CBOR maps with texts as keys, field by field, as Chronolog's runner and a batch program write to each other (its docs/BATCH_PROGRAMS.md). A field that
//! does not apply is left out, and one that nobody knows is refused, so no message has a part that one side reads and the other does not.
use crate::cbor::{all_of, ensure, head, write_bytes, write_text, Cbor, Malformed, Read, Reader};
use alloc::vec::Vec;

/// The most a message may have. Its parts have limits of their own.
const MAX_MESSAGE: usize = 64 << 20;

/// One map of a message, field by field, whichever are there.
pub struct Fields<'a>(Vec<(&'a str, &'a [u8])>);
impl<'a> Fields<'a> {
    fn read(r: &mut Reader<'a>) -> Read<Self> {
        let mut all: Vec<(&str, &[u8])> = Vec::new();
        for _ in 0..r.map()? {
            let name = r.text()?;
            ensure(all.last().is_none_or(|(last, _)| crate::reader::before(last, name)))?;
            all.push((name, r.any()?));
        }
        Ok(Self(all))
    }
    pub fn open(message: &'a [u8]) -> Read<Self> {
        ensure(message.len() <= MAX_MESSAGE)?;
        all_of(message, Self::read)
    }
    pub fn has(&self, name: &str) -> bool {
        self.0.iter().any(|(n, _)| *n == name)
    }
    /// The bytes of a field's value.
    pub fn raw(&mut self, name: &str) -> Option<&'a [u8]> {
        let at = self.0.iter().position(|(n, _)| *n == name)?;
        Some(self.0.remove(at).1)
    }
    fn by<T>(&mut self, name: &str, read: impl FnOnce(&mut Reader<'a>) -> Read<T>) -> Read<Option<T>> {
        self.raw(name).map(|raw| all_of(raw, read)).transpose()
    }
    pub fn some<T: Cbor>(&mut self, name: &str) -> Read<Option<T>> {
        self.by(name, |r| T::read(r))
    }
    pub fn get<T: Cbor>(&mut self, name: &str) -> Read<T> {
        self.some(name)?.ok_or(Malformed)
    }
    pub fn text(&mut self, name: &str) -> Read<&'a str> {
        self.by(name, |r| r.text())?.ok_or(Malformed)
    }
    pub fn maybe_bytes(&mut self, name: &str) -> Read<Option<&'a [u8]>> {
        self.by(name, |r| r.bytes())
    }
    pub fn bytes(&mut self, name: &str) -> Read<&'a [u8]> {
        self.maybe_bytes(name)?.ok_or(Malformed)
    }
    /// A list that is left out when nothing is in it.
    pub fn list<T>(&mut self, name: &str, mut read: impl FnMut(&mut Reader<'a>) -> Read<T>) -> Read<Vec<T>> {
        Ok(self.by(name, |r| (0..r.array()?).map(|_| read(r)).collect())?.unwrap_or_default())
    }
    pub fn maps<T>(&mut self, name: &str, mut read: impl FnMut(&mut Self) -> Read<T>) -> Read<Vec<T>> {
        self.list(name, |r| Self::read(r)?.whole(&mut read))
    }
    pub fn map<T>(&mut self, name: &str, read: impl FnOnce(&mut Self) -> Read<T>) -> Read<T> {
        self.by(name, Self::read)?.ok_or(Malformed)?.whole(read)
    }
    fn whole<T>(mut self, read: impl FnOnce(&mut Self) -> Read<T>) -> Read<T> {
        let x = read(&mut self)?;
        self.end()?;
        Ok(x)
    }
    pub fn end(self) -> Read<()> {
        ensure(self.0.is_empty())
    }
}

/// A map that is written: its fields in any order, each with its value in CBOR.
pub struct Map(Vec<(&'static str, Vec<u8>)>);
impl Map {
    pub fn new() -> Self {
        Self(Vec::new())
    }
    pub fn of(kind: &'static str) -> Self {
        Self::new().text("kind", kind)
    }
    pub fn put(mut self, name: &'static str, write: impl FnOnce(&mut Vec<u8>)) -> Self {
        let mut out = Vec::new();
        write(&mut out);
        self.0.push((name, out));
        self
    }
    pub fn text(self, name: &'static str, text: &str) -> Self {
        self.put(name, |out| write_text(out, text))
    }
    pub fn bytes(self, name: &'static str, bytes: &[u8]) -> Self {
        self.put(name, |out| write_bytes(out, bytes))
    }
    pub fn number(self, name: &'static str, n: u64) -> Self {
        self.put(name, |out| n.write(out))
    }
    pub fn value(self, name: &'static str, x: &impl Cbor) -> Self {
        self.put(name, |out| x.write(out))
    }
    pub fn maybe(self, name: &'static str, bytes: Option<&[u8]>) -> Self {
        match bytes {
            Some(bytes) => self.bytes(name, bytes),
            None => self,
        }
    }
    pub fn list<T>(self, name: &'static str, all: &[T], write: impl Fn(&T, &mut Vec<u8>)) -> Self {
        self.put(name, |out| {
            head(out, 4, all.len() as u64);
            all.iter().for_each(|x| write(x, out));
        })
    }
    /// Left out when nothing is in it.
    pub fn some<T>(self, name: &'static str, all: &[T], write: impl Fn(&T, &mut Vec<u8>)) -> Self {
        if all.is_empty() { self } else { self.list(name, all, write) }
    }
    pub fn write(mut self, out: &mut Vec<u8>) {
        self.0.sort_by_key(|(name, _)| (name.len(), *name));
        head(out, 5, self.0.len() as u64);
        for (name, value) in self.0 {
            write_text(out, name);
            out.extend(value);
        }
    }
    pub fn encode(self) -> Vec<u8> {
        let mut out = Vec::new();
        self.write(&mut out);
        out
    }
}
impl Default for Map {
    fn default() -> Self {
        Self::new()
    }
}
