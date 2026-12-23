// Canonical Ledger CBOR. Shared subtrees make de Bruijn lookups and fold
// accumulator replacement independent of the size of the referenced value.
use crate::{Result, INVALID, TYPE};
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
    pub fn map(mut xs: Vec<(V, V)>) -> Self {
        // Only used to construct schema records (unique text keys).
        xs.sort_unstable_by_key(|(k, _)| k.encode());
        Self::Map(xs.into())
    }
    pub fn field(&self, name: &str) -> Result<&V> {
        self.fields()?
            .iter()
            .find_map(|(k, v)| match k {
                V::Text(s) if &**s == name => Some(v),
                _ => None,
            })
            .ok_or(TYPE)
    }
    pub fn fields(&self) -> Result<&[(V, V)]> {
        if let V::Map(xs) = self {
            Ok(xs)
        } else {
            Err(TYPE)
        }
    }
    pub fn items(&self) -> Result<&[V]> {
        if let V::Array(xs) = self {
            Ok(xs)
        } else {
            Err(TYPE)
        }
    }
    pub fn string(&self) -> Result<&str> {
        if let V::Text(s) = self {
            Ok(s)
        } else {
            Err(TYPE)
        }
    }
    pub fn raw(&self) -> Result<&[u8]> {
        if let V::Bytes(s) = self {
            Ok(s)
        } else {
            Err(TYPE)
        }
    }
    pub fn num(&self) -> Result<u64> {
        if let V::Uint(n) = self {
            Ok(*n)
        } else {
            Err(TYPE)
        }
    }
    /// A number in a program: at most 2^32 - 1, however wide the machine's own numbers are.
    pub fn index(&self) -> Result<usize> {
        Ok(u32::try_from(self.num()?).map_err(|_| TYPE)? as usize)
    }
    pub fn boolean(&self) -> Result<bool> {
        if let V::Bool(b) = self {
            Ok(*b)
        } else {
            Err(TYPE)
        }
    }
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.write(&mut out);
        out
    }
    fn write(&self, out: &mut Vec<u8>) {
        match self {
            V::Uint(n) => head(out, 0, *n),
            V::Bytes(b) => {
                head(out, 2, b.len() as u64);
                out.extend_from_slice(b);
            }
            V::Text(s) => {
                head(out, 3, s.len() as u64);
                out.extend_from_slice(s.as_bytes());
            }
            V::Bool(b) => out.push(0xf4 + *b as u8),
            V::Null => out.push(0xf6),
            V::Array(xs) => {
                head(out, 4, xs.len() as u64);
                for x in xs.iter() {
                    x.write(out);
                }
            }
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

fn additional(n: u64) -> u8 {
    match n {
        0..=23 => n as u8,
        24..=255 => 24,
        256..=65535 => 25,
        65536..=0xffff_ffff => 26,
        _ => 27,
    }
}
fn head(out: &mut Vec<u8>, major: u8, n: u64) {
    let a = additional(n);
    out.push(major << 5 | a);
    if a >= 24 {
        out.extend_from_slice(&n.to_be_bytes()[8 - (1 << (a - 24))..]);
    }
}

fn take<'a>(input: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (a, b) = input.split_at_checked(n).ok_or(INVALID)?;
    *input = b;
    Ok(a)
}

fn parse(input: &mut &[u8], depth: u8) -> Result<V> {
    if depth > 32 {
        return Err(INVALID);
    }
    let h = take(input, 1)?[0];
    let (major, a) = (h >> 5, h & 31);
    if major == 7 {
        return match a {
            20 | 21 => Ok(V::Bool(a == 21)),
            22 => Ok(V::Null),
            _ => Err(INVALID),
        };
    }
    let n = match a {
        0..=23 => a as u64,
        24..=27 => {
            let mut n = 0u64;
            for b in take(input, 1 << (a - 24))? {
                n = (n << 8) | *b as u64;
            }
            if additional(n) != a {
                return Err(INVALID);
            }
            n
        }
        _ => return Err(INVALID),
    };
    if major == 0 {
        return Ok(V::Uint(n));
    }
    if n > input.len() as u64 {
        return Err(INVALID);
    }
    let len = n as usize;
    match major {
        2 => Ok(V::bytes(take(input, len)?)),
        3 => Ok(V::text(
            core::str::from_utf8(take(input, len)?).map_err(|_| INVALID)?,
        )),
        4 => {
            let mut xs = Vec::new();
            for _ in 0..len {
                xs.push(parse(input, depth + 1)?);
            }
            Ok(V::array(xs))
        }
        5 => {
            let mut xs = Vec::new();
            let mut prev = None;
            for _ in 0..len {
                let start = *input;
                let k = parse(input, depth + 1)?;
                let V::Text(_) = k else { return Err(INVALID) };
                let key = &start[..start.len() - input.len()];
                if prev.is_some_and(|p: &[u8]| p >= key) {
                    return Err(INVALID);
                }
                prev = Some(key);
                xs.push((k, parse(input, depth + 1)?));
            }
            Ok(V::Map(xs.into()))
        }
        _ => Err(INVALID),
    }
}
pub fn decode(mut input: &[u8]) -> Result<V> {
    if input.len() > 16 * 1024 * 1024 {
        return Err(INVALID);
    }
    let v = parse(&mut input, 0)?;
    if !input.is_empty() {
        return Err(INVALID);
    }
    Ok(v)
}
