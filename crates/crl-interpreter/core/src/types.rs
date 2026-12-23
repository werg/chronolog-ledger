//! The types a program works with, and the values of each.
use crate::cbor::{ensure, head, head_size, write_bytes, write_text, Malformed, Read, Reader};
use crate::u256::Word;
use alloc::{collections::BTreeMap, rc::Rc, vec, vec::Vec};

const MAX_DEPTH: u8 = 8;
/// What a value of a type a program names may take, written.
const MAX_SIZE: usize = 16384;
/// A redeemer, a datum, and what `encodeCanonical` makes.
pub const MAX_DATUM_BYTES: usize = 4096;

/// A type, by its place among those in use: a type has one place, so two are the same when their places are.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Ty(u32);
impl Ty {
    pub(crate) fn at(place: u32) -> Self {
        Self(place)
    }
    pub fn place(self) -> usize {
        self.0 as usize
    }
}
/// Fields of a record or cases of a variant, in the order of their names' bytes.
pub type Fields<'a> = Rc<[(&'a str, Ty)]>;
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Shape<'a> {
    Bool,
    U64,
    U256,
    Bytes32,
    /// Of a predicate itself; no value has it.
    Outcome,
    Bytes(usize),
    Option(Ty),
    Vec(Ty, usize),
    Record(Fields<'a>),
    Variant(Fields<'a>),
}
struct Known<'a> {
    shape: Shape<'a>,
    depth: u8,
    /// The most a value takes, written.
    size: usize,
    /// A record's fields as they are written: shorter names first.
    order: Rc<[u8]>,
}

/// A value of some type, which does not say which.
#[derive(Clone, PartialEq, Eq)]
pub enum Val {
    None,
    Bool(bool),
    Num(u64),
    /// A `U256` or a `Bytes32`.
    Word(Rc<Word>),
    Bytes(Rc<[u8]>),
    Some(Rc<Val>),
    /// A vector's elements, or a record's fields in the order of its type.
    List(Rc<[Val]>),
    /// A variant's case, by its place.
    Case(u32, Rc<Val>),
}
impl Val {
    pub fn word(w: Word) -> Self {
        Self::Word(w.into())
    }
    pub fn some(x: Option<Val>) -> Self {
        x.map_or(Self::None, |x| Self::Some(x.into()))
    }
    pub fn list(xs: Vec<Val>) -> Self {
        Self::List(xs.into())
    }
    pub fn bytes(b: &[u8]) -> Self {
        Self::Bytes(b.into())
    }
    /// A record without anything to say.
    pub fn unit() -> Self {
        Self::list(vec![Self::Bool(true)])
    }
}

/// Every type in use: those of a transition's context, which are always there, and a program's own.
pub struct Types<'a> {
    context: Option<&'a Types<'a>>,
    own: Vec<Known<'a>>,
    places: BTreeMap<Shape<'a>, Ty>,
}
impl<'a> Types<'a> {
    pub fn new(context: Option<&'a Types<'a>>) -> Self {
        Self { context, own: Vec::new(), places: BTreeMap::new() }
    }
    fn before(&self) -> usize {
        self.context.map_or(0, |c| c.own.len())
    }
    fn known(&self, t: Ty) -> &Known<'a> {
        let at = t.0 as usize;
        match self.context {
            Some(c) if at < c.own.len() => &c.own[at],
            c => &self.own[at - c.map_or(0, |c| c.own.len())],
        }
    }
    pub fn shape(&self, t: Ty) -> &Shape<'a> {
        &self.known(t).shape
    }
    pub fn size(&self, t: Ty) -> usize {
        self.known(t).size
    }

    /// The type of this shape, if there is one.
    pub fn of(&mut self, shape: Shape<'a>) -> Read<Ty> {
        if let Some(t) = self.context.and_then(|c| c.places.get(&shape)).or_else(|| self.places.get(&shape)) {
            return Ok(*t);
        }
        let (mut depth, mut order) = (0, Vec::new());
        let mut part = |t: Ty| {
            let part = self.known(t);
            depth = depth.max(part.depth + 1);
            ensure(depth <= MAX_DEPTH && part.shape != Shape::Outcome)?;
            Ok(part.size)
        };
        let size = match &shape {
            Shape::Bool => 1,
            Shape::U64 => 9,
            Shape::Bytes32 | Shape::U256 => 34,
            Shape::Outcome => 0,
            Shape::Bytes(n) => {
                ensure((1..=4096).contains(n))?;
                5 + n
            }
            Shape::Option(t) => 3 + part(*t)?,
            Shape::Vec(t, n) => {
                ensure((1..=256).contains(n))?;
                5 + n * part(*t)?
            }
            Shape::Record(fs) | Shape::Variant(fs) => {
                ensure((1..=32).contains(&fs.len()) && fs.windows(2).all(|w| w[0].0 < w[1].0))?;
                let record = matches!(shape, Shape::Record(_));
                let mut size = 0;
                for (name, t) in fs.iter() {
                    let part = 5 + name.len() + part(*t)?;
                    size = if record { size + part } else { size.max(part) };
                }
                if record {
                    order = (0..fs.len() as u8).collect();
                    // The names are in order already, so only their lengths can change it
                    order.sort_by_key(|i| fs[*i as usize].0.len());
                }
                5 + size
            }
        };
        let t = Ty((self.before() + self.own.len()) as u32);
        self.places.insert(shape.clone(), t);
        self.own.push(Known { shape, depth, size, order: order.into() });
        Ok(t)
    }
    /// A type a program may name: its values are not too large.
    pub fn small(&mut self, shape: Shape<'a>) -> Read<Ty> {
        let t = self.of(shape)?;
        ensure(self.size(t) <= MAX_SIZE)?;
        Ok(t)
    }
    pub fn read(&mut self, r: &mut Reader<'a>, depth: u8) -> Read<Ty> {
        ensure(depth <= MAX_DEPTH)?;
        let n = r.map()?;
        r.key("tag")?;
        let (shape, count) = match r.text()? {
            "bool" => (Shape::Bool, 1),
            "u64" => (Shape::U64, 1),
            "u256" => (Shape::U256, 1),
            "bytes32" => (Shape::Bytes32, 1),
            "bytes" => {
                r.key("maxLen")?;
                (Shape::Bytes(index(r)?), 2)
            }
            "option" => {
                r.key("inner")?;
                (Shape::Option(self.read(r, depth + 1)?), 2)
            }
            "vec" => {
                r.key("elem")?;
                let elem = self.read(r, depth + 1)?;
                r.key("maxLen")?;
                (Shape::Vec(elem, index(r)?), 3)
            }
            tag @ ("record" | "variant") => {
                let record = tag == "record";
                r.key(if record { "fields" } else { "cases" })?;
                let count = r.array()?;
                ensure(count <= 32)?;
                let mut fs = Vec::with_capacity(count as usize);
                for _ in 0..count {
                    r.tuple(2)?;
                    fs.push((r.text()?, self.read(r, depth + 1)?));
                }
                (if record { Shape::Record(fs.into()) } else { Shape::Variant(fs.into()) }, 2)
            }
            _ => return Err(Malformed),
        };
        ensure(n == count)?;
        self.small(shape)
    }

    /// How many bytes a value of a type takes, written; none if it is no value of that type.
    pub fn written(&self, t: Ty, v: &Val) -> Option<usize> {
        let known = self.known(t);
        Some(match (&known.shape, v) {
            (Shape::Bool, Val::Bool(_)) | (Shape::Option(_), Val::None) => 1,
            (Shape::U64, Val::Num(n)) => head_size(*n),
            (Shape::U256 | Shape::Bytes32, Val::Word(_)) => 34,
            (Shape::Bytes(most), Val::Bytes(b)) if b.len() <= *most => head_size(b.len() as u64) + b.len(),
            (Shape::Option(t), Val::Some(x)) => 2 + self.written(*t, x)?,
            (Shape::Vec(t, most), Val::List(xs)) if xs.len() <= *most => {
                let mut size = head_size(xs.len() as u64);
                for x in xs.iter() {
                    size += self.written(*t, x)?;
                }
                size
            }
            (Shape::Record(fs), Val::List(xs)) if xs.len() == fs.len() => {
                let mut size = head_size(xs.len() as u64);
                for ((name, t), x) in fs.iter().zip(xs.iter()) {
                    size += head_size(name.len() as u64) + name.len() + self.written(*t, x)?;
                }
                size
            }
            (Shape::Variant(cs), Val::Case(i, x)) => {
                let (name, t) = cs.get(*i as usize)?;
                1 + head_size(name.len() as u64) + name.len() + self.written(*t, x)?
            }
            _ => return None,
        })
    }
    /// Write a value of a type; nothing where it is none.
    pub fn write(&self, t: Ty, v: &Val, out: &mut Vec<u8>) {
        let known = self.known(t);
        match (&known.shape, v) {
            (_, Val::None) => out.push(0xf6),
            (_, Val::Bool(b)) => out.push(0xf4 + *b as u8),
            (_, Val::Num(n)) => head(out, 0, *n),
            (_, Val::Word(w)) => write_bytes(out, &w[..]),
            (_, Val::Bytes(b)) => write_bytes(out, b),
            (Shape::Option(t), Val::Some(x)) => {
                out.extend_from_slice(&[0x82, 1]);
                self.write(*t, x, out);
            }
            (Shape::Vec(t, _), Val::List(xs)) => {
                head(out, 4, xs.len() as u64);
                xs.iter().for_each(|x| self.write(*t, x, out));
            }
            (Shape::Record(fs), Val::List(xs)) => {
                head(out, 5, xs.len() as u64);
                for i in known.order.iter().map(|i| *i as usize) {
                    write_text(out, fs[i].0);
                    self.write(fs[i].1, &xs[i], out);
                }
            }
            (Shape::Variant(cs), Val::Case(i, x)) => {
                let (name, t) = cs[*i as usize];
                head(out, 4, 2);
                write_text(out, name);
                self.write(t, x, out);
            }
            _ => {}
        }
    }
    /// Read a value of a type.
    pub fn value(&self, t: Ty, r: &mut Reader) -> Read<Val> {
        let known = self.known(t);
        Ok(match &known.shape {
            Shape::Bool => Val::Bool(r.boolean()?),
            Shape::U64 => Val::Num(r.uint()?),
            Shape::U256 | Shape::Bytes32 => Val::word(r.bytes()?.try_into().map_err(|_| Malformed)?),
            Shape::Outcome => return Err(Malformed),
            Shape::Bytes(most) => {
                let b = r.bytes()?;
                ensure(b.len() <= *most)?;
                Val::bytes(b)
            }
            Shape::Option(t) => {
                if r.some() {
                    r.tuple(2)?;
                    ensure(r.uint()? == 1)?;
                    Val::Some(self.value(*t, r)?.into())
                } else {
                    Val::None
                }
            }
            Shape::Vec(t, most) => {
                let n = r.array()?;
                ensure(n <= *most as u64)?;
                (0..n).map(|_| self.value(*t, r)).collect::<Read<Vec<_>>>().map(Val::list)?
            }
            Shape::Record(fs) => {
                r.fields(fs.len() as u64)?;
                let mut xs = vec![Val::None; fs.len()];
                for i in known.order.iter().map(|i| *i as usize) {
                    r.key(fs[i].0)?;
                    xs[i] = self.value(fs[i].1, r)?;
                }
                Val::list(xs)
            }
            Shape::Variant(cs) => {
                r.tuple(2)?;
                let name = r.text()?;
                let i = cs.binary_search_by(|c| c.0.cmp(name)).map_err(|_| Malformed)?;
                Val::Case(i as u32, self.value(cs[i].1, r)?.into())
            }
        })
    }
}
/// A number in a program: at most 2^32 - 1, however wide the machine's own numbers are.
pub fn index(r: &mut Reader) -> Read<usize> {
    Ok(u32::try_from(r.uint()?).map_err(|_| Malformed)? as usize)
}
