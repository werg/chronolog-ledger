//! CRL requests made up from a number: a program of random types and a random body that nearly always passes
//! the checker, or a given request with one thing in it changed. `conformance/crl-programs.test.ts` puts them
//! to every evaluator.
use ledger::value::V;
use std::collections::BTreeMap;
use Type::*;

struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() >> 11) as usize % n
    }
    fn percent(&mut self, n: usize) -> bool {
        self.below(100) < n
    }
    fn of<T: Copy, const N: usize>(&mut self, all: [T; N]) -> T {
        all[self.below(N)]
    }
    /// Often one at an edge.
    fn number(&mut self) -> u64 {
        match self.below(4) {
            0 => self.below(4) as u64,
            1 => u64::MAX - self.below(2) as u64,
            2 => self.below(70_000) as u64,
            _ => self.next(),
        }
    }
    fn word(&mut self) -> V {
        let mut b = [0; 32];
        match self.below(5) {
            0 => {}
            1 => b = [255; 32],
            2 => b[31] = self.below(4) as u8,
            3 => b[16] = 1,
            _ => b.iter_mut().for_each(|x| *x = self.next() as u8),
        }
        V::bytes(&b)
    }
}

#[derive(Clone, PartialEq)]
enum Type {
    Bool,
    U64,
    U256,
    Bytes32,
    Bytes(usize),
    Option(Box<Type>),
    List(Box<Type>, usize),
    Record(Vec<(String, Type)>),
    Variant(Vec<(String, Type)>),
    Outcome,
}
const NAMES: [&str; 10] = ["a", "b", "aa", "ab", "zz", "B", "_unit", "né", "abcdefghijklmnopqrstuvwxyz", "abcdefghijklmnopqrstuvwxz"];
impl Type {
    fn any(r: &mut Random, depth: usize) -> Type {
        match r.below(if depth == 0 { 5 } else { 9 }) {
            0 => Bool,
            1 => U64,
            2 => U256,
            3 => Bytes32,
            4 => Bytes(r.of([1, 4, 32, 64, 65, 200])),
            5 => Option(Type::any(r, depth - 1).into()),
            6 => List(Type::any(r, depth - 1).into(), 1 + r.below(5)),
            k => {
                let mut fields = BTreeMap::new();
                for _ in 0..1 + r.below(4) {
                    fields.insert(r.of(NAMES).to_string(), Type::any(r, depth - 1));
                }
                // The shorter name first, as the encoding of a map has them
                let mut fields: Vec<_> = fields.into_iter().collect();
                fields.sort_by_key(|(k, _)| (k.len(), k.clone()));
                if k == 7 { Record(fields) } else { Variant(fields) }
            }
        }
    }
    fn wire(&self) -> V {
        let tagged = |tag: &str, more: Vec<(&str, V)>| V::map([("tag", V::text(tag))].into_iter().chain(more).map(|(k, v)| (V::text(k), v)).collect());
        let fields = |all: &[(String, Type)]| V::array(all.iter().map(|(k, t)| V::array(vec![V::text(k), t.wire()])).collect());
        match self {
            Bool => tagged("bool", vec![]),
            U64 => tagged("u64", vec![]),
            U256 => tagged("u256", vec![]),
            Bytes32 => tagged("bytes32", vec![]),
            Bytes(n) => tagged("bytes", vec![("maxLen", V::Uint(*n as u64))]),
            Option(t) => tagged("option", vec![("inner", t.wire())]),
            List(t, n) => tagged("vec", vec![("elem", t.wire()), ("maxLen", V::Uint(*n as u64))]),
            Record(all) => tagged("record", vec![("fields", fields(all))]),
            Variant(all) => tagged("variant", vec![("cases", fields(all))]),
            Outcome => tagged("outcome", vec![]),
        }
    }
    fn value(&self, r: &mut Random) -> V {
        match self {
            Bool => V::Bool(r.percent(50)),
            U64 => V::Uint(r.number()),
            U256 | Bytes32 => r.word(),
            Bytes(n) => V::bytes(&vec![r.next() as u8; r.below(n + 1)]),
            Option(_) if r.percent(30) => V::Null,
            Option(t) => V::array(vec![V::Uint(1), t.value(r)]),
            List(t, n) => V::array((0..r.below(n + 1)).map(|_| t.value(r)).collect()),
            Record(all) => V::map(all.iter().map(|(k, t)| (V::text(k), t.value(r))).collect()),
            Variant(all) => {
                let (k, t) = &all[r.below(all.len())];
                V::array(vec![V::text(k), t.value(r)])
            }
            Outcome => V::Null,
        }
    }
}

/// A body, written as it is made: each operation before its parts.
struct Body<'a> {
    r: &'a mut Random,
    out: Vec<V>,
    bound: Vec<Type>,
    folds: usize,
    left: usize,
}
impl Body<'_> {
    fn op(&mut self, name: &str) {
        self.out.push(V::text(name));
    }
    fn number(&mut self, n: usize) {
        self.out.push(V::Uint(n as u64));
    }
    fn literal(&mut self, name: &str, t: &Type) {
        self.op(name);
        let v = t.value(self.r);
        self.out.push(v);
    }
    /// `of` with one more name bound for each of `types`.
    fn under(&mut self, types: &[&Type], t: &Type, depth: usize) {
        let before = self.bound.len();
        self.bound.extend(types.iter().map(|t| (*t).clone()));
        self.of(t, depth);
        self.bound.truncate(before);
    }
    /// The shortest way to something of a type.
    fn plain(&mut self, t: &Type) {
        match t {
            Bool => self.literal("litBool", t),
            U64 => self.literal("litU64", t),
            U256 => self.literal("litU256", t),
            Bytes32 => self.literal("litBytes32", t),
            Bytes(n) => {
                self.literal("litBytes", t);
                self.number(*n)
            }
            Option(inner) if self.r.percent(40) => {
                self.op("noneOf");
                self.out.push(inner.wire())
            }
            Option(inner) => {
                self.op("someOf");
                self.plain(inner)
            }
            List(inner, n) => {
                self.op("emptyVec");
                self.out.push(inner.wire());
                self.number(*n)
            }
            Record(all) => {
                self.record(t, all.len());
                all.iter().for_each(|(_, t)| self.plain(t))
            }
            Variant(all) => {
                let i = self.r.below(all.len());
                self.op("mkVariant");
                self.out.push(t.wire());
                self.number(i);
                self.plain(&all[i].1)
            }
            Outcome if self.r.percent(60) => self.op("accept"),
            Outcome => {
                self.op("reject");
                let code = self.r.below(3000);
                self.number(code)
            }
        }
    }
    fn record(&mut self, t: &Type, fields: usize) {
        self.op("mkRecord");
        self.out.push(t.wire());
        self.number(fields)
    }
    /// An operation on parts of these types.
    fn on(&mut self, name: &str, parts: &[&Type], depth: usize) {
        self.op(name);
        parts.iter().for_each(|t| self.of(t, depth))
    }
    /// A variable of this type or a field of one, if there is any.
    fn at_hand(&mut self, t: &Type) -> bool {
        let mut found = Vec::new();
        for (i, x) in self.bound.iter().rev().enumerate() {
            if x == t {
                found.push((i, None))
            }
            if let Record(all) = x {
                found.extend(all.iter().enumerate().filter(|(_, (_, f))| f == t).map(|(j, _)| (i, Some(j))))
            }
        }
        if found.is_empty() {
            return false;
        }
        let (i, field) = found[self.r.below(found.len())];
        if field.is_some() {
            self.op("getField")
        }
        self.op("var");
        self.number(i);
        if let Some(j) = field {
            self.number(j)
        }
        true
    }
    fn of(&mut self, t: &Type, depth: usize) {
        if self.r.below(500) == 0 {
            // Now and then of another type, which the checker must find
            let other = Type::any(self.r, 1);
            return self.plain(&other);
        }
        self.left = self.left.saturating_sub(1);
        if self.r.percent(45) && self.at_hand(t) {
            return;
        }
        if depth == 0 || self.left == 0 {
            return self.plain(t);
        }
        let d = depth - 1;
        match self.r.below(14) {
            0 => {
                let x = Type::any(self.r, 2);
                self.on("letBind", &[&x], d);
                self.under(&[&x], t, d)
            }
            1 | 2 => self.on("ite", &[&Bool, t, t], d),
            3 => {
                let x = Type::any(self.r, 1);
                self.on("matchOption", &[&Option(x.clone().into()), t], d);
                self.under(&[&x], t, d)
            }
            4 => {
                let (x, all) = loop {
                    if let Variant(all) = Type::any(self.r, 2) {
                        break (Variant(all.clone()), all);
                    }
                };
                self.on("matchVariant", &[&x], d);
                self.number(all.len());
                all.iter().for_each(|(_, x)| self.under(&[x], t, d))
            }
            5 | 6 if *t != Outcome && self.folds < 3 => {
                let x = Type::any(self.r, 1);
                let n = 1 + self.r.below(4);
                self.on("fold", &[&List(x.clone().into(), n), t], d);
                self.folds += 1;
                self.under(&[t, &x], t, d);
                self.folds -= 1
            }
            _ => self.own(t, d),
        }
    }
    /// By an operation that only gives this type.
    fn own(&mut self, t: &Type, d: usize) {
        match t {
            Bool => match self.r.below(8) {
                0 => self.on("not", &[&Bool], d),
                1 => self.on("and", &[&Bool, &Bool], d),
                2 => self.on("or", &[&Bool, &Bool], d),
                3 => {
                    let x = Type::any(self.r, 2);
                    self.on("eq", &[&x, &x], d)
                }
                4 => {
                    // Both sides the same
                    let x = Type::any(self.r, 2);
                    self.op("eq");
                    let start = self.out.len();
                    self.of(&x, d);
                    self.out.extend_from_within(start..)
                }
                5 => self.on("ctxHasCap", &[&Bytes32, &Bytes(64)], d),
                k => {
                    let x = if self.r.percent(50) { U64 } else { U256 };
                    self.on(if k == 6 { "lt" } else { "le" }, &[&x, &x], d)
                }
            },
            U64 => match self.r.below(3) {
                0 => {
                    let x = List(Type::any(self.r, 1).into(), 1 + self.r.below(5));
                    self.on("vecLen", &[&x], d)
                }
                1 => self.op("ctxEffectiveTimeMs"),
                _ => self.op("ctxAuthorityCutMs"),
            },
            U256 => self.on("widenU64ToU256", &[&U64], d),
            Bytes32 => match self.r.below(6) {
                0 => self.op("ctxLogId"),
                1 => self.op("ctxTxId"),
                2 => self.op("ctxPlanId"),
                3 => self.on("sha256", &[&Bytes32], d),
                _ => {
                    let n = self.r.of([1, 64, 65, 200]);
                    self.on("sha256", &[&Bytes(n)], d)
                }
            },
            Option(x) if matches!(**x, U64 | U256) && self.r.percent(80) => match self.r.below(5) {
                4 => self.on("mulDivFloor", &[x, x, x], d),
                k => self.on(["addChecked", "subChecked", "mulChecked", "divFloor"][k], &[x, x], d),
            },
            Option(x) => match self.r.below(4) {
                0 => {
                    let list = List(x.clone(), 1 + self.r.below(5));
                    self.on("vecGet", &[&list, &U64], d)
                }
                1 => {
                    self.op("decodeDatum");
                    self.out.push(x.wire());
                    if self.r.percent(40) {
                        let n = self.r.of([1, 64, 200]);
                        return self.of(&Bytes(n), d);
                    }
                    // What decodes, but for a bit now and then
                    let mut b = x.value(self.r).encode();
                    if self.r.percent(30) {
                        flip(self.r, &mut b)
                    }
                    self.op("litBytes");
                    self.out.push(V::bytes(&b));
                    self.number(1 + b.len())
                }
                _ => self.on("someOf", &[x], d),
            },
            Record(all) => {
                self.record(t, all.len());
                all.iter().for_each(|(_, t)| self.of(t, d))
            }
            _ => self.plain(t),
        }
    }
}

fn flip(r: &mut Random, b: &mut [u8]) {
    let i = r.below(b.len());
    b[i] ^= 1 << r.below(8)
}
/// `v` with one thing in it changed.
fn changed(r: &mut Random, v: &V) -> V {
    match v {
        V::Array(all) if !all.is_empty() => {
            let (mut all, i, j) = (all.to_vec(), r.below(all.len()), r.below(all.len()));
            match r.below(40) {
                0 => drop(all.remove(i)),
                1 => all.insert(i, all[i].clone()),
                2 => all.swap(i, j),
                3 => all[i] = all[j].clone(),
                _ => all[i] = changed(r, &all[i]),
            }
            V::array(all)
        }
        V::Map(all) if !all.is_empty() => {
            let (mut all, i) = (all.to_vec(), r.below(all.len()));
            match r.below(40) {
                0 => drop(all.remove(i)),
                1 => all[i].0 = V::text("tag"),
                _ => all[i].1 = changed(r, &all[i].1),
            }
            V::Map(all.into())
        }
        V::Uint(n) => V::Uint(match r.below(5) {
            0 => n.wrapping_add(1),
            1 => n.wrapping_sub(1),
            2 => 0,
            3 => 1 << 32,
            _ => r.number(),
        }),
        V::Bool(b) => V::Bool(!b),
        V::Bytes(b) => {
            let mut b = b.to_vec();
            match r.below(5) {
                0 => b.push(0),
                1 => drop(b.pop()),
                _ if b.is_empty() => b.push(1),
                _ => flip(r, &mut b),
            }
            V::bytes(&b)
        }
        V::Text(_) => V::text(r.of(["accept", "litBool", "not", "var", "ite", "eq", "u64", "bool", "bytes32", "u256", "", "sha256", "lt", "ctxInputs", "ctxTarget", "fold", "vecLen"])),
        _ => V::Uint(0),
    }
}

/// The request that `seed` makes: a program of its own on the context of `base`, or `base` with a change.
pub fn request(seed: u64, base: &[u8]) -> std::option::Option<Vec<u8>> {
    let r = &mut Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    for _ in 0..4 {
        r.next();
    }
    let all = V::decode(base).ok()?;
    let with = |parts: &[(&str, V)]| {
        let new = |k: &V| parts.iter().find(|(name, _)| k.string() == Ok(*name)).map(|(_, v)| v.clone());
        Some(V::map(all.fields().ok()?.iter().map(|(k, v)| (k.clone(), new(k).unwrap_or(v.clone()))).collect()).encode())
    };
    match r.below(20) {
        0 => {
            let mut b = base.to_vec();
            flip(r, &mut b);
            return Some(b);
        }
        1..=4 => {
            let part = r.of(["program", "program", "program", "context", "redeemer", "fuelLimit"]);
            return with(&[(part, changed(r, all.field(part).ok()?))]);
        }
        _ => {}
    }
    let (datum, redeemer, depth) = (Type::any(r, 2), Type::any(r, 2), 2 + r.below(5));
    let mut body = Body { r, out: Vec::new(), bound: vec![datum.clone(), redeemer.clone()], folds: 0, left: 400 };
    body.of(&Outcome, depth);
    let program = V::array(vec![V::text("chronolog-crl-ast/v2"), V::Uint(1), datum.wire(), redeemer.wire(), V::array(body.out)]);
    let mut context = all.field("context").ok()?.items().ok()?.to_vec();
    let given = redeemer.value(r);
    (context[1], context[2]) = (given.clone(), datum.value(r));
    let limit = if r.percent(70) { 1 << 40 } else { r.below(200) as u64 };
    with(&[("program", program), ("context", V::array(context)), ("redeemer", V::bytes(&given.encode())), ("fuelLimit", V::Uint(limit))])
}
