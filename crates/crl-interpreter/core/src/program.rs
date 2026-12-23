//! A program: its types, and its body, checked before anything runs.
use crate::cbor::{ensure, place, whole, Malformed, Read, Reader};
use crate::context::{Views, DATUM, REDEEMER, VALUES};
use crate::types::{index, Shape, Ty, Types, Val, MAX_DATUM_BYTES};
use alloc::{vec, vec::Vec};

/// Untaken branches occupy the arena as request bytes and nodes.
const MAX_BYTES: usize = 32768;
const MAX_NODES: usize = 4096;
const MAX_DEPTH: usize = 64;
const MAX_FOLDS: usize = 3;
const MAX_SCRATCH: usize = 1048576;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Op {
    Literal,
    Var,
    Let,
    If,
    MatchOption,
    MatchVariant,
    None,
    Some,
    Record,
    Field,
    Case,
    EmptyVec,
    Len,
    Get,
    Fold,
    Not,
    And,
    Or,
    Equal,
    Less,
    LessOrEqual,
    Add,
    Sub,
    Mul,
    Div,
    MulDiv,
    Widen,
    Sha256,
    Encode,
    Decode,
    HasCap,
    Context,
    Accept,
    Reject,
}
impl Op {
    /// One for each, and more for what takes a machine of 32 bits longer.
    pub(crate) fn cost(self) -> u64 {
        match self {
            Op::Mul => 6,
            Op::Div => 12,
            Op::MulDiv => 16,
            _ => 1,
        }
    }
}
/// What hashing a block of 64 bytes costs.
pub(crate) const SHA_BLOCK: u64 = 24;
/// An expression. Its parts follow it in order, each up to its own end.
pub struct Node {
    pub op: Op,
    /// A literal's place, a variable's index, a field's, a case's or a context value's place, a rejection's
    /// code, or the type to compare, write or read by.
    pub at: u32,
    pub end: u32,
}
pub struct Program<'a> {
    pub(crate) types: Types<'a>,
    pub(crate) nodes: Vec<Node>,
    pub(crate) literals: Vec<Val>,
    /// The types of its context.
    pub(crate) context: [Ty; VALUES],
    pub(crate) max_steps: u64,
}

/// What the check finds out about an expression.
struct Part {
    ty: Ty,
    max_steps: u64,
    scratch: usize,
}
struct Checker<'a> {
    r: Reader<'a>,
    /// The items of the body that are left.
    left: u64,
    folds: usize,
    env: Vec<Ty>,
    outcome: Ty,
    p: Program<'a>,
}
impl<'a> Checker<'a> {
    fn item<T>(&mut self, read: impl FnOnce(&mut Types<'a>, &mut Reader<'a>) -> Read<T>) -> Read<T> {
        self.left = self.left.checked_sub(1).ok_or(Malformed)?;
        read(&mut self.p.types, &mut self.r)
    }
    fn number(&mut self) -> Read<usize> {
        self.item(|_, r| index(r))
    }
    fn ty(&mut self) -> Read<Ty> {
        self.item(|types, r| types.read(r, 0))
    }
    /// Read a whole expression, with the alternatives that will not be taken.
    fn read(&mut self, depth: usize) -> Read<Part> {
        ensure(self.p.nodes.len() < MAX_NODES && depth <= MAX_DEPTH && self.folds <= MAX_FOLDS)?;
        let here = self.p.nodes.len();
        let name = self.item(|_, r| r.text())?;
        self.p.nodes.push(Node { op: Op::Literal, at: 0, end: 0 });
        // What it takes besides its parts, and what every part takes; of alternatives only the largest counts
        let (mut steps, mut scratch) = (1, 32);
        macro_rules! part {
            () => {{
                let part = self.read(depth + 1)?;
                steps += part.max_steps;
                scratch += part.scratch;
                part.ty
            }};
        }
        let mut most = (0, 0);
        macro_rules! alternative {
            () => {{
                let part = self.read(depth + 1)?;
                most = (part.max_steps.max(most.0), part.scratch.max(most.1));
                part.ty
            }};
        }
        let mut at = 0;
        macro_rules! of {
            ($shape:expr) => {
                self.p.types.small($shape)?
            };
        }
        macro_rules! expect {
            ($shape:expr) => {{
                let t = part!();
                let expected = self.p.types.of($shape)?;
                ensure(t == expected)?;
            }};
        }
        let (op, ty) = match name {
            "litBool" | "litU64" | "litU256" | "litBytes32" => {
                let ty = match name {
                    "litBool" => of!(Shape::Bool),
                    "litU64" => of!(Shape::U64),
                    "litU256" => of!(Shape::U256),
                    _ => of!(Shape::Bytes32),
                };
                at = self.p.literals.len();
                let v = self.item(|types, r| types.value(ty, r))?;
                self.p.literals.push(v);
                (Op::Literal, ty)
            }
            "litBytes" => {
                at = self.p.literals.len();
                let b = self.item(|_, r| r.bytes())?;
                let most = self.number()?;
                ensure(b.len() <= most)?;
                self.p.literals.push(Val::bytes(b));
                (Op::Literal, of!(Shape::Bytes(most)))
            }
            "var" => {
                at = self.number()?;
                (Op::Var, *self.env.iter().rev().nth(at).ok_or(Malformed)?)
            }
            "letBind" => {
                let bound = part!();
                ensure(bound != self.outcome)?;
                self.env.push(bound);
                let ty = part!();
                self.env.pop();
                (Op::Let, ty)
            }
            "ite" => {
                expect!(Shape::Bool);
                let ty = alternative!();
                ensure(alternative!() == ty)?;
                (Op::If, ty)
            }
            "matchOption" => {
                let of = part!();
                let Shape::Option(some) = *self.p.types.shape(of) else { return Err(Malformed) };
                let ty = alternative!();
                self.env.push(some);
                ensure(alternative!() == ty)?;
                self.env.pop();
                (Op::MatchOption, ty)
            }
            "matchVariant" => {
                let of = part!();
                let Shape::Variant(cases) = self.p.types.shape(of).clone() else { return Err(Malformed) };
                ensure(self.number()? == cases.len())?;
                let mut ty = None;
                for (_, case) in cases.iter() {
                    self.env.push(*case);
                    let arm = alternative!();
                    self.env.pop();
                    ensure(*ty.get_or_insert(arm) == arm)?;
                }
                (Op::MatchVariant, ty.ok_or(Malformed)?)
            }
            "noneOf" => {
                let some = self.ty()?;
                (Op::None, of!(Shape::Option(some)))
            }
            "someOf" => {
                let some = part!();
                (Op::Some, of!(Shape::Option(some)))
            }
            "mkRecord" => {
                let ty = self.ty()?;
                let Shape::Record(fields) = self.p.types.shape(ty).clone() else { return Err(Malformed) };
                ensure(self.number()? == fields.len())?;
                for (_, field) in fields.iter() {
                    ensure(part!() == *field)?;
                }
                scratch += self.p.types.size(ty);
                at = fields.len();
                (Op::Record, ty)
            }
            "getField" => {
                let of = part!();
                at = self.number()?;
                let Shape::Record(fields) = self.p.types.shape(of) else { return Err(Malformed) };
                (Op::Field, fields.get(at).ok_or(Malformed)?.1)
            }
            "mkVariant" => {
                let ty = self.ty()?;
                at = self.number()?;
                let Shape::Variant(cases) = self.p.types.shape(ty) else { return Err(Malformed) };
                let case = cases.get(at).ok_or(Malformed)?.1;
                ensure(part!() == case)?;
                (Op::Case, ty)
            }
            "emptyVec" => {
                let elem = self.ty()?;
                let most = self.number()?;
                (Op::EmptyVec, of!(Shape::Vec(elem, most)))
            }
            "vecLen" | "vecGet" | "fold" => {
                let of = part!();
                let Shape::Vec(elem, n) = *self.p.types.shape(of) else { return Err(Malformed) };
                match name {
                    "vecLen" => (Op::Len, of!(Shape::U64)),
                    "vecGet" => {
                        expect!(Shape::U64);
                        (Op::Get, of!(Shape::Option(elem)))
                    }
                    _ => {
                        let ty = part!();
                        ensure(ty != self.outcome)?;
                        self.env.extend([ty, elem]);
                        self.folds += 1;
                        let step = self.read(depth + 1)?;
                        self.folds -= 1;
                        self.env.truncate(self.env.len() - 2);
                        ensure(step.ty == ty)?;
                        steps += n as u64 * (2 + step.max_steps);
                        scratch += step.scratch + self.p.types.size(ty);
                        (Op::Fold, ty)
                    }
                }
            }
            "not" => {
                expect!(Shape::Bool);
                (Op::Not, of!(Shape::Bool))
            }
            "widenU64ToU256" => {
                expect!(Shape::U64);
                (Op::Widen, of!(Shape::U256))
            }
            "and" | "or" => {
                expect!(Shape::Bool);
                expect!(Shape::Bool);
                (if name == "and" { Op::And } else { Op::Or }, of!(Shape::Bool))
            }
            "eq" => {
                let ty = part!();
                ensure(part!() == ty && ty != self.outcome)?;
                steps += self.p.types.size(ty) as u64;
                at = ty.place();
                (Op::Equal, of!(Shape::Bool))
            }
            "lt" | "le" | "addChecked" | "subChecked" | "mulChecked" | "divFloor" | "mulDivFloor" => {
                let ty = part!();
                ensure(part!() == ty && matches!(self.p.types.shape(ty), Shape::U64 | Shape::U256))?;
                let op = match name {
                    "lt" => Op::Less,
                    "le" => Op::LessOrEqual,
                    "addChecked" => Op::Add,
                    "subChecked" => Op::Sub,
                    "mulChecked" => Op::Mul,
                    "divFloor" => Op::Div,
                    _ => {
                        ensure(part!() == ty)?;
                        Op::MulDiv
                    }
                };
                steps += op.cost() - 1;
                (op, if matches!(op, Op::Less | Op::LessOrEqual) { of!(Shape::Bool) } else { of!(Shape::Option(ty)) })
            }
            "sha256" => {
                let of = part!();
                steps += match self.p.types.shape(of) {
                    Shape::Bytes32 => SHA_BLOCK,
                    Shape::Bytes(n) => SHA_BLOCK * (n.div_ceil(64) as u64 + 1),
                    _ => return Err(Malformed),
                };
                (Op::Sha256, of!(Shape::Bytes32))
            }
            "encodeCanonical" => {
                let of = part!();
                ensure(of != self.outcome)?;
                let size = self.p.types.size(of);
                ensure(size <= MAX_DATUM_BYTES)?;
                (steps, scratch, at) = (steps + size as u64, scratch + size, of.place());
                (Op::Encode, of!(Shape::Bytes(size)))
            }
            "decodeDatum" => {
                let ty = self.ty()?;
                let size = self.p.types.size(ty);
                ensure(size <= MAX_DATUM_BYTES)?;
                let of = part!();
                let Shape::Bytes(n) = *self.p.types.shape(of) else { return Err(Malformed) };
                (steps, scratch, at) = (steps + 2 * n as u64, scratch + size, ty.place());
                (Op::Decode, of!(Shape::Option(ty)))
            }
            "ctxHasCap" => {
                expect!(Shape::Bytes32);
                expect!(Shape::Bytes(64));
                steps += 256;
                (Op::HasCap, of!(Shape::Bool))
            }
            "accept" => (Op::Accept, self.outcome),
            "reject" => {
                at = self.number()?;
                (Op::Reject, self.outcome)
            }
            _ => {
                at = match name {
                    "ctxTarget" => 0,
                    "ctxRedeemer" => 1,
                    "ctxLogId" => 3,
                    "ctxDomainIdHash" => 4,
                    "ctxTxId" => 5,
                    "ctxPlanId" => 6,
                    "ctxProgramRef" => 7,
                    "ctxAuthorityCutMs" => 8,
                    "ctxEffectiveTimeMs" => 9,
                    "ctxInputs" => 10,
                    "ctxRefInputs" => 11,
                    "ctxOutputs" => 12,
                    "ctxResourceDeltas" => 13,
                    "ctxImports" => 14,
                    "ctxStatements" => 15,
                    "ctxActs" => 16,
                    "ctxAccounts" => 17,
                    "ctxSigners" => 18,
                    _ => return Err(Malformed),
                };
                (Op::Context, self.p.context[at])
            }
        };
        let (max_steps, scratch) = (steps + most.0, scratch + most.1);
        ensure(scratch <= MAX_SCRATCH)?;
        let end = place(self.p.nodes.len());
        self.p.nodes[here] = Node { op, at: place(at), end };
        Ok(Part { ty, max_steps, scratch })
    }
}

impl<'a> Program<'a> {
    /// Read a program and check it whole; malformed if anything in it is wrong, taken or not.
    pub fn read(views: &'a Views, bytes: &'a [u8]) -> Read<Self> {
        ensure(bytes.len() <= MAX_BYTES)?;
        whole(bytes, |r| {
            r.tuple(5)?;
            r.key("chronolog-crl-ast/v2")?;
            ensure(r.uint()? == 1)?;
            let mut types = Types::new(Some(&views.types));
            let datum = types.read(r, 0)?;
            let redeemer = types.read(r, 0)?;
            let outcome = types.of(Shape::Outcome)?;
            let mut context = views.of;
            (context[DATUM], context[REDEEMER]) = (datum, redeemer);
            let p = Program { types, nodes: Vec::new(), literals: Vec::new(), context, max_steps: 0 };
            let left = r.array()?;
            let mut c = Checker { r: r.clone(), left, folds: 0, env: vec![datum, redeemer], outcome, p };
            let root = c.read(1)?;
            ensure(root.ty == outcome && c.left == 0)?;
            *r = c.r;
            Ok(Program { max_steps: root.max_steps, ..c.p })
        })
    }
    /// The value of these bytes, when they are one of the datum's type, and their length.
    pub fn datum(&self, bytes: &[u8]) -> Option<(Val, usize)> {
        self.typed(DATUM, bytes)
    }
    pub fn redeemer(&self, bytes: &[u8]) -> Option<(Val, usize)> {
        self.typed(REDEEMER, bytes)
    }
    fn typed(&self, at: usize, bytes: &[u8]) -> Option<(Val, usize)> {
        ensure(bytes.len() <= MAX_DATUM_BYTES).ok()?;
        Some((whole(bytes, |r| self.types.value(self.context[at], r)).ok()?, bytes.len()))
    }
}
