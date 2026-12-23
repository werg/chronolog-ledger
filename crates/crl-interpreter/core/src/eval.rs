//! Running a checked program. Every step counts, and a comparison, a hash or an encoding counts more by its
//! length: `CrlEval.lean` says how much, and proves that it is never more than the check foretold.
use crate::cbor::whole;
use crate::context::Context;
use crate::program::{Node, Op, Program, SHA_BLOCK};
use crate::types::{Ty, Val};
use crate::{sha256, u256};
use alloc::{rc::Rc, vec, vec::Vec};

/// Why there is no value.
enum Stop {
    OutOfFuel,
    /// The context is not one of the program's, or a checked program is not what the check promised.
    Mismatch,
}
type Value = Result<Val, Stop>;
pub enum Verdict {
    Accept,
    Reject(u64),
    OutOfFuel,
}

struct Machine<'a> {
    p: &'a Program<'a>,
    context: &'a Context,
    env: Vec<Val>,
    left: u64,
}
macro_rules! take {
    ($value:expr, $kind:path) => {
        match $value {
            $kind(x) => x,
            _ => return Err(Stop::Mismatch),
        }
    };
}
impl Machine<'_> {
    fn charge(&mut self, n: u64) -> Result<(), Stop> {
        match self.left.checked_sub(n) {
            Some(left) => {
                self.left = left;
                Ok(())
            }
            None => {
                self.left = 0;
                Err(Stop::OutOfFuel)
            }
        }
    }
    fn node(&self, at: usize) -> Result<&Node, Stop> {
        self.p.nodes.get(at).ok_or(Stop::Mismatch)
    }
    /// Where the next part begins.
    fn after(&self, at: usize) -> Result<usize, Stop> {
        Ok(self.node(at)?.end as usize)
    }
    fn within(&mut self, at: usize, bound: Val) -> Value {
        self.env.push(bound);
        let value = self.run(at);
        self.env.pop();
        value
    }
    fn written(&self, ty: u32, v: &Val) -> Result<u64, Stop> {
        Ok(self.p.types.written(Ty::at(ty), v).ok_or(Stop::Mismatch)? as u64)
    }
    fn run(&mut self, here: usize) -> Value {
        let &Node { op, at, .. } = self.node(here)?;
        let first = here + 1;
        self.charge(op.cost())?;
        Ok(match op {
            Op::Literal => self.p.literals.get(at as usize).ok_or(Stop::Mismatch)?.clone(),
            Op::Var => self.env.iter().nth_back(at as usize).ok_or(Stop::Mismatch)?.clone(),
            Op::Context => self.context.values.get(at as usize).ok_or(Stop::Mismatch)?.clone(),
            Op::Let => {
                let bound = self.run(first)?;
                self.within(self.after(first)?, bound)?
            }
            Op::If => {
                let so = take!(self.run(first)?, Val::Bool);
                let then = self.after(first)?;
                self.run(if so { then } else { self.after(then)? })?
            }
            Op::MatchOption => {
                let x = self.run(first)?;
                let none = self.after(first)?;
                match x {
                    Val::None => self.run(none)?,
                    x => self.within(self.after(none)?, take!(x, Val::Some).as_ref().clone())?,
                }
            }
            Op::MatchVariant => {
                let Val::Case(case, x) = self.run(first)? else { return Err(Stop::Mismatch) };
                let mut arm = self.after(first)?;
                for _ in 0..case {
                    arm = self.after(arm)?;
                }
                self.within(arm, x.as_ref().clone())?
            }
            Op::None => Val::None,
            Op::Some => Val::Some(self.run(first)?.into()),
            Op::Record => {
                let mut fields = Vec::with_capacity(at as usize);
                let mut next = first;
                for _ in 0..at {
                    fields.push(self.run(next)?);
                    next = self.after(next)?;
                }
                Val::list(fields)
            }
            Op::Field => take!(self.run(first)?, Val::List).get(at as usize).ok_or(Stop::Mismatch)?.clone(),
            Op::Case => Val::Case(at, self.run(first)?.into()),
            Op::EmptyVec => Val::list(Vec::new()),
            Op::Len => Val::Num(take!(self.run(first)?, Val::List).len() as u64),
            Op::Get => {
                let xs = take!(self.run(first)?, Val::List);
                let i = take!(self.run(self.after(first)?)?, Val::Num);
                Val::some(usize::try_from(i).ok().and_then(|i| xs.get(i)).cloned())
            }
            Op::Fold => {
                let xs = take!(self.run(first)?, Val::List);
                let from = self.after(first)?;
                let step = self.after(from)?;
                let mut folded = self.run(from)?;
                for x in xs.iter() {
                    self.charge(2)?;
                    self.env.push(folded);
                    folded = self.within(step, x.clone())?;
                    self.env.pop();
                }
                folded
            }
            Op::Not => Val::Bool(!take!(self.run(first)?, Val::Bool)),
            Op::And | Op::Or => {
                let a = take!(self.run(first)?, Val::Bool);
                if (op == Op::And) == a {
                    self.run(self.after(first)?)?
                } else {
                    Val::Bool(a)
                }
            }
            Op::Equal => {
                let a = self.run(first)?;
                let b = self.run(self.after(first)?)?;
                self.charge(self.written(at, &a)?.max(self.written(at, &b)?))?;
                Val::Bool(a == b)
            }
            Op::Widen => Val::word(u256::widen(take!(self.run(first)?, Val::Num))),
            Op::Less | Op::LessOrEqual | Op::Add | Op::Sub | Op::Mul | Op::Div | Op::MulDiv => {
                let a = self.run(first)?;
                let second = self.after(first)?;
                let b = self.run(second)?;
                let by = if op == Op::MulDiv { Some(self.run(self.after(second)?)?) } else { None };
                arithmetic(op, &a, &b, by.as_ref()).ok_or(Stop::Mismatch)?
            }
            Op::Sha256 => {
                let x = self.run(first)?;
                let (bytes, blocks): (&[u8], _) = match &x {
                    Val::Word(w) => (&w[..], 1),
                    Val::Bytes(b) => (b, b.len().div_ceil(64) + 1),
                    _ => return Err(Stop::Mismatch),
                };
                self.charge(SHA_BLOCK * blocks as u64)?;
                Val::word(sha256::hash(bytes))
            }
            Op::Encode => {
                let x = self.run(first)?;
                let size = self.written(at, &x)?;
                self.charge(size)?;
                let mut out = Vec::with_capacity(usize::try_from(size).unwrap_or(0));
                self.p.types.write(Ty::at(at), &x, &mut out);
                Val::Bytes(out.into())
            }
            Op::Decode => {
                let bytes = take!(self.run(first)?, Val::Bytes);
                self.charge(2 * bytes.len() as u64)?;
                Val::some(whole(&bytes, |r| self.p.types.value(Ty::at(at), r)).ok())
            }
            Op::HasCap => {
                let who = take!(self.run(first)?, Val::Word);
                let role: Rc<[u8]> = take!(self.run(self.after(first)?)?, Val::Bytes);
                let roles = &self.context.roles;
                self.charge(roles.len() as u64)?;
                Val::Bool(roles.iter().any(|(x, r)| *x == *who && *r == role))
            }
            // Only a predicate as a whole has an outcome, so these reach the end
            Op::Accept => Val::None,
            Op::Reject => Val::Num(at as u64),
        })
    }
}

fn arithmetic(op: Op, a: &Val, b: &Val, by: Option<&Val>) -> Option<Val> {
    Some(match (a, b) {
        (Val::Num(a), Val::Num(b)) => {
            let n = match op {
                Op::Less => return Some(Val::Bool(a < b)),
                Op::LessOrEqual => return Some(Val::Bool(a <= b)),
                Op::Add => a.checked_add(*b),
                Op::Sub => a.checked_sub(*b),
                Op::Mul => a.checked_mul(*b),
                Op::Div => a.checked_div(*b),
                _ => {
                    let Some(Val::Num(by)) = by else { return None };
                    (*a as u128 * *b as u128).checked_div(*by as u128).and_then(|n| u64::try_from(n).ok())
                }
            };
            Val::some(n.map(Val::Num))
        }
        (Val::Word(a), Val::Word(b)) => {
            let n = match op {
                Op::Less => return Some(Val::Bool(a < b)),
                Op::LessOrEqual => return Some(Val::Bool(a <= b)),
                Op::Add => u256::add(a, b),
                Op::Sub => u256::sub(a, b),
                Op::Mul => u256::mul(a, b),
                Op::Div => u256::div(a, b),
                _ => {
                    let Some(Val::Word(by)) = by else { return None };
                    u256::mul_div(a, b, by)
                }
            };
            Val::some(n.map(Val::word))
        }
        _ => return None,
    })
}

/// Run a program, and count its steps up to `limit`. None if the context is not one of the program's.
pub fn run(p: &Program, context: &Context, limit: u64) -> Option<(Verdict, u64)> {
    let env = vec![context.values[crate::context::DATUM].clone(), context.values[crate::context::REDEEMER].clone()];
    let mut m = Machine { p, context, env, left: limit };
    let verdict = match m.run(0) {
        Ok(Val::None) => Verdict::Accept,
        Ok(Val::Num(code)) => Verdict::Reject(code),
        Err(Stop::OutOfFuel) => Verdict::OutOfFuel,
        _ => return None,
    };
    let used = limit - m.left;
    (used <= p.max_steps || matches!(verdict, Verdict::OutOfFuel)).then_some((verdict, used))
}
