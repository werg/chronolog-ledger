use crate::{
    ast::{Node, Ty},
    cbor::{decode, V},
    sha256, u256, Result, TYPE,
};
use alloc::{vec, vec::Vec};

fn some(v: V) -> V {
    V::array(vec![V::Uint(1), v])
}

fn word(v: &V) -> Result<u256::Word> {
    match v {
        V::Uint(n) => Ok(u256::widen(*n)),
        _ => v.raw()?.try_into().map_err(|_| TYPE),
    }
}

fn arithmetic(op: &str, x: V, y: V, denom: Option<V>) -> Result<V> {
    let (a, b) = (word(&x)?, word(&y)?);
    let z = match op {
        "lt" => return Ok(V::Bool(a < b)),
        "le" => return Ok(V::Bool(a <= b)),
        "addChecked" => u256::add(a, b),
        "subChecked" => u256::sub(a, b),
        "mulChecked" => {
            let p = u256::product(a, b);
            if p[..32] != [0; 32] {
                None
            } else {
                Some(p[32..].try_into().map_err(|_| TYPE)?)
            }
        }
        "divFloor" => u256::divide(&a, b),
        "mulDivFloor" => u256::divide(&u256::product(a, b), word(&denom.ok_or(TYPE)?)?),
        _ => return Err(TYPE),
    };
    let Some(n) = z else { return Ok(V::Null) };
    if matches!(x, V::Uint(_)) {
        if n[..24] != [0; 24] {
            return Ok(V::Null);
        }
        return Ok(some(V::Uint(u64::from_be_bytes(
            n[24..].try_into().map_err(|_| TYPE)?,
        ))));
    }
    Ok(some(V::bytes(&n)))
}

struct Machine<'a> {
    ctx: &'a [V],
    env: Vec<V>,
    remaining: u64,
}

impl Machine<'_> {
    fn charge(&mut self, n: u64) -> Result<()> {
        if self.remaining < n {
            self.remaining = 0;
            return Err("fuel:exhausted");
        }
        self.remaining -= n;
        Ok(())
    }
    fn bound(&mut self, node: &Node, binding: V) -> Result<V> {
        self.env.push(binding);
        let value = self.run(node);
        self.env.pop();
        value
    }
    fn run(&mut self, node: &Node) -> Result<V> {
        let op = node.op;
        let args = &node.args;
        self.charge(if op == "mulDivFloor" { 4 } else { 1 })?;
        match op {
            "litBool" | "litU64" | "litU256" | "litBytes" | "litBytes32" => {
                Ok(node.literal.clone())
            }
            "var" => self.env.iter().rev().nth(node.index).cloned().ok_or(TYPE),
            "letBind" => {
                let x = self.run(&args[0])?;
                self.bound(&args[1], x)
            }
            "ite" => {
                let b = self.run(&args[0])?.boolean()?;
                self.run(&args[if b { 1 } else { 2 }])
            }
            "matchOption" => match self.run(&args[0])? {
                V::Null => self.run(&args[1]),
                x => self.bound(&args[2], x.items()?[1].clone()),
            },
            "matchVariant" => {
                let x = self.run(&args[0])?;
                let [tag, payload] = x.items()? else {
                    return Err(TYPE);
                };
                let k = tag.string()?;
                let i = args[0]
                    .ty
                    .fields()?
                    .iter()
                    .position(|f| f.0 == k)
                    .ok_or(TYPE)?;
                self.bound(&args[i + 1], payload.clone())
            }
            "noneOf" => Ok(V::Null),
            "someOf" => Ok(some(self.run(&args[0])?)),
            "mkRecord" => {
                let mut fields = Vec::new();
                for ((name, _), arg) in node.ty.fields()?.iter().zip(args) {
                    fields.push((V::text(name), self.run(arg)?));
                }
                Ok(V::map(fields))
            }
            "getField" => {
                let key = args[0].ty.fields()?[node.index].0;
                Ok(self.run(&args[0])?.field(key)?.clone())
            }
            "mkVariant" => {
                let key = node.ty.fields()?[node.index].0;
                Ok(V::array(vec![V::text(key), self.run(&args[0])?]))
            }
            "emptyVec" => Ok(V::array(Vec::new())),
            "vecLen" => Ok(V::Uint(self.run(&args[0])?.items()?.len() as u64)),
            "vecGet" => {
                let xs = self.run(&args[0])?;
                let i = self.run(&args[1])?.num()?;
                let items = xs.items()?;
                Ok(if i < items.len() as u64 {
                    some(items[i as usize].clone())
                } else {
                    V::Null
                })
            }
            "fold" => {
                let xs = self.run(&args[0])?;
                let mut acc = self.run(&args[1])?;
                for item in xs.items()? {
                    self.charge(2)?;
                    self.env.push(acc);
                    acc = self.bound(&args[2], item.clone())?;
                    self.env.pop();
                }
                Ok(acc)
            }
            "not" => Ok(V::Bool(!self.run(&args[0])?.boolean()?)),
            "and" | "or" => {
                let a = self.run(&args[0])?.boolean()?;
                if (op == "and") == a {
                    self.run(&args[1])
                } else {
                    Ok(V::Bool(a))
                }
            }
            "eq" => {
                let a = self.run(&args[0])?.encode();
                let b = self.run(&args[1])?.encode();
                self.charge(a.len().max(b.len()) as u64)?;
                Ok(V::Bool(a == b))
            }
            "widenU64ToU256" => Ok(V::bytes(&word(&self.run(&args[0])?)?)),
            "lt" | "le" | "addChecked" | "subChecked" | "mulChecked" | "divFloor"
            | "mulDivFloor" => {
                let a = self.run(&args[0])?;
                let b = self.run(&args[1])?;
                let d = if args.len() == 3 {
                    Some(self.run(&args[2])?)
                } else {
                    None
                };
                arithmetic(op, a, b, d)
            }
            "sha256" => {
                let x = self.run(&args[0])?;
                let bytes = x.raw()?;
                let blocks = if args[0].ty == Ty::Bytes32 {
                    1
                } else {
                    bytes.len().div_ceil(64) + 1
                };
                self.charge(16 * blocks as u64)?;
                Ok(V::bytes(&sha256::hash(bytes)))
            }
            "encodeCanonical" => {
                let bytes = self.run(&args[0])?.encode();
                self.charge(bytes.len() as u64)?;
                Ok(V::bytes(&bytes))
            }
            "decodeDatum" => {
                let x = self.run(&args[0])?;
                self.charge(2 * x.raw()?.len() as u64)?;
                let Ty::Option(t) = &node.ty else {
                    return Err(TYPE);
                };
                Ok(match decode(x.raw()?) {
                    Ok(v) if t.validate(&v).is_ok() => some(v),
                    _ => V::Null,
                })
            }
            "ctxHasCap" => {
                let id = self.run(&args[0])?;
                let tag = self.run(&args[1])?;
                let caps = self.ctx[18].items()?;
                self.charge(caps.len() as u64)?;
                let pair = V::array(vec![id, tag]);
                Ok(V::Bool(caps.contains(&pair)))
            }
            // Only a checked Outcome node can reach the top-level return.
            "accept" => Ok(V::Null),
            "reject" => Ok(V::Uint(node.index as u64)),
            _ => Ok(self.ctx[node.index].clone()),
        }
    }
}

pub fn evaluate(root: &Node, ctx: &[V], limit: u64, used: &mut u64) -> Result<V> {
    let mut m = Machine {
        ctx,
        env: vec![ctx[2].clone(), ctx[1].clone()],
        remaining: limit,
    };
    let value = m.run(root);
    *used = limit - m.remaining;
    if *used > root.max_steps {
        return Err(TYPE);
    }
    value
}
