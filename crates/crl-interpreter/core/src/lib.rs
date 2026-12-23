//! The CRL reference semantics in Rust: a canonical-CBOR request in, a canonical-CBOR response out.
//!
//! Ordinary safe Rust with no target, allocator or host in it, so one source serves every build:
//! `crl-interpreter` wraps it as the pinned float-free wasm module Chronolog runs, and a verifying
//! compiler can take the crate as it is (docs/RATTLE.md).
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod ast;
pub mod cbor;
mod eval;
pub mod sha256;
pub mod u256;

use alloc::{string::String, vec, vec::Vec};
use cbor::V;

const INVALID: &str = "cbor:invalid";
const TYPE: &str = "type:mismatch";
type Result<T> = core::result::Result<T, &'static str>;
fn ensure(condition: bool) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(TYPE)
    }
}

fn invoke(input: &[u8], used: &mut u64) -> Result<V> {
    let req = cbor::decode(input)?;
    ensure(req.fields()?.len() == 4)?;
    let ctx = req.field("context")?;
    let program = ast::check_program(req.field("program")?, ctx)?;
    let redeemer = req.field("redeemer")?.raw()?;
    if redeemer.len() > 4096 {
        return Err(INVALID);
    }
    let values = ctx.items()?;
    ensure(cbor::decode(redeemer)? == values[1])?;
    eval::evaluate(&program, values, req.field("fuelLimit")?.num()?, used)
}

fn rejection(mut n: u64) -> V {
    let mut s = String::from("predicate:rejected(");
    let mut digits = [0; 10];
    let mut i = digits.len();
    loop {
        i -= 1;
        digits[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    for d in &digits[i..] {
        s.push(*d as char);
    }
    s.push(')');
    V::text(&s)
}

/// Whether a decoded program is one: its types and every branch of its body, apart from any context.
pub fn is_program(program: &V) -> bool {
    ast::parse(program).is_ok()
}
/// Whether canonical bytes are a value of the program's datum type, or of its redeemer type.
pub fn fits_datum(program: &V, value: &[u8]) -> Option<V> {
    typed(program, 2, value)
}
pub fn fits_redeemer(program: &V, value: &[u8]) -> Option<V> {
    typed(program, 3, value)
}
fn typed(program: &V, at: usize, value: &[u8]) -> Option<V> {
    let ty = ast::Ty::read(program.items().ok()?.get(at)?).ok()?;
    let v = (value.len() <= 4096).then(|| cbor::decode(value).ok())??;
    ty.validate(&v).ok()?;
    Some(v)
}
pub enum Verdict {
    Accept,
    Reject(u64),
    OutOfFuel,
}
/// Run a program on the values of a context (`encodeTransitionContext`); none if either is malformed.
pub fn run(program: &V, context: &V, limit: u64) -> Option<(Verdict, u64)> {
    let mut used = 0;
    let checked = ast::check_program(program, context).ok()?;
    match eval::evaluate(&checked, context.items().ok()?, limit, &mut used) {
        Ok(V::Null) => Some((Verdict::Accept, used)),
        Ok(V::Uint(code)) => Some((Verdict::Reject(code), used)),
        Err("fuel:exhausted") => Some((Verdict::OutOfFuel, used)),
        _ => None,
    }
}

/// Answer an `eval_crl` request; `None` is a request the host never placed, refused as malformed.
pub fn respond(input: Option<&[u8]>) -> Vec<u8> {
    let mut used = 0;
    let outcome = match input {
        None => Err(INVALID),
        Some(bytes) => invoke(bytes, &mut used),
    };
    let (result, code) = match outcome {
        Ok(V::Null) => (V::map(vec![(V::text("tag"), V::text("accept"))]), V::Null),
        Ok(V::Uint(n)) => (V::Null, rejection(n)),
        Ok(_) => (V::Null, V::text(TYPE)),
        Err(code) => (V::Null, V::text(code)),
    };
    V::map(vec![
        (V::text("ok"), V::Bool(code == V::Null)),
        (V::text("result"), result),
        (V::text("code"), code),
        (V::text("fuelUsed"), V::Uint(used)),
    ])
    .encode()
}
