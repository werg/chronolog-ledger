//! The CRL reference semantics in Rust: a canonical-CBOR request in, a canonical-CBOR response out.
//!
//! Ordinary safe Rust with no target, allocator or host in it, so one source serves every build:
//! `crl-interpreter` wraps it as the pinned float-free wasm module Chronolog runs, and a verifying
//! compiler can take the crate as it is (docs/RATTLE.md).
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod ast;
mod cbor;
mod eval;
mod sha256;
mod u256;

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
