//! CRL, the language of the ledger's predicates: programs are read, checked and run.
//!
//! Ordinary safe Rust with no target, allocator or host in it, so one source serves every build: the
//! ledger's rules (`crates/ledger`) call it, `crl-interpreter` wraps it as the pinned float-free wasm module
//! Chronolog runs, and a verifying compiler can take the crate as it is (docs/RATTLE.md).
#![no_std]
#![forbid(unsafe_code)]
// The same on a machine of 32 bits as on one of 64: no number is cut short without a word (`scripts/check-all.mjs`)
#![deny(clippy::cast_possible_truncation, clippy::cast_possible_wrap, clippy::cast_sign_loss, clippy::float_arithmetic)]

extern crate alloc;

pub mod cbor;
pub mod context;
mod eval;
mod program;
pub mod sha256;
mod types;
pub mod u256;

use alloc::{format, vec::Vec};
use cbor::{head, whole, write_text, Read, Reader};
pub use context::{Context, Views};
pub use eval::{run, Verdict};
pub use program::Program;
pub use types::{Val, MAX_DATUM_BYTES};

const INVALID: &str = "cbor:invalid";
const MISMATCH: &str = "type:mismatch";

/// Whether these bytes are a program: its types and every branch of its body, apart from any context.
pub fn is_program(views: &Views, bytes: &[u8]) -> bool {
    Program::read(views, bytes).is_ok()
}

fn invoke(input: &[u8]) -> Result<(Verdict, u64), &'static str> {
    let [context, program, redeemer, limit] = whole(input, request).map_err(|_| INVALID)?.ok_or(MISMATCH)?;
    let views = Views::default();
    let program = Program::read(&views, program).map_err(|_| MISMATCH)?;
    let context = whole(context, |r| Context::read(&program, context.len(), r)).map_err(|_| MISMATCH)?;
    let redeemer = whole(redeemer, Reader::bytes).map_err(|_| MISMATCH)?;
    if redeemer.len() > MAX_DATUM_BYTES || whole(redeemer, Reader::any).is_err() {
        return Err(INVALID);
    }
    let same = program.redeemer(redeemer).is_some_and(|(v, _)| v == *context.redeemer());
    let limit = whole(limit, Reader::uint).map_err(|_| MISMATCH)?;
    if !same {
        return Err(MISMATCH);
    }
    run(&program, &context, limit).ok_or(MISMATCH)
}
/// The parts of an `eval_crl` request; none if it is some other value.
fn request<'a>(r: &mut Reader<'a>) -> Read<Option<[&'a [u8]; 4]>> {
    const KEYS: [&str; 4] = ["context", "program", "redeemer", "fuelLimit"];
    let all = r.any()?;
    let parts = whole(all, |r| {
        r.fields(4)?;
        let mut parts = [&[][..]; 4];
        for (part, key) in parts.iter_mut().zip(KEYS) {
            r.key(key)?;
            *part = r.any()?;
        }
        Ok(parts)
    });
    Ok(parts.ok())
}

/// Answer an `eval_crl` request; `None` is a request the host never placed, refused as malformed.
pub fn respond(input: Option<&[u8]>) -> Vec<u8> {
    let outcome = input.ok_or(INVALID).and_then(invoke);
    let used = outcome.as_ref().map_or(0, |(_, used)| *used);
    let code = match outcome {
        Ok((Verdict::Accept, _)) => None,
        Ok((Verdict::Reject(n), _)) => Some(format!("predicate:rejected({n})")),
        Ok((Verdict::OutOfFuel, _)) => Some("fuel:exhausted".into()),
        Err(code) => Some(code.into()),
    };
    let mut out = Vec::new();
    head(&mut out, 5, 4);
    write_text(&mut out, "ok");
    out.push(0xf4 + code.is_none() as u8);
    write_text(&mut out, "code");
    match &code {
        Some(code) => write_text(&mut out, code),
        None => out.push(0xf6),
    }
    write_text(&mut out, "result");
    if code.is_none() {
        head(&mut out, 5, 1);
        write_text(&mut out, "tag");
        write_text(&mut out, "accept");
    } else {
        out.push(0xf6);
    }
    write_text(&mut out, "fuelUsed");
    head(&mut out, 0, used);
    out
}
