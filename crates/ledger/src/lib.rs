//! The ledger's rules: what one transition does to the ledger's tables, or why it is refused.
//!
//! Ordinary safe Rust with no clock, no randomness and no input but what it is given, so that every replica
//! decides alike, natively or as a WASM module. The Lean model (`formal/lean`) is what it must agree with
//! (`conformance/rust-parity.test.ts`).
#![no_std]
#![forbid(unsafe_code)]
// The same on a machine of 32 bits as on one of 64: no number is cut short without a word (`scripts/check-all.mjs`)
#![deny(clippy::cast_possible_truncation, clippy::cast_possible_wrap, clippy::cast_sign_loss, clippy::float_arithmetic)]

extern crate alloc;

pub mod accounts;
pub mod admission;
pub mod ask;
pub mod cbor;
pub mod entry;
pub mod fees;
pub mod findings;
pub mod freezing;
pub mod genesis;
pub mod held;
pub mod ids;
pub mod imports;
pub mod judge;
pub mod kernel;
pub mod messages;
pub mod program;
pub mod query;
pub mod reader;
pub mod rows;
pub mod sha256;
pub mod size;
pub mod state;
pub mod supply;
pub mod topics;
pub mod tree;
pub mod types;
pub mod u256;
pub mod value;
pub mod work;
