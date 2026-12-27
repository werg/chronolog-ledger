//! The money book (Spec 07 §8): balances, laid rows, supplies, definitions, the marks of what was done, and the words between a deal and the contracts in it.
//!
//! It knows nothing of the rules around it (`crates/ledger`), and contracts written in Rust rest on it alone. Ordinary safe Rust with no clock, no randomness and no
//! input but what it is given, so that every replica decides alike.
#![no_std]
#![forbid(unsafe_code)]
// The same on a machine of 32 bits as on one of 64: no number is cut short without a word
#![deny(clippy::cast_possible_truncation, clippy::cast_possible_wrap, clippy::cast_sign_loss, clippy::float_arithmetic)]

extern crate alloc;

pub mod accounts;
pub mod ask;
pub mod cbor;
pub mod deal;
pub mod finding;
pub mod ids;
pub mod imports;
pub mod maps;
pub mod reader;
pub mod rows;
pub mod sha256;
pub mod signed;
pub mod state;
pub mod supply;
pub mod topics;
pub mod types;
pub mod u256;
pub mod value;
