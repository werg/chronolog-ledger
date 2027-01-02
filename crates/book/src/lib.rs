//! The money book (Spec 11 §2, Spec 07 §8): balances, supplies, definitions, the marks of what was done,
//! and the interface between rules above (`crates/rules`) and contracts below (`crates/contract`).
//!
//! Ordinary safe Rust with no clock, no randomness and no input but what it is given, so that every replica
//! decides alike.
#![no_std]
#![forbid(unsafe_code)]
#![deny(clippy::cast_possible_truncation, clippy::cast_possible_wrap, clippy::cast_sign_loss, clippy::float_arithmetic)]

extern crate alloc;

pub mod accounts;
pub mod ask;
pub mod cbor;
pub mod deal;
pub mod described;
pub mod genesis;
pub mod gives;
pub mod ids;
pub mod imports;
pub mod maps;
pub mod paths;
pub mod query;
pub mod reader;
pub mod sha256;
pub mod signed;
pub mod state;
pub mod supply;
pub mod topics;
pub mod types;
pub mod u256;
pub mod value;
pub mod work;
