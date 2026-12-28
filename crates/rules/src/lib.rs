//! Layer-1 ledger rules (Spec 11 §2): framing (`Payload`, `Below`, `Own`, `Sealed`), freezing (`frozen/<id>`),
//! and `admit` / `settle` around the money book (`crates/book`).
//!
//! Rules never touch money-book topics (`book/*`) and can only refuse or write `frozen/<id>` (`rules_only_refuse`).
#![no_std]
#![forbid(unsafe_code)]
#![deny(clippy::cast_possible_truncation, clippy::cast_possible_wrap, clippy::cast_sign_loss, clippy::float_arithmetic)]

extern crate alloc;

pub use book;

pub mod config;
pub mod freezing;
pub mod kernel;
pub mod query;
pub mod types;
pub mod work;
