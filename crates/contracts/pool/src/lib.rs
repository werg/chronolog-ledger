//! The base of a market: a pool of two assets with shares. Somebody's own terms propose a trade, and nothing is known of them. It passes only if one share isn't
//! worth less afterwards.
#![no_std]
extern crate alloc;
use alloc::vec::Vec;

/// How much the pool has of each asset, and how many shares are out.
pub struct Pool { pub has: Vec<u64>, pub shares: u64 }
/// Anybody's terms: what somebody gets of each asset who brings so much of each.
pub trait Terms { fn answer(&self, pool: &Pool, puts: &Vec<u64>) -> Option<Vec<u64>>; }

/// No share is worth less: what the two amounts make when multiplied is no less. The shares stay as they are.
fn fair(a: &[u64], b: &[u64]) -> bool {
    a.len() == 2 && b.len() == 2 && a[0] as u128 * a[1] as u128 <= b[0] as u128 * b[1] as u128
}
fn after(has: &[u64], puts: &[u64], gets: &[u64]) -> Option<Vec<u64>> {
    if puts.len() != has.len() || gets.len() != has.len() { return None }
    let (mut out, mut i) = (Vec::new(), 0);
    while i < has.len() {
        let (more, less) = (has[i] as u128 + puts[i] as u128, gets[i] as u128);
        if less > more || more - less > u64::MAX as u128 { return None }
        out.push((more - less) as u64); i += 1
    }
    Some(out)
}
/// Its first owner brings both, and has a share for each of the first.
pub fn open(puts: Vec<u64>) -> Option<Pool> {
    if puts.len() == 0 || puts[0] == 0 { return None }
    let shares = puts[0];
    Some(Pool { has: puts, shares })
}
/// Somebody brings `puts`, and gets what the terms say.
pub fn trade<T: Terms>(terms: &T, pool: Pool, puts: &Vec<u64>) -> Option<(Pool, Vec<u64>)> {
    match terms.answer(&pool, puts) {
        None => None,
        Some(gets) => match after(&pool.has, puts, &gets) {
            None => None,
            Some(has) => if fair(&pool.has, &has) { Some((Pool { has, shares: pool.shares }, gets)) } else { None }
        }
    }
}
/// The way out. No terms are asked. The part of everything, rounded down.
pub fn leave(pool: Pool, m: u64) -> Option<(Pool, Vec<u64>)> {
    if m > pool.shares || pool.shares == 0 { return None }
    let (mut left, mut out, mut i) = (Vec::new(), Vec::new(), 0);
    while i < pool.has.len() {
        let part = (m as u128 * pool.has[i] as u128 / pool.shares as u128) as u64;
        left.push(pool.has[i] - part); out.push(part); i += 1
    }
    Some((Pool { has: left, shares: pool.shares - m }, out))
}
