//! What is set aside goes by (Spec 28 §13.8): whether so much of it may be taken or handed back, whether what goes is owed, and what its owner has to get for
//! it. Who spoke and which names fit is for the program to say; how much a period allows is `rights::take`. What is proved about these functions stands in
//! `proof/`.
#![no_std]

/// At least `least` for each begun `per` of what is taken.
pub struct Price { pub least: u128, pub per: u128 }
/// Until `until_ms` others may take, and one of them may hand it back. From then on only its owner takes, and anybody may send it to them.
/// `bound`: before that the owner doesn't take.
pub struct Terms { pub bound: bool, pub from_ms: u64, pub until_ms: Option<u64>, pub price: Option<Price> }
/// Who takes, and what the program saw of them.
pub enum Who {
    /// The owner, who speaks.
    Owner,
    /// Anybody else. `speaks`: a taker speaks, or anybody may. `fits`: it goes where it may. `fixed`: the terms say where that is.
    Other { speaks: bool, fits: bool, fixed: bool },
    /// Whoever sends it back to the owner. `speaks`: one of the takers, who speaks.
    Back { speaks: bool },
}
/// It goes. `owed`: it is the receiver's already, and pays for nothing. `price`: what the owner has to get for it, or nothing.
pub struct Goes { pub owed: bool, pub price: u128 }

/// Whether the time that others have is over.
pub fn over(t: &Terms, now_ms: u64) -> bool {
    match t.until_ms {
        None => false,
        Some(until) => now_ms >= until,
    }
}
/// What `n` costs: every piece that is begun, the whole price. None: more than any amount.
pub fn cost(p: &Price, n: u128) -> Option<u128> {
    if p.per == 0 { return None }
    let pieces = n / p.per + if n % p.per != 0 { 1 } else { 0 };
    pieces.checked_mul(p.least)
}
/// Whether `n` of the `left` may go. Owed is what the terms make so; what reaches the owner is owed in any case, which the program sees to.
pub fn decide(t: &Terms, now_ms: u64, who: Who, left: u128, n: u128) -> Option<Goes> {
    if n == 0 || n > left { return None }
    match who {
        Who::Owner => {
            if t.bound && !over(t, now_ms) { return None }
            Some(Goes { owed: false, price: 0 })
        }
        Who::Other { speaks, fits, fixed } => {
            if !speaks || !fits || now_ms < t.from_ms || over(t, now_ms) { return None }
            let price = match &t.price {
                None => 0,
                Some(p) => match cost(p, n) {
                    None => return None,
                    Some(price) => price,
                },
            };
            Some(Goes { owed: fixed, price })
        }
        Who::Back { speaks } => {
            // A taker's to give before the end, and from then on its owner's, whoever sends it
            if !speaks && !over(t, now_ms) { return None }
            Some(Goes { owed: true, price: 0 })
        }
    }
}
/// Whether an account that begins in the same deal, with `amount` and for `reference`, is what `me` asks `price` for. An id in two halves. The rest of what such an
/// account begins with the program compares word for word.
pub fn pays_for(reference: (u128, u128), me: (u128, u128), amount: u128, price: u128) -> bool {
    reference.0 == me.0 && reference.1 == me.1 && amount == price
}
