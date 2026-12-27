//! Whose turn it is among those who offered to do something, and who loses their bond (Spec 26 §4). Whoever offers most is first. Of two that offer the same it is the one who was
//! there earlier. What is proved about it stands in `proof/`.
#![no_std]

/// What somebody offered. Until it is opened nobody knows how much it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Offer {
    pub amount: u128,
    pub bond: u128,
    pub opened: bool,
}

/// It was opened, and isn't less than what was asked for.
pub fn stands(offer: &Offer, least: u128) -> bool {
    offer.opened && offer.amount >= least
}
/// Whether the offer at `a` has its turn before the one at `b`.
fn before(offers: &[Offer], a: usize, b: usize) -> bool {
    if offers[a].amount == offers[b].amount {
        a < b
    } else {
        offers[a].amount > offers[b].amount
    }
}
/// How many turns there are before that of the offer at `i`.
pub fn place(offers: &[Offer], i: usize, least: u128) -> usize {
    let mut n = 0;
    let mut k = 0;
    while k < offers.len() {
        if stands(&offers[k], least) && before(offers, k, i) {
            n += 1;
        }
        k += 1;
    }
    n
}
/// How many turns there are.
pub fn turns(offers: &[Offer], least: u128) -> usize {
    let mut n = 0;
    let mut k = 0;
    while k < offers.len() {
        if stands(&offers[k], least) {
            n += 1;
        }
        k += 1;
    }
    n
}
/// How much of the bond at `i` is lost, where so many turns went by unused: all of it if the offer was never opened or its turn was among them, and otherwise nothing.
pub fn lost(offers: &[Offer], i: usize, least: u128, unused: usize) -> u128 {
    if stands(&offers[i], least) && place(offers, i, least) >= unused {
        0
    } else {
        offers[i].bond
    }
}
