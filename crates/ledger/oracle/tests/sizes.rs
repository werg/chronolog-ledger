//! What the size of a step counts for a row (Spec 05 §1, Spec 07 §7.2) is the most such a row can take.
use ledger::cbor::encode;
use ledger::ids::Amount;
use ledger::rows::{Laid, Lying, Named, Piece, StandingSpec, Terms, Until};
use ledger::size::greatest;
use ledger::state::{Balance, Fault, Stop, Table};

#[test]
fn no_row_that_was_laid_is_larger() {
    let one = || Some(Named::One { id: [255; 32] });
    let terms = |until| Terms { by: one(), of: [255; 32], per: Some(Piece(Amount([255; 32]))), from: u64::MAX, only: one(), bound: true, least: Amount([255; 32]), until };
    let standing = Some(StandingSpec { next_ms: u64::MAX, period_ms: u64::MAX, per_period: Amount([255; 32]) });
    // In a form the days may still stand as they were written; the greatest number is longer than any of them
    let row = |form, standing| Lying { laid: Laid { form, lanes: None, terms: terms(Until::Day { day: u64::MAX }), standing }, owner: [255; 32], amount: Amount::from_u128(u128::MAX), resource_id: [255; 32] };
    assert_eq!(encode(&row(Some(terms(Until::Day { day: u64::MAX })), standing)).len(), greatest(Table::Rows));
    assert!(encode(&row(None, None)).len() < greatest(Table::Rows));
}

/// Chronolog adds to a balance without asking the ledger, so both have to write the same number.
#[test]
fn a_balance_has_one_form() {
    let row = |n| Balance { amount: Amount::from_u128(n) }.row();
    for (n, bytes) in [(1, &[1][..]), (255, &[0x18, 255]), (256, &[0x19, 1, 0]), (u64::MAX.into(), &[0x1b, 255, 255, 255, 255, 255, 255, 255, 255]), (1 << 64, &[0xc2, 0x49, 1, 0, 0, 0, 0, 0, 0, 0, 0])] {
        assert_eq!(row(n).unwrap(), bytes);
        assert!(Balance::read(Some(bytes)).ok().unwrap().amount.low() == n);
    }
    assert_eq!(row(u128::MAX).unwrap().len(), greatest(Table::Balances));
    assert!(row(0).is_none() && Balance::read(None).ok().unwrap().amount == Amount::ZERO);
    // Nor is there one of nothing, one written longer than it is, or one of more than there can be
    for wrong in [&[][..], &[0], &[0x18, 1], &[0xc2, 0x41, 1], &[0xc2, 0x49, 0, 1, 1, 1, 1, 1, 1, 1, 1], &[0xc2, 0x51, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], &[0x41, 1], &[1, 1]] {
        assert!(matches!(Balance::read(Some(wrong)), Err(Stop::Fault(Fault::State("balances")))), "{wrong:?}");
    }
}
