//! What the size of a step counts for a row (Spec 05 §1, Spec 07 §7.2) is the most such a row can take.
use ledger::cbor::encode;
use ledger::ids::Amount;
use ledger::rows::{Laid, Lying, Named, Piece, StandingSpec, Terms, Until};
use ledger::size::greatest;
use ledger::state::Table;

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
