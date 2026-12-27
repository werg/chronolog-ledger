//! What the rules around the money book can do to it: refuse, and nothing else (Spec 07 §8).
use ledger::deal::beside;
use ledger::ids::Amount;
use ledger::state::{Add, Fault, Stop, Table, Topic, Writes};

const ANN: [u8; 32] = [1; 32];
const COIN: [u8; 32] = [2; 32];

#[test]
fn rules_write_in_their_own_tables_alone() {
    for table in Table::ALL.iter().copied() {
        let mut rules = Writes::default();
        rules.rows.insert((Topic::Account(ANN), table, Vec::new()), Some(vec![1]));
        let theirs = matches!(table, Table::Admitted | Table::Frozen);
        match beside(Writes::default(), rules.clone()) {
            Ok(writes) => assert!(theirs && writes == rules, "{}", table.name()),
            Err(stop) => assert!(!theirs && matches!(stop, Stop::Fault(Fault::State("rules"))), "{}", table.name()),
        }
    }
    // Nor do they add to what somebody has, or empty a table
    let mut adds = Writes::default();
    adds.adds.insert(Topic::Account(ANN), vec![Add::Money(COIN, Amount::from_u128(1))]);
    let mut empties = Writes::default();
    empties.emptied.insert((Topic::Account(ANN), Table::MarksOdd));
    assert!(beside(Writes::default(), adds).is_err() && beside(Writes::default(), empties).is_err());
}
