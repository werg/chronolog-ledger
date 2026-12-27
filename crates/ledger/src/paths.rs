//! Where a row stands in the tree of its topic (Spec 05 §1): the table's name, and then its key, unless a topic has just one such row. Each step is written as
//! Chronolog's words and its tree take it, a byte for its kind and then what it is called by.
use crate::cbor::write_bytes;
use crate::state::Table;
use alloc::vec::Vec;

const TEXT: u8 = 1;
const BYTES: u8 = 2;
const AMOUNT: u8 = 4;
const AMOUNTS: u8 = 5;

/// The step from the top of a topic to a table of its.
pub fn table_step(table: Table) -> Vec<u8> {
    let kind: &[u8] = if table == Table::Balances { &[AMOUNTS, TEXT] } else { &[TEXT] };
    [kind, table.name().as_bytes()].concat()
}
/// The step from there to a row.
pub fn row_step(table: Table, key: &[u8]) -> Vec<u8> {
    let kind: &[u8] = if table == Table::Balances { &[AMOUNT, BYTES] } else { &[BYTES] };
    [kind, key].concat()
}
/// All steps to a row from the top of its topic.
pub fn row_path(table: Table, key: &[u8]) -> Vec<Vec<u8>> {
    if table.is_row() { Vec::from([table_step(table)]) } else { Vec::from([table_step(table), row_step(table, key)]) }
}
/// The table to which such a step leads.
pub fn table_at(step: &[u8]) -> Option<Table> {
    let name = step.strip_prefix(&[AMOUNTS, TEXT]).or_else(|| step.strip_prefix(&[TEXT]))?;
    Table::read(core::str::from_utf8(name).ok()?).filter(|table| table_step(*table) == step)
}
/// The key of the row to which such a step leads.
pub fn key_at(table: Table, step: &[u8]) -> Option<&[u8]> {
    if table == Table::Balances { step.strip_prefix(&[AMOUNT, BYTES]) } else { step.strip_prefix(&[BYTES]) }
}
/// What stands there: an amount as the number it is, and any other row as a byte string.
pub fn value(table: Table, row: &[u8]) -> Vec<u8> {
    if table == Table::Balances {
        return row.into();
    }
    let mut value = Vec::with_capacity(row.len() + 5);
    write_bytes(&mut value, row);
    value
}
