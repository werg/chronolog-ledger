//@ backend dafny
/** What so much work costs beyond what is free of it, as `pay` of `crates/ledger/src/fees.rs` takes it. Less work never costs more (`FeeGrows`), so the bound of an entry's work gives the most it can cost. */
export function feeFor(work: bigint, free: bigint, price: bigint): bigint {
  //@ verify
  //@ requires work >= 0n && free >= 0n && price >= 0n
  //@ ensures \result >= 0n && \result <= work * price
  //@ ensures work <= free ==> \result === 0n
  //@ ensures work > free ==> \result === (work - free) * price
  return work > free ? (work - free) * price : 0n
}
