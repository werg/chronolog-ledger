//@ backend dafny
/** How much weight a group of `total` can bear to be lying or silent: less than a third. */
export function bears(total: number): number {
  //@ verify
  //@ requires total >= 1
  //@ ensures \result >= 0
  //@ ensures 3 * \result < total && total <= 3 * \result + 3
  return Math.floor((total - 1) / 3)
}

/**
 * How much weight is enough: more than two thirds. Two such parts of a group always share more than it can bear, so they never settle different things while no more
 * than that lie. And it is there even if as many as it can bear say nothing.
 */
export function enough(total: number): number {
  //@ verify
  //@ requires total >= 1
  //@ ensures 2 * \result - total > bears(total)
  //@ ensures \result <= total - bears(total)
  return Math.floor(2 * total / 3) + 1
}
