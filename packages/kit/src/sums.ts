//@ backend dafny
/**
 * What contracts reckon with money, for whoever shows or proposes it before the contract does. Each has its law here, proved over this very text for amounts of any size
 * by LemmaScript (`formal/dafny`), and that it is the number the contract comes to, where that works in parts to have room for any total.
 */

/** How much of `total` nobody can have yet at `nowMs`, as `rights::unvested`: all of it before the cliff, nothing from the end on, and between them evenly less. */
export function unvested(total: bigint, startMs: bigint, cliffMs: bigint, endMs: bigint, nowMs: bigint): bigint {
  //@ verify
  //@ requires total >= 0n && startMs <= cliffMs && cliffMs <= endMs
  //@ ensures 0n <= \result && \result <= total
  //@ ensures nowMs >= endMs ==> \result === 0n
  //@ ensures nowMs < cliffMs ==> \result === total
  return nowMs >= endMs ? 0n : nowMs < cliffMs || nowMs <= startMs ? total : total - total * (nowMs - startMs) / (endMs - startMs)
}

/** `amount / of`, rounded up. */
export function dividedUp(amount: bigint, of: bigint): bigint {
  //@ verify
  //@ requires amount >= 0n && of > 0n
  //@ ensures \result >= 0n
  //@ ensures \result * of >= amount
  //@ ensures \result * of < amount + of
  return amount === 0n ? 0n : (amount - 1n) / of + 1n
}

/** The bond for an escrow, rounded up, as `compute_sla::bond_required`. */
export function bondRequired(escrow: bigint, bondMultiplierBps: bigint): bigint {
  //@ verify
  //@ ensures \result >= 0n
  //@ ensures escrow > 0n && bondMultiplierBps > 0n ==> \result * 10000n >= escrow * bondMultiplierBps && \result * 10000n < escrow * bondMultiplierBps + 10000n
  if (escrow <= 0n || bondMultiplierBps <= 0n) return 0n
  return dividedUp(escrow * bondMultiplierBps, 10_000n)
}

/** What `amount` of a row costs whose price is `least` for each begun `per`, as `Terms::price` of the ledger has it. Whoever takes it in parts never pays less (`inParts`). */
export function piecesCost(amount: bigint, per: bigint, least: bigint): bigint {
  //@ verify
  //@ requires amount >= 0n && per > 0n && least >= 0n
  //@ ensures \result === dividedUp(amount, per) * least
  //@ ensures \result >= 0n && \result * per >= amount * least
  //@ ensures 0n < amount && amount <= per ==> \result === least
  return dividedUp(amount, per) * least
}

/** How much of `wanted` to take next out of a lane that has `left`, going from lane to lane: all of it where there is enough, else all that the lane has. */
export function fromLane(left: bigint, wanted: bigint): bigint {
  //@ verify
  //@ requires left >= 0n && wanted >= 0n
  //@ ensures 0n <= \result && \result <= left && \result <= wanted
  //@ ensures \result === wanted || \result === left
  return left < wanted ? left : wanted
}

/** What prices of the auction are over, as `auction::PRICE_SCALE`. */
//@ verify
export const AUCTION_PRICE_SCALE = 1_000_000n
/** What so much costs at that price, rounded up, as `auction::ceil_cost`. */
export function bidCost(quantity: bigint, priceNum: bigint): bigint {
  //@ verify
  //@ requires quantity >= 0n && priceNum >= 0n
  //@ ensures \result >= 0n
  //@ ensures \result * 1000000n >= quantity * priceNum && \result * 1000000n < quantity * priceNum + 1000000n
  return dividedUp(quantity * priceNum, AUCTION_PRICE_SCALE)
}

/** What is known of a provider, in parts of 10 000, as `compute_sla::reputation_bps`: half where nothing is, and less for each time they were caught. */
export function reputation(jobs: bigint, late: bigint, passes: bigint, fails: bigint, slashes: bigint): bigint {
  //@ verify
  //@ requires jobs >= 0n && late >= 0n && passes >= 0n && fails >= 0n && slashes >= 0n
  //@ ensures 0n <= \result && \result <= 10000n
  //@ ensures slashes >= 4n ==> \result === 0n
  const trials = jobs + passes + fails, good = (jobs > late ? jobs - late : 0n) + passes
  const base = trials === 0n ? 5_000n : good * 10_000n / trials, less = slashes * 2_500n + fails * 2_000n
  return base > less ? base - less : 0n
}

/** One line of a transaction for one person: of what it is, whether it was theirs before, and whether it is afterwards. */
export interface Move { readonly what: string; readonly was: boolean; readonly is: boolean; readonly amount: bigint }
/** What leaves them of `what` in the first `n` lines, each line for itself. */
export function wentOut(moves: readonly Move[], what: string, n: number): bigint {
  //@ verify
  //@ requires 0 <= n && n <= moves.length
  //@ decreases n
  if (n === 0) return 0n
  return wentOut(moves, what, n - 1) + (moves[n - 1]!.what === what && moves[n - 1]!.was && !moves[n - 1]!.is ? moves[n - 1]!.amount : 0n)
}
/** What comes to them of `what` in the first `n` lines, each line for itself. */
export function cameIn(moves: readonly Move[], what: string, n: number): bigint {
  //@ verify
  //@ requires 0 <= n && n <= moves.length
  //@ decreases n
  if (n === 0) return 0n
  return cameIn(moves, what, n - 1) + (moves[n - 1]!.what === what && !moves[n - 1]!.was && moves[n - 1]!.is ? moves[n - 1]!.amount : 0n)
}
/** What the lines of one asset come to for somebody: what comes less what leaves, over all of them, and nothing for what only goes round among their own. */
export function net(moves: readonly Move[], what: string): bigint {
  //@ verify
  //@ ensures \result === cameIn(moves, what, moves.length) - wentOut(moves, what, moves.length)
  let sum = 0n
  for (let i = 0; i < moves.length; i++) {
    //@ invariant 0 <= i && i <= moves.length
    //@ invariant sum === cameIn(moves, what, i) - wentOut(moves, what, i)
    const m = moves[i]!
    if (m.what === what && m.was !== m.is) sum = m.was ? sum - m.amount : sum + m.amount
  }
  return sum
}
/** Whether `what` is among the first `n` of them. */
export function among(list: readonly string[], what: string, n: number): boolean {
  //@ verify
  //@ requires 0 <= n && n <= list.length
  //@ decreases n
  if (n === 0) return false
  return list[n - 1] === what || among(list, what, n - 1)
}
/** Of what all the lines are, each asset once. So an approval that shows `net` of each of them leaves no line out and counts none twice. */
export function assetsOf(moves: readonly Move[]): string[] {
  //@ verify
  //@ ensures forall(i: nat, i < moves.length ==> among(\result, moves[i].what, \result.length))
  //@ ensures forall(k: nat, k < \result.length ==> !among(\result, \result[k], k))
  let all: string[] = []
  for (let i = 0; i < moves.length; i++) {
    //@ invariant 0 <= i && i <= moves.length
    //@ invariant forall(n: nat, n < i ==> among(all, moves[n].what, all.length))
    //@ invariant forall(k: nat, k < all.length ==> !among(all, all[k], k))
    const what = moves[i]!.what
    if (!among(all, what, all.length)) all = [...all, what]
  }
  return all
}
