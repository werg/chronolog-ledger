/**
 * When whoever looks after a ledger looks again. Kept apart from the timer itself, so that `formal/tla/Wake.tla.ts` checks these very functions.
 * What is due now waits `gather`, so that entries that come together are signed together.
 */
export function wakeAt(due: number, now: number, set: number | null, restsUntil: number, gather: number): number {
  const at = Math.max(due, now + gather, restsUntil)
  // One that is set stays, or changes that come fast enough would put it off for good
  return set !== null && set <= at ? set : at
}
/** Until when to rest after a look, by how many in a row got nothing done of what was due: twice as long each time, and `most` in the end. */
export function restAfter(vain: number, now: number, gather: number, most: number): number {
  return vain === 0 ? now : now + Math.min(most, gather * 2 ** vain)
}
