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

/** That many of 10 000 parts, rounded down, and never more than all of it. */
export function share(amount: bigint, bps: bigint): bigint {
  //@ verify
  //@ requires amount >= 0n
  //@ ensures 0n <= \result && \result <= amount
  //@ ensures bps <= 0n ==> \result === 0n
  //@ ensures bps >= 10000n ==> \result === amount
  const most = bps > 10_000n ? 10_000n : bps < 0n ? 0n : bps
  return amount * most / 10_000n
}

/** What lay in escrow, between who did the work and who ordered it. */
export interface Settled { readonly providerPay: bigint; readonly buyerRefund: bigint }

/** The bill for metered work, as `compute_sla::bill_tokens`; null where it may not be so much. */
export function billTokens(tokensUsed: bigint, maxTokens: bigint, pricePer1k: bigint, escrow: bigint): Settled | null {
  //@ verify
  //@ ensures \result !== null ==> \result.providerPay + \result.buyerRefund === escrow
  //@ ensures \result !== null ==> \result.providerPay >= 0n && \result.buyerRefund >= 0n
  //@ ensures \result !== null ==> \result.providerPay * 1000n >= tokensUsed * pricePer1k
  if (tokensUsed < 0n || maxTokens < 0n || pricePer1k < 0n || escrow < 0n || tokensUsed > maxTokens) return null
  const cost = dividedUp(tokensUsed * pricePer1k, 1_000n)
  if (cost > escrow) return null
  return { providerPay: cost, buyerRefund: escrow - cost }
}

/** What being late takes from the pay and gives back, as `compute_sla::apply_latency_sla`. */
export function applyLatencySla(providerPay: bigint, buyerRefund: bigint, elapsedMs: bigint, slaMs: bigint, penaltyBps: bigint): Settled {
  //@ verify
  //@ requires providerPay >= 0n && buyerRefund >= 0n
  //@ ensures \result.providerPay + \result.buyerRefund === providerPay + buyerRefund
  //@ ensures 0n <= \result.providerPay && \result.providerPay <= providerPay
  //@ ensures elapsedMs <= slaMs ==> \result.providerPay === providerPay
  const penalty = elapsedMs <= slaMs ? 0n : share(providerPay, penaltyBps)
  return { providerPay: providerPay - penalty, buyerRefund: buyerRefund + penalty }
}

/** The bond for an escrow, rounded up, as `compute_sla::bond_required`. */
export function bondRequired(escrow: bigint, bondMultiplierBps: bigint): bigint {
  //@ verify
  //@ ensures \result >= 0n
  //@ ensures escrow > 0n && bondMultiplierBps > 0n ==> \result * 10000n >= escrow * bondMultiplierBps && \result * 10000n < escrow * bondMultiplierBps + 10000n
  if (escrow <= 0n || bondMultiplierBps <= 0n) return 0n
  return dividedUp(escrow * bondMultiplierBps, 10_000n)
}

export interface Slashed { readonly buyerPayout: bigint; readonly challengerReward: bigint; readonly providerRemainder: bigint }
/** Who gets the bond of a provider that cheated, and the escrow, as `compute_sla::slash_split`. */
export function slashSplit(bondLocked: bigint, escrow: bigint, challengerBps: bigint): Slashed {
  //@ verify
  //@ requires bondLocked >= 0n && escrow >= 0n
  //@ ensures \result.buyerPayout + \result.challengerReward + \result.providerRemainder === bondLocked + escrow
  //@ ensures \result.buyerPayout >= escrow && \result.challengerReward >= 0n
  const challengerReward = share(bondLocked, challengerBps)
  return { buyerPayout: escrow + (bondLocked - challengerReward), challengerReward, providerRemainder: 0n }
}
