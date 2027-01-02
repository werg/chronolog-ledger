//@ backend dafny
/**
 * Line extraction, outgoing-pay filtering, and fail-closed concern checks for `reviewIntent` (`packages/kit/src/review.ts`).
 * Proved directly over this TypeScript source by LemmaScript + Dafny (`formal/dafny/packages/kit/src/review-core.dfy`),
 * closing the gap between `Review.lean` (`lines`, `nothing_hidden`) and the TypeScript approval window (`Spec 19 §7`).
 */

/** A resolved source in a deal: either newly made (supply) or drawn from an account. */
export interface SourceRef {
  readonly made: boolean
  readonly owner: string
  readonly asset: string
}

/** A raw give from either `deal.gives` or an account's `AccountWish`. */
export interface GiveRef {
  readonly fromIdx: number
  readonly amount: bigint
  readonly toAccount: boolean
  readonly toOwner: string
}

/** A resolved movement line (matches `Review.Line` in `formal/lean/ChronologLedger/Review.lean`). */
export interface LineRef {
  readonly made: boolean
  readonly owner: string
  readonly asset: string
  readonly amount: bigint
  readonly toAccount: boolean
  readonly toOwner: string
}

/** Whether `who` is among the first `n` entries of `list`. */
export function inSet(list: readonly string[], who: string, n: number): boolean {
  //@ verify
  //@ requires 0 <= n && n <= list.length
  //@ decreases n
  if (n === 0) return false
  return list[n - 1] === who || inSet(list, who, n - 1)
}

/** Whether a resolved line represents an outgoing or internal payment that must be shown in `review.pays`. */
export function isShownPay(line: LineRef, self: readonly string[]): boolean {
  //@ verify
  //@ ensures !line.made && line.toAccount && line.owner !== line.toOwner && inSet(self, line.owner, self.length) ==> \result === true
  //@ ensures !line.toAccount ==> \result === false
  if (!line.toAccount) return false
  if (!line.made && line.owner === line.toOwner) return false
  return !inSet(self, line.toOwner, self.length) || (!line.made && inSet(self, line.owner, self.length))
}

/** Whether a line matches a give resolved against `sources`. */
export function lineMatchesGive(line: LineRef, src: SourceRef, g: GiveRef): boolean {
  //@ verify
  return line.made === src.made && line.owner === src.owner && line.asset === src.asset &&
    line.amount === g.amount && line.toAccount === g.toAccount && line.toOwner === g.toOwner
}

/** Structural equality of two resolved lines (matches both TypeScript runtime and Dafny value equality). */
export function sameLine(a: LineRef, b: LineRef): boolean {
  //@ verify
  return a.made === b.made && a.owner === b.owner && a.asset === b.asset &&
    a.amount === b.amount && a.toAccount === b.toAccount && a.toOwner === b.toOwner
}

/** Whether `line` matches some valid give among the first `n` gives of `gives`. */
export function matchesSomeGive(line: LineRef, sources: readonly SourceRef[], gives: readonly GiveRef[], n: number): boolean {
  //@ verify
  //@ requires 0 <= n && n <= gives.length
  //@ decreases n
  if (n === 0) return false
  const g = gives[n - 1]!
  const hit = 0 <= g.fromIdx && g.fromIdx < sources.length && lineMatchesGive(line, sources[g.fromIdx]!, g)
  return hit || matchesSomeGive(line, sources, gives, n - 1)
}

/**
 * Resolve every give whose `fromIdx` indexes `sources` into a `LineRef`.
 * Proved:
 * 1. Never emits more lines than gives (`\result.length <= gives.length`).
 * 2. When every give has a valid source index, produces an exact 1-to-1 line list matching `Review.lines`.
 * 3. Every emitted line matches some valid `(sources[g.fromIdx], g)` pair (no phantom lines).
 */
export function extractGiveLines(sources: readonly SourceRef[], gives: readonly GiveRef[]): LineRef[] {
  //@ verify
  //@ ensures \result.length <= gives.length
  //@ ensures (forall(i: nat, i < gives.length ==> 0 <= gives[i].fromIdx && gives[i].fromIdx < sources.length)) ==> \result.length === gives.length && (forall(i: nat, i < gives.length ==> lineMatchesGive(\result[i], sources[gives[i].fromIdx], gives[i])))
  //@ ensures forall(j: nat, j < \result.length ==> matchesSomeGive(\result[j], sources, gives, gives.length))
  let out: LineRef[] = []
  for (let i = 0; i < gives.length; i++) {
    //@ invariant 0 <= i && i <= gives.length
    //@ invariant out.length <= i
    //@ invariant (forall(k: nat, k < i ==> 0 <= gives[k].fromIdx && gives[k].fromIdx < sources.length)) ==> out.length === i && (forall(k: nat, k < i ==> lineMatchesGive(out[k], sources[gives[k].fromIdx], gives[k])))
    //@ invariant forall(j: nat, j < out.length ==> matchesSomeGive(out[j], sources, gives, i))
    const g = gives[i]!
    if (0 <= g.fromIdx && g.fromIdx < sources.length) {
      const s = sources[g.fromIdx]!
      const line: LineRef = { made: s.made, owner: s.owner, asset: s.asset, amount: g.amount, toAccount: g.toAccount, toOwner: g.toOwner }
      out = [...out, line]
    }
  }
  return out
}

/** Whether `line` appears in the first `n` elements of `list`. */
export function hasLine(list: readonly LineRef[], line: LineRef, n: number): boolean {
  //@ verify
  //@ requires 0 <= n && n <= list.length
  //@ decreases n
  if (n === 0) return false
  return sameLine(list[n - 1]!, line) || hasLine(list, line, n - 1)
}

/**
 * Filter resolved lines to `review.pays`.
 * Proved (`nothing_hidden`):
 * 1. Every line leaving an account in `self` to a different account is preserved in the output — never silently dropped.
 * 2. Every output line satisfies `isShownPay`.
 */
export function filterOutgoingPays(lines: readonly LineRef[], self: readonly string[]): LineRef[] {
  //@ verify
  //@ ensures \result.length <= lines.length
  //@ ensures forall(j: nat, j < \result.length ==> isShownPay(\result[j], self))
  //@ ensures forall(i: nat, i < lines.length && isShownPay(lines[i], self) ==> hasLine(\result, lines[i], \result.length))
  //@ ensures forall(i: nat, i < lines.length && !lines[i].made && lines[i].toAccount && lines[i].owner !== lines[i].toOwner && inSet(self, lines[i].owner, self.length) ==> hasLine(\result, lines[i], \result.length))
  let out: LineRef[] = []
  for (let i = 0; i < lines.length; i++) {
    //@ invariant 0 <= i && i <= lines.length
    //@ invariant out.length <= i
    //@ invariant forall(j: nat, j < out.length ==> isShownPay(out[j], self))
    //@ invariant forall(k: nat, k < i && isShownPay(lines[k], self) ==> hasLine(out, lines[k], out.length))
    const l = lines[i]!
    if (isShownPay(l, self)) {
      out = [...out, l]
    }
  }
  return out
}

/**
 * Fail-closed check for an ask in `reviewIntent` that this person's signature speaks to: does what it tells the contract stand on the screen? Either a known `account` or `terms` program's
 * own words say it (`hasOpening` and the others), or `shown` does: every line of its bytes, as `words.ts` reads them.
 * Proved: an ask with a part that neither says is a concern, always, and one that doesn't hear this person, or is said whole, never is.
 */
export function isUnreadConcern(
  speaksToMe: boolean,
  shown: boolean,
  hasFirst: boolean,
  hasOpening: boolean,
  hasTerms: boolean,
  hasInput: boolean,
  hasWish: boolean,
  hasTakes: boolean,
  hasBrings: boolean,
): boolean {
  //@ verify
  //@ ensures speaksToMe && !shown && hasFirst && !hasOpening && !hasTerms ==> \result === true
  //@ ensures speaksToMe && !shown && hasInput && !hasWish && !hasTakes ==> \result === true
  //@ ensures speaksToMe && !shown && hasBrings ==> \result === true
  //@ ensures (!speaksToMe || shown) ==> \result === false
  if (!speaksToMe || shown) return false
  return (hasFirst && !hasOpening && !hasTerms) || (hasInput && !hasWish && !hasTakes) || hasBrings
}

/**
 * Fail-closed `ambiguous-terms` check for an ask to a `terms` account.
 * Proved: returns `false` ONLY when `paysAssets` is non-empty, every entry in `paysAssets` and `fromAssets`
 * shares `paysAssets[0]`, and every recipient (`paysTos` when `isBack`, or `partTos` when taking) matches.
 */
export function isTermsAmbiguous(
  paysAssets: readonly string[],
  paysTos: readonly string[],
  fromAssets: readonly string[],
  isBack: boolean,
  partTos: readonly string[],
): boolean {
  //@ verify
  //@ requires paysAssets.length === paysTos.length
  //@ ensures !\result ==> paysAssets.length > 0
  //@ ensures !\result ==> forall(i: nat, i < paysAssets.length ==> paysAssets[i] === paysAssets[0])
  //@ ensures !\result ==> forall(i: nat, i < fromAssets.length ==> fromAssets[i] === paysAssets[0])
  //@ ensures !\result && isBack ==> forall(i: nat, i < paysTos.length ==> paysTos[i] === paysTos[0])
  //@ ensures !\result && !isBack ==> forall(i: nat, i < partTos.length ==> inSet(paysTos, partTos[i], paysTos.length))
  if (paysAssets.length === 0) return true
  const asset0 = paysAssets[0]!
  for (let i = 0; i < paysAssets.length; i++) {
    //@ invariant 0 <= i && i <= paysAssets.length
    //@ invariant forall(k: nat, k < i ==> paysAssets[k] === asset0)
    if (paysAssets[i] !== asset0) return true
  }
  for (let i = 0; i < fromAssets.length; i++) {
    //@ invariant 0 <= i && i <= fromAssets.length
    //@ invariant forall(k: nat, k < i ==> fromAssets[k] === asset0)
    if (fromAssets[i] !== asset0) return true
  }
  if (isBack) {
    const to0 = paysTos[0]!
    for (let i = 0; i < paysTos.length; i++) {
      //@ invariant 0 <= i && i <= paysTos.length
      //@ invariant forall(k: nat, k < i ==> paysTos[k] === to0)
      if (paysTos[i] !== to0) return true
    }
    return false
  }
  for (let i = 0; i < partTos.length; i++) {
    //@ invariant 0 <= i && i <= partTos.length
    //@ invariant forall(k: nat, k < i ==> inSet(paysTos, partTos[k], paysTos.length))
    if (!inSet(paysTos, partTos[i]!, paysTos.length)) return true
  }
  return false
}
