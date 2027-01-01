import { suppliedAsset, toHex, type Ask, type Deal } from '@chronolog-ledger/core'
import { AccountWish } from './account.js'
import type { Sum } from './accounts.js'
import type { Known } from './review.js'
import { defaultProvedReviewGuardWasm } from './review-guard-wasm.js'
import { TermsAsk } from './terms.js'

/**
 * The last look before somebody is asked to sign: does what stands on the screen say all that the deal does?
 *
 * `reviewIntent` works out what to show, and a window puts that into words. Either could leave something out. So this goes over the deal once more, by itself, and holds the result against
 * what the window did write (`Shown`), and `review-guard.wasm` decides on what comes of it. The guard is proved over its bytes, and that proof is about eight numbers. **That the numbers
 * are right is this file's to say, and it is tested and not proved.** So it takes nothing from `review.ts` or `review-core.ts`, where the same mistake would then be made twice.
 */
export interface Shown {
  /** What stands there as going from one to another. `from` null: it is made here. */
  readonly goes: readonly (Sum & { readonly from: Uint8Array | null; readonly to: Uint8Array })[]
  readonly destroys: readonly Sum[]
  /** What stands there as leaving and as coming to each, net: this person, by all that is theirs alone, and each other account that is asked. */
  readonly nets: readonly { readonly of: readonly Uint8Array[]; readonly gives: readonly Sum[]; readonly gets: readonly Sum[] }[]
  /** How many things the review couldn't explain. */
  readonly concerns: number
  readonly ambiguous: boolean
}
interface Moved { readonly from: string | null; readonly to: string | null; readonly of: string; readonly amount: bigint }

/** What an ask lets go as far as it says so itself, or null if that can't be read. */
function letsGo(deal: Deal, ask: Ask, find: Known): readonly Moved[] | null {
  if (ask.input === null) return []
  try {
    if (find.isAccount(ask.program)) {
      const wish = AccountWish.decode(ask.input)
      return 'gives' in wish ? wish.gives.map(g => moved(deal, g)) : []
    }
    if (find.isTerms(ask.program)) {
      const takes = TermsAsk.decode(ask.input), [first] = ask.pays
      if (!first) return []
      const parts = takes.kind === 'take' ? takes.parts : [{ to: first.to, amount: takes.amount }]
      return parts.map(p => ({ from: toHex(ask.at), to: toHex(p.to), of: toHex(first.of), amount: p.amount }))
    }
  } catch { /* Nobody can say what it does */ }
  return null
}
function moved(deal: Deal, g: Deal['gives'][number]): Moved {
  const source = deal.from[g.from]
  if (!source) throw new Error('It gives from nowhere')
  return {
    from: source.kind === 'account' ? toHex(source.owner) : null, to: g.to.kind === 'account' ? toHex(g.to.owner) : null,
    of: toHex(source.kind === 'account' ? source.resourceId : suppliedAsset(source)), amount: g.amount,
  }
}
/** How many of `these` have no like among `those`, each of which counts for one. */
function without(these: readonly string[], those: readonly string[]): number {
  const left = new Map<string, number>()
  for (const x of those) left.set(x, (left.get(x) ?? 0) + 1)
  return these.filter(x => { const n = left.get(x) ?? 0; if (n > 0) left.set(x, n - 1); return n === 0 }).length
}
const same = (a: readonly string[], b: readonly string[]): boolean => a.length === b.length && without(a, b) === 0
const named = (m: Moved): string => `${m.from ?? ''}>${m.to ?? ''}:${m.of}:${m.amount}`

/** More than its cap of some asset, or something that its cap doesn't name. The book refuses such an answer, so a deal that asks for it isn't what it says. */
function exceeds(ask: Ask, goes: readonly Moved[]): boolean {
  if (ask.maxGives === null) return false
  const sums = new Map<string, bigint>(), most = new Map(ask.maxGives.map(c => [toHex(c.of), c.max]))
  for (const { of, amount } of goes) sums.set(of, (sums.get(of) ?? 0n) + amount)
  return [...sums].some(([of, n]) => n > (most.get(of) ?? -1n))
}

/**
 * Whether somebody may be asked for their signature. `self`: their key and the accounts that are theirs alone. `speaksTo`: whether their signature counts where an ask goes; the others are not
 * theirs to answer for, but what such an ask moves has to stand there all the same.
 */
export function mayAsk(deal: Deal, self: readonly Uint8Array[], find: Known, speaksTo: (ask: Ask) => boolean, shown: Shown): boolean {
  const guard = defaultProvedReviewGuardWasm(), me = new Set(self.map(toHex)), asked = new Set(deal.asks.map(a => toHex(a.at)).filter(at => !me.has(at)))
  // Whose money somebody answers for with this signature: their own, and what lies where it speaks
  const near = new Set([...me, ...deal.asks.filter(speaksTo).map(a => toHex(a.at))])
  const asks = deal.asks.map(ask => ({ ask, goes: letsGo(deal, ask, find) }))
  let all: readonly Moved[]
  try { all = [...deal.gives.map(g => moved(deal, g)), ...asks.flatMap(a => a.goes ?? [])] } catch { return false }

  // What comes from others to one of those stands there as a sum (`nets`). Everything else that changes hands stands there by itself
  const goes = all.filter(m => m.to !== null && m.to !== m.from && (!near.has(m.to) || m.from !== null && near.has(m.from)))
  const stands = shown.goes.map(p => named({ from: p.from && toHex(p.from), to: toHex(p.to), of: toHex(p.resourceId), amount: p.amount }))
  const hidden = without(goes.filter(m => m.from !== null && near.has(m.from)).map(named), stands)
  const signed = (of: readonly Sum[], sign: bigint) => of.map(s => `${toHex(s.resourceId)}:${s.amount * sign}`)
  const netOf = (who: ReadonlySet<string>): string[] => {
    const sums = new Map<string, bigint>(), among = (x: string | null) => x !== null && who.has(x)
    for (const { from, to, of, amount } of all) sums.set(of, (sums.get(of) ?? 0n) + (among(to) ? amount : 0n) - (among(from) ? amount : 0n))
    return [...sums].filter(([, n]) => n !== 0n).map(([of, n]) => `${of}:${n}`)
  }
  const allShown = same(goes.map(named), stands)
    && same(all.filter(m => m.to === null).map(m => `${m.of}:${m.amount}`), signed(shown.destroys, 1n))
    && [me, ...[...asked].map(at => new Set([at]))].every(who => {
      const its = shown.nets.filter(n => n.of.length === who.size && n.of.every(x => who.has(toHex(x))))
      return same(netOf(who), its.flatMap(n => [...signed(n.gets, 1n), ...signed(n.gives, -1n)]))
    })

  const say = (known: boolean, laws: boolean, capped: boolean, exceedsCap: boolean) => guard.decide({
    isKnownProgram: known, hasPinnedLaws: laws, hasMaxGives: capped, termsAmbiguous: shown.ambiguous, otherConcerns: shown.concerns,
    hiddenOutgoingCount: hidden, exceedsCap, allLinesShown: allShown,
  }) === 'allow'
  // A deal that asks nobody is looked at too: what it gives has to stand there just the same
  return say(true, false, false, false) && asks.every(({ ask, goes: its }) => !speaksTo(ask)
    || say(its !== null && (find.isAccount(ask.program) || find.isTerms(ask.program)), (find.lawsOf?.(ask.program) ?? []).length > 0, ask.maxGives !== null, exceeds(ask, its ?? [])))
}
