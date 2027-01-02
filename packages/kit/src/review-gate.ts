import { equalBytes, sha256, statementDigest, suppliedAsset, toHex, type Ask, type Deal, type StatementCore } from '@chronolog-ledger/core'
import { AccountOpening, AccountWish } from './account.js'
import type { Sum } from './accounts.js'
import type { Known, MayLeave, ToldPart } from './review.js'
import { defaultProvedReviewGuardWasm } from './review-guard-wasm.js'
import { Terms, TermsAsk } from './terms.js'
import { written, type ToldLine } from './words.js'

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
  /** What stands there, line by line, of what each ask tells, by its place among them. Every contract is told all of it, so what accounts are asked is here too where there is one. */
  readonly told: readonly (Pick<ToldPart, 'part' | 'lines'> & { readonly ask: number })[]
  /** And of what a contract could let go that this window can't read. */
  readonly mayLeave: readonly (MayLeave & { readonly ask: number })[]
  /** What else a contract is told: of what state it is shown a row, the number that an id was made with, and what is wanted for whom. */
  readonly reads: readonly { readonly ask: number; readonly at: Uint8Array; readonly key: Uint8Array }[]
  /** Whose word counts where an ask goes: these signatures, and these accounts, where they agree. Only an ask that names no signers may rest on the accounts asked before it. */
  readonly heard: readonly { readonly ask: number; readonly signers: readonly Uint8Array[]; readonly accounts: readonly Uint8Array[] }[]
  readonly salts: readonly { readonly ask: number; readonly salt: Uint8Array }[]
  readonly wants: readonly (Sum & { readonly to: Uint8Array })[]
  readonly statements: readonly { readonly core: StatementCore; readonly lines: readonly ToldLine[] }[]
  /** So many bytes of other ledgers' rows it says that somebody may still add. */
  readonly shows: number
}
interface Moved { readonly from: string | null; readonly to: string | null; readonly of: string; readonly amount: bigint }

const attempt = <T>(f: () => T): T | null => { try { return f() } catch { return null } }
/** Whether these are all the lines of what has that hash. */
const isAll = (lines: readonly ToldLine[] | undefined, is: (bytes: Uint8Array) => boolean): boolean => lines !== undefined && attempt(() => is(written(lines))) === true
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

/** All that a contract could let go that nobody can read: an asset a line, with how much at most and to whom. */
function couldGo(deal: Deal, ask: Ask): string[] {
  const at = toHex(ask.at), out = new Set<string>()
  for (const s of deal.from) {
    if (s.kind === 'account' && toHex(s.owner) !== at) continue
    const of = toHex(s.kind === 'account' ? s.resourceId : suppliedAsset(s)), caps = ask.maxGives?.filter(c => toHex(c.of) === of).map(c => c.max)
    if (caps?.every(n => n === 0n)) continue
    out.add(limitOf(s.kind === 'supply', of, caps ? caps[0]! : null, ask.pays.filter(p => toHex(p.of) === of).map(p => toHex(p.to))))
  }
  return [...out]
}
const limitOf = (made: boolean, of: string, most: bigint | null, to: readonly string[]): string => [made, of, most ?? 'all', ...[...to].sort()].join(' ')

/**
 * Whether somebody may be asked for their signature. `self`: their key and the accounts that are theirs alone. `speaksTo`: whether their signature counts where an ask goes, and so whose money
 * they answer for. All that is told and all that could leave has to stand there for every ask alike: none of them would happen without this signature.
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

  const wishes = deal.asks.flatMap(a => find.isAccount(a.program) && a.input ? [attempt(() => AccountWish.decode(a.input!))] : [])
  const wanted = [...deal.wants, ...wishes.flatMap(w => w?.kind === 'act' ? w.wants : [])].map(w => `${toHex(w.to)}:${toHex(w.of)}:${w.amount}`)
  const rest = same(wanted, shown.wants.map(w => `${toHex(w.to)}:${toHex(w.resourceId)}:${w.amount}`)) && shown.shows === deal.shows && deal.statements.every(hash => shown.statements.some(s => equalBytes(statementDigest(s.core), hash) && isAll(s.lines, bytes => equalBytes(bytes, s.core.payload))))
  const say = (readHere: boolean, toldShown: boolean, mostShown: boolean, exceedsCap: boolean) => guard.decide({
    readHere, toldShown, mostShown, termsAmbiguous: shown.ambiguous, otherConcerns: shown.concerns, hiddenOutgoingCount: hidden, exceedsCap, allLinesShown: allShown && rest,
  }) === 'allow'
  const beside = deal.asks.some(a => !find.isAccount(a.program) && !find.isTerms(a.program))
  // A deal that asks nobody is looked at too: what it gives has to stand there just the same
  return say(true, true, false, false) && asks.every(({ ask, goes: its }, i) => {
    const account = find.isAccount(ask.program), readHere = account || find.isTerms(ask.program), first = ask.first?.input ?? null
    const lines = (part: ToldPart['part'], is: (bytes: Uint8Array) => boolean) => isAll(shown.told.find(t => t.ask === i && t.part === part)?.lines, is)
    const toldShown = (!readHere || its !== null && (first === null || attempt(() => (account ? AccountOpening : Terms).decode(first)) !== null))
      && (!beside || (first === null || lines('first', bytes => equalBytes(bytes, first))) && (ask.input === null || lines('input', bytes => equalBytes(bytes, ask.input!))))
      && (ask.brings === null || lines('brings', bytes => equalBytes(sha256(bytes), ask.brings!)))
      // The number in the id of their own account is none that anybody chose
      && (!ask.first || me.has(toHex(ask.at)) || shown.salts.some(s => s.ask === i && equalBytes(s.salt, ask.first!.salt)))
      && ask.reads.every(r => shown.reads.some(s => s.ask === i && equalBytes(s.at, r.at) && equalBytes(s.key, r.key)))
    const heard = shown.heard.filter(h => h.ask === i), before = ask.forSigners === null ? deal.asks.slice(0, i).map(a => toHex(a.at)) : []
    const heardShown = heard.length === 1 && same((ask.forSigners ?? deal.signers).map(toHex), heard[0]!.signers.map(toHex)) && same(before, heard[0]!.accounts.map(toHex))
    const limits = shown.mayLeave.filter(l => l.ask === i).map(l => limitOf(l.made, toHex(l.of), l.most, l.to.map(toHex)))
    return say(readHere, toldShown && heardShown, same(couldGo(deal, ask), limits), exceeds(ask, its ?? []))
  })
}
