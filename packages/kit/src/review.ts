import { equalBytes, fromHex, sha256, statementDigest, statementType, suppliedAsset, toHex, type Ask, type Deal, type Freeze, type GivesCap, type SignedStatement, type StatementCore } from '@chronolog-ledger/core'
import { AccountOpening, AccountWish } from './account.js'
import type { Sum } from './accounts.js'
import type { Signable } from './intent.js'
import type { LawDescription } from './laws.js'
import { assetsOf, net, type Move } from './sums.js'
import { extractGiveLines, filterOutgoingPays, isTermsAmbiguous, isUnreadConcern, type GiveRef, type LineRef, type SourceRef } from './review-core.js'
import { Terms, TermsAsk } from './terms.js'
import { told, toldOrRaw, type ContractWords, type Shape, type ToldLine } from './words.js'

/**
 * What a deal does, to show before somebody's key signs it. An app must call this on the very deal that is about to be signed, not on the plan it built it from. It reads the
 * deal alone; whether the ledger accepts it is the kernel's to say.
 *
 * All of it rests on `lines`: so much, from there to there, each with both its ends. They are what `formal/lean/ChronologLedger/Review.lean` calls so, and there it is
 * proved that no more leaves a person than their lines say, whatever programs answer (`no_more_leaves`), and that they are just what happens where the accounts
 * that are asked keep to their wish (`just_what_was_shown`). `conformance/review-parity.test.ts` holds the two against each other.
 *
 * **Never sum over parties that aren't known to be one person.** What goes from one of them to another would be gone from the sum. An account that is asked can be a stranger's.
 *
 * An app should not offer to sign while there are `concerns` it cannot explain.
 */
export type Concern =
  /** An account of this person is asked by a program that this review can't read, so it may let go whatever lies there. Nobody is told what. */
  | { readonly kind: 'unknown-program'; readonly ask: number }
  /**
   * Somebody else's contract is asked here, and what it is told stands nowhere. It could give what lies there, and what this person pays in, to whomever the ask names. So it is no
   * matter whether their signature counts for it (`forSigners`). Whoever can show somebody all of it (`AskedPart.told`) gives `Known.wordsOf`, and then this isn't one.
   */
  | { readonly kind: 'unknown-contract'; readonly ask: number }
  /** This person sets something aside that anybody can have for nothing. */
  | { readonly kind: 'for-anybody'; readonly ask: number }
  /** Somebody gets to take from an account of this person without a limit on how much. */
  | { readonly kind: 'unlimited-right'; readonly ask: number; readonly right: string }
  /** An ask to a `terms` account leaves ambiguous which asset or recipient it may pay. */
  | { readonly kind: 'ambiguous-terms'; readonly ask: number }
/** Where something comes from: somebody's account, or nowhere, since it is made here. */
export type Origin = { readonly kind: 'account'; readonly owner: Uint8Array } | { readonly kind: 'made' }
/** So much of it goes from there to there. */
export interface Line extends Sum {
  readonly from: Origin
  /** Null: it is destroyed. */
  readonly to: Uint8Array | null
}
/** What somebody has to get from others, or nothing of all this happens. */
export interface WantedPart extends Sum { readonly to: Uint8Array }
/** Something that a contract is told, line by line, and whether that is by its own words (`told`). `first`: what it begins with. `brings`: what it alone is shown. */
export interface ToldPart { readonly part: 'first' | 'input' | 'brings'; readonly lines: readonly ToldLine[]; readonly named: boolean }
/**
 * What a contract whose words nobody knows could let go here. That is the book's to say and not the contract's: only what the deal names as its own, or what it makes of an asset
 * that it issues (`made`), only to those whom the ask names, or destroyed, and no more than the ask allows. `most` null: all that it has of it, whatever that is then.
 */
export interface MayLeave { readonly of: Uint8Array; readonly most: bigint | null; readonly made: boolean; readonly to: readonly Uint8Array[] }
/** A statement by the words of the contracts `by`, which all run one program. `by` empty: none of them names its type, and it stands there as its bytes do. */
export interface Reading { readonly by: readonly Uint8Array[]; readonly lines: readonly ToldLine[]; readonly named: boolean }
/**
 * What somebody signed before that this rests on. `core` null: nobody gave it here. `kind`: the name of its type, where a contract that is asked says it. `readings`: as each contract that names
 * the type reads it, since none may say for another what it means. Null: it can't be read.
 */
export interface StatedPart { readonly digest: string; readonly core: StatementCore | null; readonly kind: string | null; readonly readings: readonly Reading[] | null }
/** What a deal has only the hash of. */
export interface Beside { readonly brings?: readonly Uint8Array[]; readonly statements?: readonly SignedStatement[] }
/** A contract that is asked. */
export interface AskedPart {
  readonly at: Uint8Array
  readonly program: Uint8Array
  /** It begins here. */
  readonly begins: boolean
  /** What it begins with, where that is an account that several decide about. */
  readonly opening: AccountOpening | null
  /** What is wanted of it, where it is such an account. */
  readonly wish: AccountWish | null
  /** What it begins with, where that is an account for something set aside (Spec 17 §2): what goes there leaves it only so. */
  readonly terms: Terms | null
  /** What is wanted of an account for something set aside. */
  readonly takes: TermsAsk | null
  /** Optional per-asset spend ceiling declared on this ask (Spec 18 §6). */
  readonly maxGives: readonly GivesCap[] | null
  /** Explicit signer scope (Spec 18 §6), or null if all transaction signers are visible to this ask. */
  readonly forSigners: readonly Uint8Array[] | null
  /** Whether any of `who`'s signatures speak to this ask. */
  readonly speaksToMe: boolean
  /** Verified laws known for this ask's program (`Known.lawsOf`, Spec 17 §4 & Spec 28 §13.9). */
  readonly laws: readonly LawDescription[]
  /**
   * All that a contract is told of which this review knows nothing. Each contract is told what all others in the deal are asked, so beside one of those, what accounts are asked is here too, as its
   * bytes stand. Null: some of that can't be read, or nobody here shows it (`Known.wordsOf`).
   */
  readonly told: readonly ToldPart[] | null
  /** The words of its module, where it has some. */
  readonly words: ContractWords | null
  /** What it could let go, where this review can't read its program. */
  readonly mayLeave: readonly MayLeave[]
}
export interface IntentReview {
  /** All that moves, as far as the deal and the words of accounts say. */
  readonly lines: readonly Line[]
  /**
   * What leaves this person, net of what returns to them. A unit of a collection is an asset by itself (`unitAsset`). What they set aside has left their account,
   * on the terms that its ask says.
   */
  readonly gives: readonly Sum[]
  /** What comes to them. */
  readonly receives: readonly Sum[]
  /** What somebody has to get at least from others, whoever that is. */
  readonly wants: readonly WantedPart[]
  /** What goes from one to another, one entry a give, but for what comes to this person from others. From one account of theirs to another is here too. */
  readonly pays: readonly (Sum & { readonly from: Uint8Array | null; readonly to: Uint8Array })[]
  readonly asks: readonly AskedPart[]
  /** What is made of assets here, and what is destroyed. */
  readonly makes: readonly Sum[]
  readonly destroys: readonly Sum[]
  /** The statements that it relies on. */
  readonly statements: readonly StatedPart[]
  /** Whom it freezes in what, or releases, on the word of those who signed for the asset's freezer. */
  readonly freezes: readonly Freeze[]
  /** It announces the money book that the ledger's rules name, which takes the place of the one that stands now. */
  readonly book: boolean
  /** The hash of the only rules that it is good under. Null: a change of the rules leaves it good. */
  readonly rules: Uint8Array | null
  readonly concerns: readonly Concern[]
}
/** What a device knows of the ledger that a deal names. */
export interface Known {
  /** Whether a program is that of accounts about which several decide (`account.ts`), whose words can be read. */
  isAccount(program: Uint8Array): boolean
  /** Whether it is that of accounts for something set aside (`terms.ts`), whose first words say how it may leave. */
  isTerms(program: Uint8Array): boolean
  /** Optional lookup of verified laws pinned for a program (Spec 17 §4, Spec 28 §13.9). */
  lawsOf?(program: Uint8Array): readonly LawDescription[]
  /**
   * The words in a program's module (`wordsOf`), or null where it has none. **Whoever gives this shows somebody every line of `AskedPart.told` and all of `mayLeave`**: then a contract
   * that nobody here has heard of is no concern.
   */
  wordsOf?(program: Uint8Array): ContractWords | null
}

/** What `ask` could let go (`MayLeave`), by the deal alone. */
export function mayLeave(deal: Pick<Deal, 'from'>, { at, pays, maxGives }: Pick<Ask, 'at' | 'pays' | 'maxGives'>): readonly MayLeave[] {
  const out = new Map<string, MayLeave>()
  for (const s of deal.from) {
    if (s.kind === 'account' && !equalBytes(s.owner, at)) continue
    const of = s.kind === 'account' ? s.resourceId : suppliedAsset(s), made = s.kind === 'supply', to = pays.filter(p => equalBytes(p.of, of)).map(p => p.to)
    out.set(`${made} ${toHex(of)}`, { of, made, to, most: maxGives === null ? null : maxGives.find(c => equalBytes(c.of, of))?.max ?? 0n })
  }
  return [...out.values()].filter(l => l.most !== 0n)
}
/** Which of these is `hash`, by what `hashOf` says. */
const byHash = <T>(all: readonly T[], hash: Uint8Array, hashOf: (x: T) => Uint8Array): T | undefined => all.find(x => equalBytes(hashOf(x), hash))

/** Whose it was. */
export const ownerOf = (l: Line): Uint8Array | null => l.from.kind === 'made' ? null : l.from.owner
/** What some lines come to for one person, who may have several accounts: what leaves them, and what comes to them. */
export function sheet(lines: readonly Line[], self: readonly Uint8Array[]): { readonly gives: readonly Sum[]; readonly receives: readonly Sum[] } {
  const me = (p: Uint8Array | null) => !!p && self.some(x => equalBytes(x, p))
  const moves = lines.map((l): Move => ({ what: toHex(l.resourceId), was: me(ownerOf(l)), is: me(l.to), amount: l.amount }))
  // Each asset of a line is here, and here once (`assetsOf`)
  const sums = assetsOf(moves).map(what => ({ resourceId: fromHex(what), amount: net(moves, what) }))
  const side = (sign: bigint): Sum[] => sums.map(({ resourceId, amount }) => ({ resourceId, amount: amount * sign })).filter(s => s.amount > 0n)
  return { gives: side(-1n), receives: side(1n) }
}

/** `who` is the person: their key, and any other account that is known to be theirs alone, such as the one their devices share. */
export function reviewIntent({ deal, own, brings = [], statements = [] }: Signable & Beside, who: Uint8Array | readonly Uint8Array[], find: Known): IntentReview {
  const concerns: Concern[] = [], self = who instanceof Uint8Array ? [who] : who, me = (p: Uint8Array | null) => !!p && self.some(x => equalBytes(x, p))
  const sources = deal.from.map((s): { from: Origin; resourceId: Uint8Array } =>
    s.kind === 'supply' ? { from: { kind: 'made' }, resourceId: suppliedAsset(s) } : { from: { kind: 'account', owner: s.owner }, resourceId: s.resourceId })
  const isKnown = (program: Uint8Array) => find.isAccount(program) || find.isTerms(program), beside = !!find.wordsOf && deal.asks.some(a => !isKnown(a.program))
  const asks = deal.asks.map((a, i): AskedPart => {
    const speaksToMe = a.forSigners === null ? deal.signers.some(s => me(s)) : a.forSigners.some(s => me(s))
    const reads = <T>(of: boolean, codec: { decode(bytes: Uint8Array): T }, bytes: Uint8Array | null | undefined): T | null => {
      if (bytes && of) try { return codec.decode(bytes) } catch { /* Nothing its program would do */ }
      return null
    }
    const account = find.isAccount(a.program)
    const opening = reads(account, AccountOpening, a.first?.input), wish = reads(account, AccountWish, a.input)
    const aside = find.isTerms(a.program), terms = reads(aside, Terms, a.first?.input), takes = reads(aside, TermsAsk, a.input)
    const laws = find.lawsOf ? find.lawsOf(a.program) : []
    const words = !account && !aside && find.wordsOf ? find.wordsOf(a.program) : null
    const parts = (): readonly ToldPart[] | null => {
      if (!find.wordsOf) return null
      const out: ToldPart[] = [], add = (part: ToldPart['part'], bytes: Uint8Array | undefined, shapes: readonly Shape[]): boolean => {
        const fits = shapes.find(shape => bytes && told(words, shape, bytes)) ?? null, is = bytes && toldOrRaw(words, fits, bytes)
        if (is) out.push({ part, ...is })
        return !!is
      }
      return ((account || aside) && !beside || (a.first === null || add('first', a.first.input, words ? [words.first] : [])) && (a.input === null || add('input', a.input, words ? [words.input] : [])))
        && (a.brings === null || add('brings', byHash(brings, a.brings, sha256), words?.brings ?? [])) ? out : null
    }
    const its = parts(), isMine = me(a.at)
    // What those two programs can't read they would refuse, so lines of it are no answer there
    if (isUnreadConcern(!account && !aside && its !== null, a.first !== null, opening !== null, terms !== null, a.input !== null, wish !== null, takes !== null, its === null && (beside || a.brings !== null))) concerns.push({ kind: isMine ? 'unknown-program' : 'unknown-contract', ask: i })
    const given = wish && 'rights' in wish ? wish.rights : wish?.kind === 'pass' ? [wish.right] : []
    const rights = !isMine || !speaksToMe ? [] : [...opening?.rights ?? [], ...given]
    for (const { id, terms: t } of rights) {
      if (t.total === null && t.period === null) concerns.push({ kind: 'unlimited-right', ask: i, right: toHex(id) })
      // Whatever it reserves into has what was reserved
      if (t.holds && !find.isTerms(t.holds.program)) concerns.push({ kind: 'unknown-program', ask: i })
    }
    if (terms && me(terms.owner)) {
      const open = !terms.takers && !terms.to && !terms.price
      let openAs = false
      for (let f = terms.price?.as ?? null; f !== null; f = f.price?.as ?? null) {
        if (!f.payer && !f.takers && !f.to && !f.price) { openAs = true; break }
      }
      if (open || openAs) concerns.push({ kind: 'for-anybody', ask: i })
    }
    if (takes) {
      const to = a.pays
      const fromIts = deal.from.filter(s => s.kind === 'account' && equalBytes(s.owner, a.at))
      if (isTermsAmbiguous(
        to.map(p => toHex(p.of)),
        to.map(p => toHex(p.to)),
        fromIts.map(s => toHex(s.resourceId)),
        takes.kind === 'back',
        takes.kind === 'take' ? takes.parts.map(part => toHex(part.to)) : [],
      )) concerns.push({ kind: 'ambiguous-terms', ask: i })
    }
    return { at: a.at, program: a.program, begins: a.first !== null, opening, wish, terms, takes, maxGives: a.maxGives, forSigners: a.forSigners, speaksToMe, laws, told: its, words, mayLeave: account || aside ? [] : mayLeave(deal, a) }
  })
  /** What each program that is asked calls the types of statements, by the hash that a type is. */
  const typesOf = new Map<string, { readonly by: Uint8Array[]; readonly words: ContractWords; readonly names: ReadonlyMap<string, readonly [string, Shape]> }>()
  if (deal.statements.length > 0) for (const { at, program, words } of asks) {
    if (!words) continue
    const key = toHex(program), known = typesOf.get(key)
    if (known) known.by.push(at)
    else typesOf.set(key, { by: [at], words, names: new Map([...words.statements].map(([kind, shape]) => [toHex(statementType(kind)), [kind, shape]])) })
  }
  const stated = (hash: Uint8Array): StatedPart => {
    const core = byHash(statements, hash, s => statementDigest(s.core))?.core ?? null, digest = toHex(hash)
    if (!core) return { digest, core, kind: null, readings: null }
    const type = toHex(core.typeId), those = [...typesOf.values()].filter(t => t.names.has(type))
    const readings = those.length === 0 ? [{ by: [], is: toldOrRaw(null, null, core.payload) }] : those.map(({ by, words, names }) => ({ by, is: toldOrRaw(words, names.get(type)![1], core.payload) }))
    return { digest, core, kind: those[0]?.names.get(type)![0] ?? null, readings: readings.some(r => !r.is) ? null : readings.map(({ by, is }) => ({ by, ...is! })) }
  }
  const sourceRefs: SourceRef[] = sources.map(s => ({
    made: s.from.kind === 'made',
    owner: s.from.kind === 'made' ? '' : toHex(s.from.owner),
    asset: toHex(s.resourceId),
  }))
  const giveRefs: GiveRef[] = [...deal.gives, ...asks.flatMap(({ wish }) => wish && 'gives' in wish ? wish.gives : [])].map((g): GiveRef => ({
    fromIdx: g.from,
    amount: g.amount,
    toAccount: g.to.kind === 'account',
    toOwner: g.to.kind === 'account' ? toHex(g.to.owner) : '',
  }))
  // What an account under terms is asked to let go: the parts of a take, or what goes back to its owner, who is whom its ask may pay
  const letsGo = ({ at, takes }: AskedPart, i: number): LineRef[] => {
    const to = deal.asks[i]!.pays
    if (!takes || !to[0]) return []
    const parts = takes.kind === 'take' ? takes.parts : [{ to: to[0].to, amount: takes.amount }]
    return parts.map(p => ({ made: false, owner: toHex(at), asset: toHex(to[0]!.of), toAccount: true, toOwner: toHex(p.to), amount: p.amount }))
  }
  // The signers' first, and then what each account is told to let go, as the kernel has them (proved in `review-core.ts`)
  const lineRefs: LineRef[] = [...extractGiveLines(sourceRefs, giveRefs), ...asks.flatMap(letsGo)]
  const toLine = (r: LineRef): Line => ({
    from: r.made ? { kind: 'made' } : { kind: 'account', owner: fromHex(r.owner) },
    resourceId: fromHex(r.asset),
    amount: r.amount,
    to: r.toAccount ? fromHex(r.toOwner) : null,
  })
  const lines = lineRefs.map(toLine)
  const selfHex = self.map(toHex)
  const sum = ({ resourceId, amount }: Sum): Sum => ({ resourceId, amount })
  const wants = [...deal.wants, ...asks.flatMap(a => a.wish?.kind === 'act' ? a.wish.wants : [])]
    .map(w => ({ to: w.to, resourceId: w.of, amount: w.amount }))
  return {
    lines, ...sheet(lines, self), wants,
    pays: filterOutgoingPays(lineRefs, selfHex).map(l => ({ from: l.made ? null : fromHex(l.owner), to: fromHex(l.toOwner), resourceId: fromHex(l.asset), amount: l.amount })),
    asks, makes: lines.filter(l => l.from.kind === 'made').map(sum), destroys: lines.filter(l => !l.to).map(sum), statements: deal.statements.map(stated), freezes: own.freezes, book: own.book, rules: own.rules, concerns,
  }
}
