import { equalBytes, fromHex, suppliedAsset, toHex, type Freeze, type GivesCap } from '@chronolog-ledger/core'
import { AccountOpening, AccountWish } from './account.js'
import type { Sum } from './accounts.js'
import type { Signable } from './intent.js'
import type { LawDescription } from './laws.js'
import { assetsOf, net, type Move } from './sums.js'
import { extractGiveLines, filterOutgoingPays, isTermsAmbiguous, isUnknownProgramConcern, type GiveRef, type LineRef, type SourceRef } from './review-core.js'
import { Terms, TermsAsk } from './terms.js'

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
  /** An account of this person is asked by a program that this review cannot read, so it may let go whatever lies there. */
  | { readonly kind: 'unknown-program'; readonly ask: number }
  /**
   * This person's signature speaks to somebody else's contract, by a program that this review cannot read. Nothing leaves their account by it, and what they agree to
   * there stands in none of the lines. An ask that isn't meant to hear them says so with `forSigners`.
   */
  | { readonly kind: 'speaks-to-unknown'; readonly ask: number }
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
  /** What they get at least from others. */
  readonly wants: readonly WantedPart[]
  /** What goes from one to another, one entry a give, but for what comes to this person from others. From one account of theirs to another is here too. */
  readonly pays: readonly (Sum & { readonly from: Uint8Array | null; readonly to: Uint8Array })[]
  readonly asks: readonly AskedPart[]
  /** What is made of assets here, and what is destroyed. */
  readonly makes: readonly Sum[]
  readonly destroys: readonly Sum[]
  /** Digests (hex) of statements it relies on. */
  readonly statements: readonly string[]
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
}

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
export function reviewIntent({ deal, own }: Signable, who: Uint8Array | readonly Uint8Array[], find: Known): IntentReview {
  const concerns: Concern[] = [], self = who instanceof Uint8Array ? [who] : who, me = (p: Uint8Array | null) => !!p && self.some(x => equalBytes(x, p))
  const sources = deal.from.map((s): { from: Origin; resourceId: Uint8Array } =>
    s.kind === 'supply' ? { from: { kind: 'made' }, resourceId: suppliedAsset(s) } : { from: { kind: 'account', owner: s.owner }, resourceId: s.resourceId })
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
    const boundedByLaw = !account && !aside && laws.length > 0 && a.maxGives !== null
    if (isUnknownProgramConcern(boundedByLaw, a.first !== null, opening !== null, terms !== null, a.input !== null, wish !== null, takes !== null, me(a.at), speaksToMe)) {
      concerns.push({ kind: 'unknown-program', ask: i })
    } else if (!me(a.at) && speaksToMe && !boundedByLaw && (a.first !== null && !opening && !terms || a.input !== null && !wish && !takes)) {
      concerns.push({ kind: 'speaks-to-unknown', ask: i })
    }
    const given = wish && 'rights' in wish ? wish.rights : wish?.kind === 'pass' ? [wish.right] : []
    const rights = !me(a.at) || !speaksToMe ? [] : [...opening?.rights ?? [], ...given]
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
    return { at: a.at, program: a.program, begins: a.first !== null, opening, wish, terms, takes, maxGives: a.maxGives, forSigners: a.forSigners, speaksToMe, laws }
  })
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
  const wants = [...deal.wants.filter(w => me(w.to)), ...asks.flatMap(a => a.wish?.kind === 'act' ? a.wish.wants.filter(w => me(w.to)) : [])]
    .map(w => ({ to: w.to, resourceId: w.of, amount: w.amount }))
  return {
    lines, ...sheet(lines, self), wants,
    pays: filterOutgoingPays(lineRefs, selfHex).map(l => ({ from: l.made ? null : fromHex(l.owner), to: fromHex(l.toOwner), resourceId: fromHex(l.asset), amount: l.amount })),
    asks, makes: lines.filter(l => l.from.kind === 'made').map(sum), destroys: lines.filter(l => !l.to).map(sum), statements: deal.statements.map(toHex), freezes: own.freezes, book: own.book, rules: own.rules, concerns,
  }
}
