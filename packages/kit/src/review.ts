import { equalBytes, fromHex, suppliedAsset, toHex, type Freeze, type GivesCap, type Goes, type LaidRow, type Laying, type RowTerms } from '@chronolog-ledger/core'
import { AccountOpening, AccountWish } from './account.js'
import type { Sum } from './accounts.js'
import { idOf, type Signable } from './intent.js'
import { assetsOf, net, type Move } from './sums.js'

/**
 * What a deal does, to show before somebody's key signs it. An app must call this on the very deal that is about to be signed, not on the plan it built it from. It reads the
 * deal and the rows it names; whether the ledger accepts it is the kernel's to say.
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
  /** A row that was laid is not known here, so this review is missing something. */
  | { readonly kind: 'unknown-row'; readonly rowId: string }
  /** An account of this person is asked by a program that this review cannot read, so it may let go whatever lies there. */
  | { readonly kind: 'unknown-program'; readonly ask: number }
  /** This person lays something out that anybody can have for nothing. */
  | { readonly kind: 'for-anybody'; readonly take: number }
  /** Somebody gets to take from an account of this person without a limit on how much. */
  | { readonly kind: 'unlimited-right'; readonly ask: number; readonly right: string }
/** Where something comes from: what somebody has free, a row that was laid, or nowhere, since it is made here. */
export type Origin = { readonly kind: 'free' | 'laid'; readonly owner: Uint8Array } | { readonly kind: 'made' }
/** So much of it goes from there to there. */
export interface Line extends Sum {
  readonly from: Origin
  /** Null: it is destroyed. */
  readonly to: Uint8Array | null
  /** The terms it lies under then. Null: it is `to`'s, with nothing attached. */
  readonly laid: Laying | null
}
/** Something that is laid under terms (Spec 17 §2). `from`: whose it was, null if it is made here. */
export interface LaidPart extends Sum { readonly owner: Uint8Array; readonly from: Uint8Array | null; readonly laid: Laying }
/** What somebody has to get from others, or nothing of all this happens. `form`: the terms under which they take it, null if it has to be free. */
export interface WantedPart extends Sum { readonly to: Uint8Array; readonly form: RowTerms | null }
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
  /** Optional per-asset spend ceiling declared on this ask (Spec 18 §6). */
  readonly maxGives: readonly GivesCap[] | null
  /** Explicit signer scope (Spec 18 §6), or null if all transaction signers are visible to this ask. */
  readonly forSigners: readonly Uint8Array[] | null
  /** Whether any of `who`'s signatures speak to this ask. */
  readonly speaksToMe: boolean
}
export interface IntentReview {
  /** All that moves, as far as the deal and the words of accounts say. */
  readonly lines: readonly Line[]
  /**
   * What leaves this person, net of what returns to them free. A unit of a collection is an asset by itself (`unitAsset`). What they lay under terms is still theirs,
   * and so it is in `lays` and not here.
   */
  readonly gives: readonly Sum[]
  /** What comes to them free. What somebody attached terms to is in `lays`: it may be gone again tomorrow. */
  readonly receives: readonly Sum[]
  /** What they get at least from others. */
  readonly wants: readonly WantedPart[]
  /** What goes from one to another, one entry a take, but for what comes to this person from others. From one account of theirs to another is here too. */
  readonly pays: readonly (Sum & { readonly from: Uint8Array | null; readonly to: Uint8Array })[]
  /** Whatever lies under terms afterwards. */
  readonly lays: readonly LaidPart[]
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
  row(rowId: Uint8Array): LaidRow | null | undefined
  /** Whether a program is that of accounts about which several decide (`account.ts`), whose words can be read. */
  isAccount(program: Uint8Array): boolean
}

const same = (a: Uint8Array | null, b: Uint8Array | null) => a === b || !!a && !!b && equalBytes(a, b)
/** Whose it was. */
export const ownerOf = (l: Line): Uint8Array | null => l.from.kind === 'made' ? null : l.from.owner
/** What some lines come to for one person, who may have several accounts: what leaves them, and what comes to them free. */
export function sheet(lines: readonly Line[], self: readonly Uint8Array[]): { readonly gives: readonly Sum[]; readonly receives: readonly Sum[] } {
  const me = (p: Uint8Array | null) => !!p && self.some(x => equalBytes(x, p))
  const moves = lines.map((l): Move => {
    const was = me(ownerOf(l))
    // What they lay for themselves stays theirs. What somebody else laid for them isn't theirs to count on
    return { what: toHex(l.resourceId), was, is: me(l.to) && (l.laid === null || was), amount: l.amount }
  })
  // Each asset of a line is here, and here once (`assetsOf`)
  const sums = assetsOf(moves).map(what => ({ resourceId: fromHex(what), amount: net(moves, what) }))
  const side = (sign: bigint): Sum[] => sums.map(({ resourceId, amount }) => ({ resourceId, amount: amount * sign })).filter(s => s.amount > 0n)
  return { gives: side(-1n), receives: side(1n) }
}

/** `who` is the person: their key, and any other account that is known to be theirs alone, such as the one their devices share. */
export function reviewIntent({ deal, own }: Signable, who: Uint8Array | readonly Uint8Array[], find: Known): IntentReview {
  const concerns: Concern[] = [], self = who instanceof Uint8Array ? [who] : who, me = (p: Uint8Array | null) => !!p && self.some(x => equalBytes(x, p))
  const rows = deal.rows.map((r): { from: Origin; resourceId: Uint8Array } | null => {
    if (r.kind === 'supply') return { from: { kind: 'made' }, resourceId: suppliedAsset(r) }
    if (r.kind === 'balance') return { from: { kind: 'free', owner: r.owner }, resourceId: r.resourceId }
    const row = find.row(r.rowId)
    if (!row) concerns.push({ kind: 'unknown-row', rowId: toHex(r.rowId) })
    return row ? { from: { kind: 'laid', owner: row.owner }, resourceId: row.resourceId } : null
  })
  const asks = deal.asks.map((a, i): AskedPart => {
    const speaksToMe = a.forSigners === null ? deal.signers.some(s => me(s)) : a.forSigners.some(s => me(s))
    const reads = <T>(codec: { decode(bytes: Uint8Array): T }, bytes: Uint8Array | null | undefined): T | null => {
      if (bytes && find.isAccount(a.program)) try { return codec.decode(bytes) } catch { /* Nothing its program would do */ }
      return null
    }
    const opening = reads(AccountOpening, a.first?.input), wish = reads(AccountWish, a.input)
    if ((a.first && !opening || a.input !== null && !wish) && me(a.at) && speaksToMe) concerns.push({ kind: 'unknown-program', ask: i })
    const given = wish && 'rights' in wish ? wish.rights : wish?.kind === 'pass' ? [wish.right] : []
    const rights = !me(a.at) || !speaksToMe ? [] : [...opening?.rights ?? [], ...given]
    for (const { id, terms: t } of rights) if (t.total === null && t.period === null) concerns.push({ kind: 'unlimited-right', ask: i, right: toHex(id) })
    return { at: a.at, program: a.program, begins: a.first !== null, opening, wish, maxGives: a.maxGives, forSigners: a.forSigners, speaksToMe }
  })
  const lineOf = (t: { row: number; amount: bigint; to: Goes; laid: Laying | null }): Line[] => {
    const row = rows[t.row]
    return row ? [{ ...row, amount: t.amount, to: t.to.kind === 'one' ? t.to.principalId : null, laid: t.laid }] : []
  }
  deal.takes.forEach(({ row, laid }, take) => {
    const from = rows[row]?.from
    if (laid && from && from.kind !== 'made' && me(from.owner) && !laid.terms.by && !laid.terms.only && !laid.terms.least) concerns.push({ kind: 'for-anybody', take })
  })
  // The signers' first, and then what each account is told to let go, as the kernel has them
  const lines = [...deal.takes, ...asks.flatMap(({ wish }) => wish && 'gives' in wish ? wish.gives : [])].flatMap(lineOf)
  const sum = ({ resourceId, amount }: Sum): Sum => ({ resourceId, amount })
  const wants = [...deal.wants.filter(w => me(w.to)), ...asks.flatMap(a => a.wish?.kind === 'act' ? a.wish.wants.filter(w => me(w.to)) : [])]
    .map(w => ({ to: w.to, resourceId: w.of, amount: w.amount, form: w.form }))
  return {
    lines, ...sheet(lines, self), wants,
    pays: lines.flatMap(l => l.to && !same(ownerOf(l), l.to) && (!me(l.to) || me(ownerOf(l))) ? [{ from: ownerOf(l), to: l.to, ...sum(l) }] : []),
    lays: lines.flatMap(l => l.to && l.laid ? [{ ...sum(l), owner: l.to, from: ownerOf(l), laid: l.laid }] : []),
    asks, makes: lines.filter(l => l.from.kind === 'made').map(sum), destroys: lines.filter(l => !l.to).map(sum), statements: deal.statements.map(toHex), freezes: own.freezes, book: own.book, rules: own.rules, concerns,
  }
}
