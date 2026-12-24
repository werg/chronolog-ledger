import { equalBytes, suppliedAsset, thingId, toHex, txId, type Goes, type IntentBody, type LaidRow, type Laying } from '@chronolog-ledger/core'
import { AccountWish } from './account.js'
import type { Sum } from './accounts.js'

/**
 * What an intent does to one person, to show before their key signs it. A page has no signing prompt of its own, so an app must call this on the intent it is about
 * to sign, not on the plan it built it from. It reads the intent and the rows it names; whether the ledger accepts it is the kernel's to say.
 *
 * What is in it is the most that can leave them, since nothing does without their word, and `wants` the least they get. What a program answers can only add to
 * that. An app should not offer to sign while there are `concerns` it cannot explain.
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
/** Something that is laid under terms (Spec 17 §2). */
export interface LaidPart extends Sum { readonly owner: Uint8Array; readonly laid: Laying }
/** A thing that is asked. */
export interface AskedPart { readonly thing: Uint8Array; readonly program: Uint8Array; /** It begins here. */ readonly begins: boolean; /** Where it is an account that several decide about. */ readonly wish: AccountWish | null }
export interface IntentReview {
  /**
   * What leaves this person, net of what returns to them. A unit of a collection is an asset by itself (`unitAsset`). What they lay under terms is still theirs,
   * and so it is in `lays` and not here.
   */
  readonly gives: readonly Sum[]
  readonly receives: readonly Sum[]
  /** What they get at least from others, or nothing of all this happens. */
  readonly wants: readonly Sum[]
  /** What others get, one entry a take, whoever it comes from. */
  readonly pays: readonly (Sum & { readonly to: Uint8Array })[]
  /** What this person, or a thing, puts under terms, and what they get under terms of others. */
  readonly lays: readonly LaidPart[]
  readonly asks: readonly AskedPart[]
  /** What is made of assets here, and what is destroyed. */
  readonly makes: readonly Sum[]
  readonly destroys: readonly Sum[]
  /** Digests (hex) of statements it relies on, and ids (hex) of what it uses of other ledgers. */
  readonly statements: readonly string[]
  readonly imports: readonly string[]
  readonly concerns: readonly Concern[]
}
/** What a device knows of the ledger that an intent names. */
export interface Known {
  row(rowId: Uint8Array): LaidRow | null | undefined
  /** Whether a program is that of accounts about which several decide (`account.ts`), whose words can be read. */
  isAccount(program: Uint8Array): boolean
}

/** `who` is the person: their key, and any other account that is theirs, such as the one their devices share. */
export function reviewIntent(body: IntentBody, who: Uint8Array | readonly Uint8Array[], find: Known): IntentReview {
  const net = new Map<string, bigint>(), ids = new Map<string, Uint8Array>(), concerns: Concern[] = []
  const count = ({ resourceId, amount }: Sum, sign: bigint) => { const k = toHex(resourceId); ids.set(k, resourceId); net.set(k, (net.get(k) ?? 0n) + sign * amount) }
  const self = who instanceof Uint8Array ? [who] : who, me = (p: Uint8Array) => self.some(x => equalBytes(x, p)), tx = txId(body)
  const pays: (Sum & { to: Uint8Array })[] = [], lays: LaidPart[] = [], makes: Sum[] = [], destroys: Sum[] = []
  const rows = body.rows.map(r => {
    if (r.kind === 'supply') return { owner: null, resourceId: suppliedAsset(r) }
    if (r.kind === 'balance') return r
    const row = find.row(r.rowId)
    if (!row) concerns.push({ kind: 'unknown-row', rowId: toHex(r.rowId) })
    return row ?? null
  })
  const asks = body.asks.map((a, i): AskedPart => {
    const thing = a.thing ?? thingId(tx, i)
    let wish: AccountWish | null = null
    if (find.isAccount(a.program)) try { wish = AccountWish.decode(a.input) } catch { /* Nothing its program would do */ }
    if (!wish && me(thing)) concerns.push({ kind: 'unknown-program', ask: i })
    const rights = !wish || !a.thing || !me(thing) ? [] : 'rights' in wish ? wish.rights : wish.kind === 'pass' ? [wish.right] : []
    for (const { id, terms: t } of rights) if (t.total === null && t.period === null) concerns.push({ kind: 'unlimited-right', ask: i, right: toHex(id) })
    return { thing, program: a.program, begins: !a.thing, wish }
  })
  const own = (t: { row: number; amount: bigint; to: Goes; laid: Laying | null }, take: number | null) => {
    const row = rows[t.row]
    if (!row) return
    const sum = { resourceId: row.resourceId, amount: t.amount }, { owner } = row, to = t.to.kind === 'one' ? t.to.principalId : t.to.kind === 'ask' ? asks[t.to.index]!.thing : null
    if (!owner) makes.push(sum)
    if (!to) destroys.push(sum)
    if (owner && me(owner)) count(sum, -1n)
    if (to && me(to)) count(sum, 1n)
    else if (to && !(owner && equalBytes(owner, to))) pays.push({ to, ...sum })
    if (to && t.laid) lays.push({ ...sum, owner: to, laid: t.laid })
    if (take !== null && t.laid && owner && me(owner) && !t.laid.terms.by && !t.laid.terms.only && !t.laid.terms.least) concerns.push({ kind: 'for-anybody', take })
  }
  body.takes.forEach(own)
  for (const { wish } of asks) if (wish && 'gives' in wish) for (const g of wish.gives) own(g, null)
  const wants = [...body.wants.filter(w => me(w.to)), ...asks.flatMap(a => a.wish?.kind === 'act' && me(a.thing) ? a.wish.wants : [])].map(w => ({ resourceId: w.of, amount: w.amount }))
  const side = (sign: bigint): Sum[] => [...net].filter(([, n]) => n * sign > 0n).map(([k, n]) => ({ resourceId: ids.get(k)!, amount: n * sign }))
  return { gives: side(-1n), receives: side(1n), wants, pays, lays, asks, makes, destroys, statements: body.statements.map(toHex), imports: body.imports.map(x => toHex(x.id)), concerns }
}
