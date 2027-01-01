import {
  accountId, BookConfig, BookInput, codec, compareBytes, equalBytes, onceUntil, Own, ownHash, ownPart, Payload, principalId, sha256, shownSize, sigPayload, signMLDSA65Sync, statementDigest, suppliedAsset, Told, toHex, txId,
  type Ask, type Begins, type Below, type BookOf, type NeedsBelow, type Deal, type Definition, type Freeze, type Give, type GivesCap, type Once, type Pays, type ShownPart, type SignedStatement, type Source, type StateKey, type StatementCore, type SupplyOf, type To, type Want,
} from '@chronolog-ledger/core'

export interface LedgerId { readonly logId: Uint8Array; readonly domainId: string }
export interface LedgerTerms extends LedgerId {
  /** The most fuel one transition of it may count (`WalletLedger.bound`), by the binding in force. */
  readonly maxFuel: bigint
  /** The money book that its rules ask, by the binding in force. */
  readonly book: Pick<BookOf, 'program' | 'config'>
  /** Another money book is announced and this one stands until then, so that an entry has to say which it means. */
  readonly changing?: boolean
  /** Whoever enters it, for a plan that nobody signs and no thing decides about. */
  readonly author?: Uint8Array | null
}

/** An account with a program, by its id, with the program that its asker has agreed to: one that has another by then refuses. */
export interface Contract { readonly at: Uint8Array; readonly program: Uint8Array }
/**
 * An account that begins where it is asked, told `input`. Its id is the hash of the program, `salt` and `input`, so it can be paid and named before, and whoever
 * begins it chooses nothing in it. `salt` sets two equal ones apart: whoever wants two tries to come to one account derives it, and puts the log's id into
 * it unless it should be the same account on every ledger.
 */
export function newContract(program: Uint8Array, input: Uint8Array, salt: Uint8Array = crypto.getRandomValues(new Uint8Array(32))): Contract & { readonly first: Begins; readonly input: null } {
  return { at: accountId({ program, salt, input }), program, first: { salt, input }, input: null }
}
/** What a contract lets go and must get, as the plan it stands in has it. */
export interface Moves { readonly gives: readonly Give[]; readonly wants: readonly Want[] }
/** A contract that is asked in a plan. Every place that names the same one means one question. */
export interface Asking extends Contract {
  /** It begins here (`newContract`). */
  readonly first?: Begins | null
  /** What is wanted of it, in its program's words. For a program that is told what to let go, made of that. Null: it begins and that is all. */
  readonly input: Uint8Array | null | ((moves: Moves) => Uint8Array)
  /** Bytes that it alone is shown. The deal has just their hash. */
  readonly brings?: Uint8Array | null
  /** Rows of other accounts' states that it is shown. Its own it reads itself. */
  readonly reads?: readonly StateKey[]
  /** Who signs for this (added to `Deal.signers`). */
  readonly signers?: readonly Uint8Array[]
  /** Optional per-asset spend ceiling (Spec 18 §6): caps the total outgoing gives of this ask per asset. */
  readonly maxGives?: readonly GivesCap[] | null
  /** When true and `maxGives` is omitted, automatically caps outgoing gives to the exact per-asset totals of this ask's `gives` (when each total < 2^128 and ≤ 16 assets). */
  readonly capByMoves?: boolean
  /** Optional explicit signer scope (Spec 18 §6): restrict `Mine.signers` for this ask to these signers alone. */
  readonly forSigners?: readonly Uint8Array[] | null
  /** Others that are asked before it, since it goes by their word. */
  readonly after?: readonly Asking[]
  /** Its program takes the mark of what the plan carries out (`once`), since those speak here who decide everything about it. */
  readonly decides?: boolean
  /** What it gives pays for nothing that is asked for whoever gets it (`Taking.owed`). */
  readonly owes?: boolean
  /** What has to move so that it says yes, such as the unit of a key. */
  readonly shows?: readonly Giving[]
  /** Where the program decides what it lets go: where that may come from, and whom it may pay in what. */
  readonly from?: readonly From[]
  readonly pays?: readonly Pays[]
  /** Programs that it asks in turn, such as those of its parts, or that judge what it is shown. Whoever enters it declares them. */
  readonly content?: readonly Uint8Array[]
}
/** Whose word something is on: that of a key, which signs, or of a contract, which is asked. */
export type Party = Uint8Array | Asking
const isKey = (p: Party): p is Uint8Array => p instanceof Uint8Array

/** What there is of an asset, or of one unit of a collection. */
export interface Supplied { readonly supply: Uint8Array; readonly unit?: Uint8Array }
/** What a deal gives from: an account in one asset, or what there isn't yet of an asset. */
export type From = { readonly owner: Uint8Array; readonly resourceId: Uint8Array } | Supplied
/** To somebody, to a contract that the plan asks, or back to the supply. */
export type Target = Uint8Array | Asking | Supplied
/** So much goes out of an account, on the word of whose it is, or is made, on that of the asset's issuer. */
export interface Giving {
  readonly from: { readonly owner: Party; readonly resourceId: Uint8Array } | (Supplied & { readonly by: Party })
  readonly amount: bigint
  readonly to: Target
  /** It is theirs already, such as what comes back to them: it arrives like any other money and pays for nothing that is asked for them. */
  readonly owed?: boolean
}
/** What `by` must get from others in all. */
export interface Wanting { readonly by: Party; readonly of: Uint8Array; readonly amount: bigint }

export interface IntentPlan {
  /** All carried out or none. */
  readonly gives?: readonly Giving[]
  readonly wants?: readonly Wanting[]
  /** Contracts that are asked for something else than what `gives` and `wants` say. */
  readonly asks?: readonly Asking[]
  /** Who signs beside those on whose word something is. */
  readonly signers?: readonly Uint8Array[]
  readonly statements?: readonly SignedStatement[]
  /** What Chronolog checked of other logs for this entry (used by `TestLedger` and local plans; on a live log Chronolog supplies it from `shown/<n>`). */
  readonly shown?: readonly ShownPart[]
  /** How many bytes it shows at most, where `shown` doesn't say it: on a live log `showsOf` tells it of what `showRows` gave. */
  readonly shows?: number
  readonly definitions?: readonly Definition[]
  /** Whom it freezes in an asset or releases, on the word of the asset's freezer. */
  readonly freezes?: readonly Freeze[]
  /**
   * What this carries out at most once, and until when it can be tried (`onceId`). The wallet makes one up for a plan that has none. Its mark lies with
   * `at`: somebody who signs, or a thing whose program takes it. By default the first thing that does (`decides`), or else the first who signs, or whoever enters it.
   */
  readonly once?: { readonly id?: Uint8Array; readonly at?: Uint8Array }
  readonly validFromMs?: bigint | null
  readonly validUntilMs?: bigint | null
  /** Good under these rules of the ledger alone, such as `rulesHash(ledger.rules)`, the ones in force. Otherwise a change of the rules leaves it good. */
  readonly rules?: Uint8Array | null
  /** It announces the money book that the rules name (`Own.book`). */
  readonly book?: boolean
}
/** A program that is asked, and what. */
export interface AskBelow { readonly program: Uint8Array; readonly config: Uint8Array; readonly input: Uint8Array }
/** What it says itself that it needs for that, all it asks in turn included, as Chronolog tells it (`LogSession.boundBelow`). An ask that gives less is refused. */
export type Needs = Pick<Below, 'fuel'> & NeedsBelow
export type NeedsOf = (below: AskBelow) => Needs
const asksNobody: NeedsOf = () => { throw new TypeError('intent: nothing says what the programs need that it asks') }

const supplyOf = ({ supply, unit }: Supplied): { kind: 'supply' } & SupplyOf => ({ kind: 'supply', resourceId: supply, unit: unit ?? null })
const sourceOf = (from: From): Source => 'supply' in from ? supplyOf(from) : { kind: 'account', owner: from.owner, resourceId: from.resourceId }
const nameOf = (from: From) => 'supply' in from ? 'supply' + toHex(from.supply) + toHex(from.unit ?? new Uint8Array()) : toHex(from.owner) + toHex(from.resourceId)
/** Whose word a give needs, and what it comes out of. */
const wordOf = ({ from }: Giving): Party => 'supply' in from ? from.by : from.owner
const fromOf = ({ from }: Giving): From => 'supply' in from ? from : { owner: isKey(from.owner) ? from.owner : from.owner.at, resourceId: from.resourceId }
const assetOf = (from: From): Uint8Array => 'supply' in from ? suppliedAsset(supplyOf(from)) : from.resourceId
const unique = <T>(all: readonly T[], name: (x: T) => string): T[] => [...new Map(all.map(x => [name(x), x])).values()]
/** A plan asks an account once, however often it names it. */
const same = (a: Asking, b: Asking) => equalBytes(a.at, b.at)
const twoQuestions = () => new TypeError('intent: a plan asks one account two things')
const sortCaps = (c: readonly { readonly of: Uint8Array; readonly max: bigint }[]) => [...c].sort((x, y) => { const a = toHex(x.of), b = toHex(y.of); return a < b ? -1 : a > b ? 1 : 0 })
const sameCaps = (a: readonly { readonly of: Uint8Array; readonly max: bigint }[], b: readonly { readonly of: Uint8Array; readonly max: bigint }[]): boolean => {
  if (a.length !== b.length) return false
  const sa = sortCaps(a), sb = sortCaps(b)
  return sa.every((x, i) => equalBytes(x.of, sb[i]!.of) && x.max === sb[i]!.max)
}
const sameKeys = (a: readonly Uint8Array[], b: readonly Uint8Array[]): boolean => {
  if (a.length !== b.length) return false
  const sa = a.map(toHex).sort(), sb = b.map(toHex).sort()
  return sa.every((x, i) => x === sb[i])
}
/**
 * One ask for all that names one account. A name that says no more than where it begins, or whose word is needed, goes with the one that says what is wanted. Two that want
 * something have to want the same: what is made of what moves is compared once that is known (`inputOf`), and bytes are one question only as the very same object.
 */
const merged = (all: readonly Asking[]): Asking => {
  const said = all.filter(a => a.input !== null), first = said[0] ?? all[0]!
  if (all.length === 1) return first
  if (all.some(a => !equalBytes(a.program, first.program))) throw twoQuestions()
  if (said.some(a => a !== first && (typeof a.input !== 'function' || typeof first.input !== 'function'))) throw twoQuestions()
  const firsts = all.flatMap(a => a.first ? [a.first] : [])
  if (firsts.some(f => !equalBytes(f.salt, firsts[0]!.salt) || !equalBytes(f.input, firsts[0]!.input))) throw twoQuestions()
  const brings = all.flatMap(a => a.brings != null ? [a.brings] : [])
  if (brings.some(b => !equalBytes(b, brings[0]!))) throw twoQuestions()
  const maxGives = all.flatMap(a => a.maxGives !== undefined ? [a.maxGives] : [])
  if (maxGives.some(m => (m === null) !== (maxGives[0] === null) || (m !== null && maxGives[0] !== null && !sameCaps(m, maxGives[0]!)))) throw twoQuestions()
  const forSigners = all.flatMap(a => a.forSigners != null ? [a.forSigners] : [])
  if (forSigners.some(s => !sameKeys(s, forSigners[0]!))) throw twoQuestions()
  return {
    ...first,
    first: firsts[0] ?? null,
    brings: brings[0] ?? null,
    ...(maxGives.length > 0 ? { maxGives: maxGives[0]! } : {}),
    capByMoves: all.some(a => a.capByMoves),
    forSigners: forSigners[0] ?? null,
    decides: all.some(a => a.decides),
    owes: all.some(a => a.owes),
    signers: all.flatMap(a => a.signers ?? []),
    shows: unique(all.flatMap(a => a.shows ?? []), g => nameOf(fromOf(g))),
    reads: unique(all.flatMap(a => a.reads ?? []), r => toHex(r.at) + ':' + toHex(r.key)),
    from: all.flatMap(a => a.from ?? []),
    pays: all.flatMap(a => a.pays ?? []),
    content: all.flatMap(a => a.content ?? [])
  }
}
const inputOf = (all: readonly Asking[], moves: Moves): Uint8Array | null => {
  const each = all.flatMap(a => typeof a.input === 'function' ? [a.input(moves)] : a.input ? [a.input] : [])
  if (each.some(x => !equalBytes(x, each[0]!))) throw twoQuestions()
  return each[0] ?? null
}

/** What people sign: the deal, and what the ledger's rules add to it, such as whom it freezes. The money book is told just the hash of the second. */
export interface Signable { readonly deal: Deal; readonly own: Own }
export const idOf = ({ deal, own }: Signable): Uint8Array => txId(deal, ownHash(own))

/** A plan as it is signed. With it goes what nobody signs but the deal has the hash of, and what each contract needs. */
export interface Drawn extends Signable {
  readonly brings: readonly Uint8Array[]
  /** The programs that it asks, all below them included. */
  readonly content: readonly Uint8Array[]
  readonly needs: BookInput['needs']
  readonly statements: readonly SignedStatement[]
}

/**
 * What somebody signs for a plan. `needs` tells what the contracts need that it asks, so a plan that asks none does without. Whoever can only wait for that has `draw`.
 */
export function drawUp(ledger: LedgerId & { readonly author?: Uint8Array | null }, plan: IntentPlan, needs: NeedsOf = asksNobody, enters = ledger.author): Drawn {
  const sketch = sketched(ledger, plan, enters)
  return complete(sketch, sketch.deal.asks.map(a => needs(belowOf(a))))
}
export async function draw(ledger: LedgerId & { readonly author?: Uint8Array | null }, plan: IntentPlan, needs: (below: AskBelow) => Promise<Needs>, enters = ledger.author): Promise<Drawn> {
  const sketch = sketched(ledger, plan, enters)
  return complete(sketch, await Promise.all(sketch.deal.asks.map(a => needs(belowOf(a)))))
}
/** What a program is told of an ask that it is asked to say what it needs for. A contract has no config: what it goes by stands in its state. */
export const belowOf = ({ program, first, input }: Ask): AskBelow => ({ program, input: Told.encode({ first: first?.input ?? null, input }), config: new Uint8Array() })
const complete = (sketch: Omit<Drawn, 'needs'>, needs: readonly Needs[]): Drawn => ({
  ...sketch,
  deal: { ...sketch.deal, asks: sketch.deal.asks.map((a, i) => ({ ...a, fuel: needs[i]!.fuel })) },
  needs: needs.map(({ uses, signers }) => ({ uses: [...uses], signers: [...signers] })),
})

/**
 * A deal that was drawn up elsewhere, such as by an app that is proved in Lean or by whoever proposed it, with all that its entry has beside it. It has to say everything itself:
 * what it only has the hash of, nobody here could add.
 */
export async function drawnFrom({ deal, own }: Signable, needs: (below: AskBelow) => Promise<Needs>): Promise<Drawn> {
  if (deal.statements.length > 0 || deal.asks.some(a => a.brings !== null)) throw new TypeError('intent: it relies on something that it only has the hash of')
  const each = await Promise.all(deal.asks.map(a => needs(belowOf(a))))
  return { deal, own, brings: [], statements: [], content: unique(deal.asks.map(a => a.program), toHex), needs: each.map(({ uses, signers }) => ({ uses: [...uses], signers: [...signers] })) }
}

/** All of it but what the contracts need. */
function sketched(ledger: LedgerId, plan: IntentPlan, enters: Uint8Array | null | undefined): Omit<Drawn, 'needs'> {
  // All that names each account, the accounts in the order in which they are first named
  const named = new Map<string, Asking[]>(), seen = new Set<Asking>()
  const ask = (a: Asking): void => {
    if (seen.has(a)) return
    seen.add(a)
    for (const before of a.after ?? []) ask(before)
    const k = toHex(a.at), all = named.get(k)
    if (all) all.push(a)
    else named.set(k, [a])
  }
  const gives = plan.gives ?? [], wants = plan.wants ?? []
  const parties = [...gives.map(wordOf), ...wants.map(w => w.by)]
  for (const p of [...plan.asks ?? [], ...parties, ...gives.map(g => g.to)]) if (!(p instanceof Uint8Array) && !('supply' in p)) ask(p)
  // Whose word an account goes by is asked before it, also where only a later name of it says so
  const groups: Asking[][] = [], placed = new Set<string>(), visiting = new Set<string>()
  const place = (at: string): void => {
    if (placed.has(at)) return
    if (visiting.has(at)) throw new TypeError('intent: cyclic after dependency')
    visiting.add(at)
    const its = named.get(at)!
    for (const a of its) for (const before of a.after ?? []) place(toHex(before.at))
    visiting.delete(at)
    placed.add(at)
    groups.push(its)
  }
  for (const at of named.keys()) place(at)
  const asked = groups.map(merged)
  const all = [...gives, ...asked.flatMap(a => a.shows ?? [])]
  const signers = unique([...parties.filter(isKey), ...asked.flatMap(a => a.signers ?? []), ...all.map(wordOf).filter(isKey), ...plan.signers ?? []], toHex)

  // What an account gives back to a supply stands in its own words, which the entry doesn't declare its topics by. So the deal names that supply among its sources
  const back = all.flatMap(g => !isKey(wordOf(g)) && !(g.to instanceof Uint8Array) && 'supply' in g.to ? [g.to as From] : [])
  const from = unique([...all.map(fromOf), ...asked.flatMap(a => a.from ?? []), ...back], nameOf), names = from.map(nameOf)
  const goesTo = (to: Target): To => to instanceof Uint8Array ? { kind: 'account', owner: to } : 'supply' in to ? supplyOf(to) : { kind: 'account', owner: to.at }
  /** What goes back to a supply pays nobody, so there is nothing to say about it. */
  const give = (g: Giving, owes = false): Give => {
    const to = goesTo(g.to)
    return { to, from: names.indexOf(nameOf(fromOf(g))), owed: to.kind !== 'supply' && (g.owed ?? owes), amount: g.amount }
  }

  const brings: Uint8Array[] = []
  const asks = asked.map((a, i): Ask => {
    const mine = all.filter(g => { const p = wordOf(g); return !isKey(p) && same(p, a) })
    const given = mine.map(g => give(g, a.owes))
    const gets = wants.filter(w => !isKey(w.by) && same(w.by, a)).map(w => ({ of: w.of, to: a.at, amount: w.amount }))
    if (typeof a.input !== 'function' && mine.length + gets.length) throw new TypeError('intent: its program decides itself what it lets go')
    const pays = mine.flatMap((g): Pays[] => {
      const to = goesTo(g.to)
      return to.kind === 'account' ? [{ of: assetOf(fromOf(g)), to: to.owner }] : []
    })
    const capsOf = (gs: readonly Giving[]): readonly GivesCap[] | null => {
      const totals = new Map<string, { of: Uint8Array; max: bigint }>()
      for (const g of gs) {
        if (g.amount <= 0n) continue
        const of = assetOf(fromOf(g)), k = toHex(of), prev = totals.get(k)
        const next = (prev?.max ?? 0n) + g.amount
        if (next >= (1n << 128n)) return null
        totals.set(k, { of, max: next })
      }
      if (totals.size > 16) return null
      return [...totals.values()].sort((x, y) => compareBytes(x.of, y.of))
    }
    const maxGives = a.maxGives !== undefined
      ? (a.maxGives === null ? null : [...a.maxGives].sort((x, y) => compareBytes(x.of, y.of)))
      : a.capByMoves ? capsOf(mine) : null
    const forSigners = a.forSigners == null ? null : unique(a.forSigners, toHex).sort(compareBytes)
    let bringsHash: Uint8Array | null = null
    if (a.brings != null) {
      bringsHash = sha256(a.brings)
      brings.push(a.brings)
    }
    return {
      at: a.at,
      program: a.program,
      first: a.first ?? null,
      input: inputOf(groups[i]!, { gives: given, wants: gets }),
      brings: bringsHash,
      reads: [...a.reads ?? []],
      pays: unique([...pays, ...a.pays ?? []], p => toHex(p.of) + toHex(p.to)),
      fuel: 0,
      maxGives,
      forSigners,
    }
  })

  const at = plan.once?.at ?? asked.find(a => a.decides)?.at ?? signers[0] ?? enters
  if (!plan.once?.id || !at) throw new TypeError('intent: nothing says what it carries out once')
  if (!signers.length && enters && equalBytes(at, enters)) signers.push(enters)
  const once: Once = { at, id: plan.once.id }, until = onceUntil(once.id)
  const statements = [...plan.statements ?? []]
  const deal: Deal = {
    asks,
    once,
    logId: ledger.logId,
    domainId: ledger.domainId,
    validFromMs: plan.validFromMs ?? null,
    validUntilMs: plan.validUntilMs ?? (until === null ? null : BigInt(until) * 60_000n),
    signers: signers.sort(compareBytes),
    from: from.map(sourceOf),
    gives: all.flatMap(g => isKey(wordOf(g)) ? [give(g)] : []),
    wants: wants.flatMap(w => isKey(w.by) ? [{ of: w.of, to: w.by, amount: w.amount }] : []),
    shows: plan.shows ?? shownSize(plan.shown ?? []),
    statements: statements.map(s => statementDigest(s.core)),
    definitions: [...plan.definitions ?? []],
  }
  const own: Own = {
    book: plan.book ?? false,
    rules: plan.rules ?? null,
    freezes: [...plan.freezes ?? []],
  }
  return { deal, own, brings, statements, content: unique(asked.flatMap(a => [a.program, ...a.content ?? []]), toHex) }
}

/** The contracts that begin with a drawn entry, in the order of their asks. */
export const begun = (drawn: Signable): Uint8Array[] => drawn.deal.asks.flatMap(a => a.first ? [a.at] : [])

/** Who signs, by the key their principal id is the hash of. */
export interface Principal { readonly principalId: Uint8Array; readonly publicKey: Uint8Array }
/** Signs a 32-byte digest for one principal. */
export interface Signer extends Principal { sign(digest: Uint8Array): Uint8Array }
/** The signer of an ML-DSA-65 key pair, such as a page-log identity: one key signs facts and deals. */
export const keySigner = (key: { publicKey: Uint8Array; signingSeed: Uint8Array }): Signer => ({
  publicKey: key.publicKey,
  principalId: principalId(key.publicKey),
  sign: digest => signMLDSA65Sync(key.signingSeed, digest),
})
const signerFor = (signers: readonly Signer[], who: Uint8Array) => {
  const s = signers.find(x => equalBytes(x.principalId, who))
  if (!s) throw new TypeError('intent: missing signer')
  return s
}

/** `signatures`: one place for each signer, null for whoever writes the entry (`writes`). */
export interface SignedEntry extends Drawn { readonly signatures: readonly (Uint8Array | null)[] }

/** Everybody who signs signs this. */
export const toSign = (what: Signable): Uint8Array => sigPayload(what.deal.logId, what.deal.domainId, idOf(what))
/** Whose signature on the entry is their word for the deal in it. Nobody's where others check the ledger's steps, who can't see who wrote an entry. */
const writes = ({ author, book }: Pick<LedgerTerms, 'author' | 'book'>): Uint8Array | null => author && !BookConfig.decode(book.config).checkable ? author : null
const signedBy = (terms: Pick<LedgerTerms, 'author' | 'book'>, { deal }: Pick<Drawn, 'deal'>, sign: (who: Uint8Array) => Uint8Array) => {
  const writer = writes(terms)
  return deal.signers.map(who => writer && equalBytes(who, writer) ? null : sign(who))
}
export const signDrawn = (terms: Pick<LedgerTerms, 'author' | 'book'>, drawn: Drawn, signers: readonly Signer[]): SignedEntry => {
  const payload = toSign(drawn)
  return { ...drawn, signatures: signedBy(terms, drawn, who => signerFor(signers, who).sign(payload)) }
}

/** What the money book is told of it. `changes`: accounts whose program the rules change with it. */
export const bookInput = ({ deal, own, brings, needs, statements }: Drawn, changes: readonly Uint8Array[] = []): Uint8Array => BookInput.encode({
  own: ownPart(own) && ownHash(own), deal, needs: [...needs], brings: [...brings], changes: [...changes], statements: [...statements], freezeAssets: unique(own.freezes.map(f => f.resourceId), toHex).sort(compareBytes),
})
/** What the rules ask the book for it. */
export const bookAsked = ({ book }: Pick<LedgerTerms, 'book'>, drawn: Drawn): AskBelow => ({ ...book, input: bookInput(drawn) })
/** What the log's entry declares: a program that it doesn't name it can't ask. */
export const contentOf = ({ book }: Pick<LedgerTerms, 'book'>, { content }: Pick<Drawn, 'content'>): Uint8Array[] => unique([book.program, ...content], toHex)
/** The payload of the log's entry. `book`: what is asked of it (`bookAsked`), and `needs` what it says that it needs for that. */
export const entryPayload = ({ changing = false }: Pick<LedgerTerms, 'changing'>, { own, signatures }: Pick<SignedEntry, 'own' | 'signatures'>, { program, input }: AskBelow, { fuel, uses, signers }: Needs): Uint8Array =>
  Payload.encode({ own: ownPart(own), book: { fuel, input, other: changing ? { program, needs: { uses: [...uses], signers: [...signers] } } : null }, signatures: [...signatures] })
/** What an entry is before anybody signs it, of the size that it has then: what it counts is known before. */
export const unsigned = (terms: Pick<LedgerTerms, 'author' | 'book'>, drawn: Drawn): SignedEntry => ({ ...drawn, signatures: signedBy(terms, drawn, () => new Uint8Array(SIGNATURE_BYTES)) })
const SIGNATURE_BYTES = 3309

/** `payload`: in the form that the type defines. */
export function signStatement<T>(ledger: LedgerId, typeId: Uint8Array, form: codec.Codec<T>, payload: T, signers: readonly Signer[]): SignedStatement {
  const core: StatementCore = { logId: ledger.logId, domainId: ledger.domainId, typeId, payload: form.encode(payload), signers: signers.map(s => s.principalId).sort(compareBytes) }
  const digest = statementDigest(core)
  return { core, signatures: core.signers.map(who => signerFor(signers, who).sign(digest)) }
}
