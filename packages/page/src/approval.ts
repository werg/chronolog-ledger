/**
 * A transaction in the approval window (Chronolog's docs/APPROVALS.md): what it does, from its own bytes, and the signature of the person's key there. The window is on an
 * origin of its own, so a page that means harm can't sign for them, and gets no further than what they allowed it.
 *
 * Nothing here is taken from the page's words. An asset is its definition, whose hash is its id; a row that was laid is shown under a root that the ledger's signers
 * signed. What this can't explain nobody is asked about.
 */
import { stepBytes, type Path } from '@chronolog/peer-session/canonical'
import { checkedRows, approvalPurpose, NotShown, type ApprovalKind, type ShownWrite } from '@chronolog/peer-session/approval-window'
import {
  assetId, Deal, equalBytes, LaidRow, mldsa65PublicKeyFromSeedSync, Own, principalId, sha256, toHex, unitAsset, utf8, type Goes, type Laying, type Named, type RowTerms,
} from '@chronolog-ledger/core'
import { DAY_MS, FOR_GOOD, formatAmount, keySigner, reviewIntent, sheet, toSign, type AccountRules, type AccountOpening, AccountWish, type Concern, type Group, type RightTerms, type Signable, type Sum } from '@chronolog-ledger/kit'
import { rowPath, TRANSACTION, type AssetNamed, type TransactionAsked } from './asked.js'
import type { Approved } from './worker.js'

/** What `describe` may go by: each throws for what isn't there. */
export interface Lookup {
  asset(id: string): AssetNamed
  row(id: string): LaidRow
}
const MAX_NAME = 200
/** An issuer may name an asset what they like. A name with the marks that names stand in here, or with something nobody sees, is shown as words. */
const LOOKS_LIKE_OURS = /[“”[\]\p{C}]/u
const dayText = (day: bigint) => { const d = new Date(Number(day * DAY_MS)); return Number.isNaN(d.getTime()) ? `day ${day}` : d.toISOString().slice(0, 10) }
const timeText = (ms: bigint) => { const d = new Date(Number(ms)); return Number.isNaN(d.getTime()) ? `${ms} ms after 1970` : d.toISOString().replace('T', ' ').replace('.000Z', ' UTC') }
function span(ms: bigint): string {
  for (const [name, unit] of [['day', DAY_MS], ['hour', 3_600_000n], ['minute', 60_000n], ['second', 1_000n]] as const) if (ms % unit === 0n) return ms === unit ? name : `${ms / unit} ${name}s`
  return `${ms} ms`
}
const WHY_NOT: Record<Concern['kind'], string> = {
  'unknown-row': 'It takes from something that the page didn\'t show.',
  'unknown-program': 'It asks a program that this window doesn\'t know.',
  'for-anybody': 'It would let anybody have something of yours for nothing.',
  'unlimited-right': 'It would let somebody take from an account of yours without any limit.',
}

/** What signing this does to `who`, in words. It throws `NotShown` for whatever it can't explain. */
export function describe({ deal, own }: Signable, who: Uint8Array, accountPrograms: readonly Uint8Array[], look: Lookup): ShownWrite & { readonly yes: string } {
  const seen = new Map<string, AssetNamed>(), isItsName = ({ name, definition: d }: AssetNamed) => name !== undefined && !LOOKS_LIKE_OURS.test(name) && equalBytes(sha256(utf8(name)), d.metadataDigest)
  const asset = (id: Uint8Array): AssetNamed => { const key = toHex(id), a = seen.get(key) ?? look.asset(key); seen.set(key, a); return a }
  // Two assets can have one name, so each gets a number that its own lines below have too
  const label = (id: Uint8Array): string => { const a = asset(id), n = [...seen.keys()].indexOf(toHex(id)) + 1; return `${isItsName(a) ? `“${a.name!.slice(0, MAX_NAME)}”` : 'of asset'} [${n}]` }
  const some = (amount: bigint, of: Uint8Array): string => { const { definition: d, unit } = asset(of); return unit ? `one unit of ${label(of)}` : `${formatAmount(amount, d.displayDecimals)} ${label(of)}` }
  const facts: [string, string][] = [], warnings: string[] = [], words: { who: string; text: string }[] = [], fact = (name: string, value: string) => { facts.push([name, value]) }
  /** Last, since every amount gives its asset a number. */
  const ends = (person: (id: Uint8Array) => string) => {
    for (const [i, [id, a]] of [...seen].entries()) {
      fact(`Asset [${i + 1}]`, `${id}, made by ${person(a.definition.issuerPrincipalId)}${a.definition.freezer === null ? '' : `. ${person(a.definition.freezer)} can freeze what others have of it`}`)
      if (a.name !== undefined && !isItsName(a)) words.push({ who: `The page calls asset [${i + 1}]`, text: a.name })
    }
    fact('Ledger', `${toHex(deal.logId)}/${deal.domainId}`)
  }
  if (!deal.signers.some(s => equalBytes(s, who))) throw new NotShown('This doesn\'t need your signature.')
  // Each part of a transaction is named here. One that is new doesn't compile until somebody has said how it is shown
  const { rows: _rows, takes: _takes, wants: _wants, asks: _asks, logId: _logId, domainId: _domainId, once: _once, signers: _signers, definitions: _definitions, validFromMs: _from, validUntilMs: _until, shows: _shows, statements, ...unknown } = deal
  const { book: _book, rules: _rules, freezes: _freezes, holders: _holders, ...unknownToo } = own
  unknown satisfies Record<string, never>
  unknownToo satisfies Record<string, never>
  if (statements.length > 0 || deal.asks.some(a => a.brings !== null)) throw new NotShown('It relies on something that this window can\'t show, so it can\'t be approved here.')
  const isAccount = (program: Uint8Array) => accountPrograms.some(p => equalBytes(p, program))
  for (const ask of deal.asks) {
    // The same for each part of an ask. What it may do at most (`fuel`, `reads`, `pays`, `lays`, `maxGives`) only holds its program back
    const { at: _at, program, first: _first, input: _input, brings: _brings, fuel: _fuel, reads: _reads, pays: _pays, lays: _lays, maxGives: _maxGives, forSigners, ...more } = ask
    more satisfies Record<string, never>
    const speaksHere = forSigners === null || forSigners.some(s => equalBytes(s, who))
    if (!speaksHere) continue
    if (!isAccount(program)) throw new NotShown(WHY_NOT['unknown-program'])
  }
  // Every account to which this signature speaks may act on it, whether or not the page says it is theirs.
  // Asks whose `forSigners` explicitly excludes `who` never see `who` in `Question.signers` (`signature_scope_isolated`).
  const accounts = deal.asks.flatMap(a => a.forSigners === null || a.forSigners.some(s => equalBytes(s, who)) ? [a.at] : [])
  const review = reviewIntent({ deal, own }, [who, ...accounts], { row: id => look.row(toHex(id)), isAccount })
  const [concern] = review.concerns
  if (concern) throw new NotShown(WHY_NOT[concern.kind])
  if (review.asks.some((a, i) => a.speaksToMe && (deal.asks[i]!.input !== null && a.wish === null || a.begins && a.opening === null))) throw new NotShown(WHY_NOT['unknown-program'])
  // Somebody's key is no contract (`no_more_leaves` asks for that)
  if (review.asks.some(a => equalBytes(a.at, who))) throw unreadable()

  const sum = (s: Sum) => some(s.amount, s.resourceId)
  const person = (id: Uint8Array): string => equalBytes(id, who) ? 'you' : review.asks.some(a => equalBytes(a.at, id)) ? `the account ${toHex(id)}` : toHex(id)
  const named = (n: Named, layer: string): string => n.kind === 'one' ? person(n.principalId) : layer
  const terms = (t: RowTerms, layer: string): string => [
    t.by === null ? 'anybody may take it' : `${named(t.by, layer)} may take it`,
    ...t.least > 0n ? [`for at least ${some(t.least, t.of)}${t.per === null ? '' : ` for each ${t.per} (in its smallest parts)`}`] : [],
    ...t.only === null ? [] : [`only for ${named(t.only, layer)}`],
    ...t.from > 0n ? [`from ${dayText(t.from)}`] : [],
    t.until.kind === 'days' ? `for ${t.until.number === 1n ? '1 day' : `${t.until.number} days`}` : t.until.number === FOR_GOOD.number ? 'for good' : `until ${dayText(t.until.number)}`,
    ...t.bound ? ['and its owner can\'t have it back before'] : [],
  ].join(', ')
  // Like the parts of a transaction: what a row can have besides doesn't compile until it is said here
  const laid = ({ terms: t, form, lanes, standing, ...more }: Laying, layer: string, of: Uint8Array): string => {
    more satisfies Record<string, never>
    return [terms(t, layer), ...lanes === null ? [] : [`in ${lanes} parts that can be taken apart from each other`],
      ...standing === null ? [] : [`others get no more than ${some(standing.perPeriod, of)} of it every ${span(standing.periodMs)}, the first time from ${timeText(standing.nextMs)}`],
      ...form === null ? [] : [`what is paid for it comes under terms too: ${terms(form, 'whoever pays')}`]].join('; ')
  }

  const group = (g: Group) => {
    const total = g.members.reduce((n, m) => n + m.weight, 0n), equal = g.members.every(m => m.weight === 1n)
    return `${g.threshold} of ${total}${equal ? '' : ' votes'}: ${g.members.map(m => person(m.who) + (equal ? '' : ` (${m.weight})`)).join(', ')}`
  }
  /** Those who from then on need nobody's word, which no limit holds. */
  const alone = (members: Group['members'], threshold: bigint | null) => {
    for (const m of members) if (!equalBytes(m.who, who) && (threshold === null || m.weight >= threshold)) warnings.push(`${threshold === null ? 'Together with others or alone, ' : ''}${person(m.who)} can empty this account without asking you here. Is that a device or a person you trust with all of it?`)
  }
  const ruled = (r: AccountRules) => {
    fact('Who decides about it', group(r.own))
    if (r.waitMs > 0n) fact('Changes wait', span(r.waitMs))
    if (r.helpers !== null) fact('Who helps to change that', group(r.helpers))
    alone(r.own.members, r.own.threshold)
    if (!r.own.members.some(m => equalBytes(m.who, who))) warnings.push('You aren\'t one of those who decide about it.')
  }
  const right = (t: RightTerms): string => {
    const limits = [...t.once === null ? [] : [`${some(t.once, t.of)} at a time`], ...t.period === null ? [] : [`${some(t.period.amount, t.of)} every ${span(t.period.ms)}`], ...t.total === null ? [] : [`${some(t.total, t.of)} in all`]]
    return [`${t.holder === null ? 'anybody' : person(t.holder)} may ${t.mints ? 'make' : 'take'} ${limits.length > 0 ? `at most ${limits.join(' and ')}` : `as much ${label(t.of)} as they like`}`, ...t.to === null ? [] : [`only for ${person(t.to)}`], ...t.buys ? ['also to pay for things'] : [],
      ...t.fromMs > 0n ? [`from ${timeText(t.fromMs)}`] : [], t.untilMs === null ? 'until you end it' : `until ${timeText(t.untilMs)}`, ...t.depth > 0 ? [`and pass it on ${t.depth} times`] : []].join(', ')
  }
  const granted = (rights: AccountOpening['rights']) => { for (const r of rights) fact('New right', right(r.terms)) }
  const noted = (notes: AccountOpening['notes']) => { for (const n of notes) words.push({ who: `Kept in the account as ${textOf(n.key)}`, text: n.value === null ? '(taken away)' : textOf(n.value) }) }
  const opened = (o: AccountOpening) => { ruled(o.rules); granted(o.rights); noted(o.notes) }
  const wished = (w: AccountWish) => {
    if ('rules' in w && w.kind !== 'propose') ruled(w.rules)
    if ('rights' in w) granted(w.rights)
    if ('revokes' in w) for (const r of w.revokes) fact('Ends the right', toHex(r))
    if ('notes' in w) noted(w.notes)
    switch (w.kind) {
      case 'take': fact('Takes by the right', toHex(w.right)); if (w.uses > 0n) throw new NotShown('It uses a right for something that this window can\'t show.'); break
      case 'pass': fact('Passes on the right', toHex(w.source)); fact('New right', right(w.right.terms)); break
      case 'end': fact('Ends the right', toHex(w.right)); break
      case 'join': fact('New among those who decide', w.members.map(m => `${person(m.who)} (${m.weight === 1n ? '1 vote' : `${m.weight} votes`})`).join(', ')); alone(w.members, null); break
      case 'propose': fact('Proposes other rules', ''); ruled(w.rules); break
      case 'stop': fact('Stops a change', 'the one that waits'); break
      case 'finish': fact('Finishes a change', 'the one that waited'); break
      case 'change': break
    }
  }

  const { lines, wants, pays, lays, makes, destroys, asks } = review, mine = sheet(lines, [who]), isMe = (p: Uint8Array | null) => p !== null && equalBytes(p, who)
  for (const s of mine.gives) fact('You give', sum(s))
  for (const s of mine.receives) fact('You get', sum(s))
  for (const { at } of asks) {
    const its = sheet(lines, [at])
    for (const s of its.gives) fact('Leaves an account', `${toHex(at)}: ${sum(s)}`)
    for (const s of its.receives) fact('Comes into an account', `${toHex(at)}: ${sum(s)}`)
  }
  for (const w of wants) fact(isMe(w.to) ? 'You get at least' : 'An account gets at least', `${isMe(w.to) ? '' : `${toHex(w.to)}: `}${sum(w)}${w.form === null ? '' : `, under terms: ${terms(w.form, 'whoever pays')}`}`)
  for (const p of pays) fact('Goes to', `${person(p.to)}: ${sum(p)}${isMe(p.from) ? '' : p.from === null ? ', which is made here' : `, from ${person(p.from)}`}`)
  // "Whoever lays this" is whose it was, as the kernel fills it in, and not whose it is then
  for (const l of lays) fact(!isMe(l.owner) ? `Set aside for ${person(l.owner)}` : isMe(l.from) ? 'You set aside' : 'Laid for you, under terms', `${sum(l)}: ${laid(l.laid, l.from === null ? 'the asset itself' : person(l.from), l.resourceId)}`)
  for (const s of makes) fact('Makes', sum(s))
  for (const s of destroys) fact('Destroys', sum(s))
  for (const d of deal.definitions) {
    const id = assetId(d)
    fact('Defines', `${label(id)}, ${d.mintedBy === 'nobody' ? 'never more than is made here' : 'its issuer can make more'}${d.maxSupply === null ? '' : `, at most ${formatAmount(d.maxSupply, d.displayDecimals)}`}`)
  }
  for (const f of review.freezes) fact(f.freeze ? 'Freezes' : 'Releases', `what ${person(f.owner)} ${isMe(f.owner) ? 'have' : 'has'} of ${label(f.unit ? unitAsset(f.resourceId, f.unit) : f.resourceId)}. The reason is the text with the hash ${toHex(f.reason)}`)
  for (const { at, begins, opening, wish, speaksToMe } of asks) {
    if (!speaksToMe) { fact('Other account (not signed by you)', toHex(at)); continue }
    fact(begins ? 'Begins the account' : 'In the account', toHex(at))
    if (opening) opened(opening)
    if (wish) wished(wish)
  }
  const others = deal.signers.filter(s => !equalBytes(s, who))
  if (others.length > 0) fact('Signs too', others.map(toHex).join(', '))
  if (deal.validFromMs !== null) fact('Not before', timeText(deal.validFromMs))
  if (deal.validUntilMs !== null) fact('Until', timeText(deal.validUntilMs))
  if (review.book) fact('Announces', 'the money book that the rules of the ledger name. It takes the place of the one that stands now')
  if (review.rules !== null) fact('If the rules of the ledger change', 'this counts no more')
  ends(person)

  // The title names a payment only where that is all there is: from them, or from an account that is asked for just that
  const [only] = pays, justPays = (w: AccountWish | null) => w?.kind === 'act' && w.wants.length + w.rights.length + w.revokes.length + w.notes.length === 0
  const plain = only && lines.length === 1 && lays.length === 0 && (asks.length === 0 ? isMe(only.from) : asks.length === 1 && only.from !== null && equalBytes(only.from, asks[0]!.at) && !asks[0]!.begins && justPays(asks[0]!.wish))
  const yes = plain ? `Pay ${sum(only)}` : lines.length + review.freezes.length > 0 || review.book ? 'Sign this transaction' : 'Change the account'
  return { title: `${yes}?`, yes, facts, words, warnings }
}
function textOf(bytes: Uint8Array): string {
  try { return new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(bytes) } catch { return toHex(bytes) }
}

/** The name by which `describe` finds an asset. */
const idOf = ({ definition, unit }: AssetNamed): string => { const id = assetId(definition); return toHex(unit ? unitAsset(id, unit) : id) }
const unreadable = () => new NotShown('The page asks for something that can\'t be read.')

/** Transactions for a window that knows these programs of accounts that several decide about (`account.wasm`, by its id). */
export const transactionKind = (accountPrograms: readonly Uint8Array[]): ApprovalKind => ({
  kind: TRANSACTION,
  async show({ of }) {
    const { creator, who: asked, deal: dealBytes, own: ownBytes, assets: given, rows, names = {} } = (of ?? {}) as TransactionAsked
    if (typeof creator !== 'string' || !/^[0-9a-f]{64}$/u.test(creator) || !(asked instanceof Uint8Array) || !(dealBytes instanceof Uint8Array) || !(ownBytes instanceof Uint8Array) || !Array.isArray(given)) throw unreadable()
    // Copies: what is shown is what is signed, whatever the page still holds
    const who = Uint8Array.from(asked)
    let what: Signable, assets: Map<string, AssetNamed>
    try {
      what = { deal: Deal.decode(Uint8Array.from(dealBytes)), own: Own.decode(Uint8Array.from(ownBytes)) }
      assets = new Map((structuredClone(given) as AssetNamed[]).map(a => {
        if (a.name !== undefined && typeof a.name !== 'string') throw unreadable()
        return [idOf(a), a]
      }))
    } catch { throw unreadable() }
    const { logId, domainId } = what.deal, log = toHex(logId), laid = new Map<string, unknown>()
    if (rows !== null) for (const { path, found, value } of checkedRows(rows, log, domainId).rows) if (found !== false) laid.set(pathName(path), value)
    const shown = describe(what, who, accountPrograms, {
      asset(id) {
        const a = assets.get(id)
        if (!a) throw new NotShown('The page doesn\'t say which asset this is about.')
        return a
      },
      row(id) {
        const value = laid.get(pathName(rowPath(domainId, id)))
        if (!(value instanceof Uint8Array)) throw new NotShown(WHY_NOT['unknown-row'])
        return LaidRow.decode(value)
      },
    })
    const inIt = shown.facts.map(([, value]) => value).join(' '), called = Object.entries(names).filter(([id, name]) => typeof name === 'string' && !assets.has(id) && inIt.includes(id)).map(([id, name]) => ({ who: `The page calls ${id}`, text: name }))
    return {
      shown: { writes: [{ ...shown, words: [...shown.words ?? [], ...called] }], yes: shown.yes },
      async yes(secret) {
        const seed = await secret.derive(approvalPurpose(creator)), publicKey = mldsa65PublicKeyFromSeedSync(seed)
        try {
          if (!equalBytes(principalId(publicKey), who)) throw new NotShown('This is another passkey than the one the page asks for. Nothing was signed.')
          const signer = keySigner({ publicKey, signingSeed: seed })
          return { answer: { publicKey, signature: signer.sign(toSign(what)) } satisfies Approved }
        } finally { seed.fill(0) }
      },
    }
  },
})
const pathName = (path: Path): string => path.map(p => toHex(stepBytes(p))).join('/')
