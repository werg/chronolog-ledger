/**
 * A transaction in the approval window (Chronolog's docs/APPROVALS.md): what it does, from its own bytes, and the signature of the person's key there. The window is on an
 * origin of its own, so a page that means harm can't sign for them, and gets no further than what they allowed it.
 *
 * Nothing here is taken from the page's words: all of it is in the bytes that are signed, but the names of assets, and an asset is its definition, whose hash is its
 * id. What this can't explain nobody is asked about.
 */
import { approvalPurpose, NotShown, type ApprovalKind, type ShownWrite } from '@chronolog/peer-session/approval-window'
import {
  assetId, Deal, DealPlan, equalBytes, mldsa65PublicKeyFromSeedSync, Own, principalId, sha256, toHex, unitAsset, utf8,
} from '@chronolog-ledger/core'
import { defaultProvedReviewGuardWasm, formatAmount, keySigner, OpenBody, ownerOf, reviewIntent, sheet, terms as under, toSign, personOf, type AccountRules, type AccountOpening, AccountWish, type Concern, type Group, type LawDescription, type RightTerms, type Signable, type Sum } from '@chronolog-ledger/kit'
import { TRANSACTION, type AssetNamed, type TransactionAsked } from './asked.js'
import { formatAttestationFacts, type AttestationSummary } from './attestation.js'
import type { Approved } from './worker.js'

/** What `describe` may go by: each throws for what isn't there. */
export interface Lookup {
  asset(id: string): AssetNamed
}
/** The programs whose words a window can read, by their ids: accounts that several decide about (`account.wasm`), accounts for something set aside (`terms.wasm`), and optional verified laws pinned by this window (never supplied by an untrusted page). */
export interface Readable {
  readonly accounts: readonly Uint8Array[]
  readonly terms: readonly Uint8Array[]
  /** Verified laws known to this approval window for a program (keyed by 64-hex program id, or a lookup function). */
  readonly laws?: ReadonlyMap<string, readonly LawDescription[]> | ((program: Uint8Array) => readonly LawDescription[])
  /** Optional computed proof attestation summary (Spec 18 §4 & §7 #6) surfaced alongside transaction facts. */
  readonly attestation?: AttestationSummary
}
const MAX_NAME = 200
/** An issuer may name an asset what they like. A name with the marks that names stand in here, or with something nobody sees, is shown as words. */
const LOOKS_LIKE_OURS = /[“”[\]\p{C}]/u
const timeText = (ms: bigint) => { const d = new Date(Number(ms)); return Number.isNaN(d.getTime()) ? `${ms} ms after 1970` : d.toISOString().replace('T', ' ').replace('.000Z', ' UTC') }
function span(ms: bigint): string {
  for (const [name, unit] of [['day', under.DAY_MS], ['hour', 3_600_000n], ['minute', 60_000n], ['second', 1_000n]] as const) if (ms % unit === 0n) return `${ms / unit} ${name}${ms === unit ? '' : 's'}`
  return `${ms} ms`
}
/** As said after "every": "every day", "every 2 days". */
const every = (ms: bigint): string => `every ${span(ms).replace(/^1 /u, '')}`
const WHY_NOT: Record<Concern['kind'], string> = {
  'unknown-program': 'It asks a program that this window doesn\'t know.',
  'speaks-to-unknown': 'It speaks for you to a contract that this window doesn\'t know.',
  'for-anybody': 'It would let anybody have something of yours for nothing.',
  'unlimited-right': 'It would let somebody take from an account of yours without any limit.',
  'ambiguous-terms': 'It leaves open which asset or recipient this account pays.',
}

/** What signing this does to `who`, in words. It throws `NotShown` for whatever it can't explain. */
export function describe(what: Signable, who: Uint8Array, programs: Readable, look: Lookup): ShownWrite & { readonly yes: string } {
  return describeAt(what, who, programs, look, 0)
}
function describeAt({ deal, own }: Signable, who: Uint8Array, programs: Readable, look: Lookup, depth: number): ShownWrite & { readonly yes: string } {
  const seen = new Map<string, AssetNamed>(), isItsName = ({ name, definition: d }: AssetNamed) => name !== undefined && !LOOKS_LIKE_OURS.test(name) && equalBytes(sha256(utf8(name)), d.metadataDigest)
  const asset = (id: Uint8Array): AssetNamed => {
    const key = toHex(id), a = seen.get(key) ?? look.asset(key)
    if (!Number.isSafeInteger(a.definition.displayDecimals) || a.definition.displayDecimals < 0 || a.definition.displayDecimals > 18) throw unreadable()
    seen.set(key, a)
    return a
  }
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
    if (programs.attestation) {
      for (const [k, v] of formatAttestationFacts(programs.attestation)) fact(k, v)
      if (programs.attestation.nonStandardAxioms.length > 0) {
        warnings.push('One or more attached proof claims rely on non-standard Lean axioms.')
      }
    }
  }
  if (!deal.signers.some(s => equalBytes(s, who))) throw new NotShown('This doesn\'t need your signature.')
  // Each part of a transaction is named here. One that is new doesn't compile until somebody has said how it is shown
  const { from: _sources, gives: _gives, wants: _wants, asks: _asks, logId: _logId, domainId: _domainId, once: _once, signers: _signers, definitions: _definitions, validFromMs: _from, validUntilMs: _until, shows: _shows, statements, ...unknown } = deal
  const { book: _book, rules: _rules, freezes: _freezes, ...unknownToo } = own
  unknown satisfies Record<string, never>
  unknownToo satisfies Record<string, never>
  if (statements.length > 0 || deal.asks.some(a => a.brings !== null)) throw new NotShown('It relies on something that this window can\'t show, so it can\'t be approved here.')
  const among = (known: readonly Uint8Array[]) => (program: Uint8Array) => known.some(p => equalBytes(p, program))
  const isAccount = among(programs.accounts), isTerms = among(programs.terms)
  const lawsOf = (program: Uint8Array): readonly LawDescription[] => {
    if (!programs.laws) return []
    return typeof programs.laws === 'function' ? programs.laws(program) : (programs.laws.get(toHex(program)) ?? [])
  }
  // Their own account is them: its id says that their key is its only member and that it began with nothing else
  const me = [who, ...programs.accounts.map(p => personOf(p, who).at)], isMe = (p: Uint8Array | null) => p !== null && me.some(m => equalBytes(m, p))
  for (const ask of deal.asks) {
    // The same for each part of an ask. What it may do at most (`fuel`, `reads`, `pays`, `maxGives`) only holds its program back
    const { at, program, first: _first, input: _input, brings: _brings, fuel: _fuel, reads: _reads, pays: _pays, maxGives, forSigners, ...more } = ask
    more satisfies Record<string, never>
    const speaksHere = depth > 0 || isMe(at) || forSigners === null || forSigners.some(s => equalBytes(s, who))
    if (!speaksHere) continue
    if (!isAccount(program) && !isTerms(program) && !(lawsOf(program).length > 0 && maxGives !== null)) {
      throw new NotShown(WHY_NOT['unknown-program'])
    }
  }
  // Every account to which this signature speaks may act on it, whether or not the page says it is theirs.
  // Asks whose `forSigners` explicitly excludes `who` never see `who` in `Question.signers` (`signature_scope_isolated`),
  // except inside a waiting plan (`depth > 0`) where `who`'s recorded word speaks regardless of `forSigners`, or on `who`'s own account.
  const accounts = deal.asks.flatMap(a => depth > 0 || isMe(a.at) || a.forSigners === null || a.forSigners.some(s => equalBytes(s, who)) ? [a.at] : [])
  const review = reviewIntent({ deal, own }, [...me, ...accounts], { isAccount, isTerms, lawsOf })
  const [concern] = review.concerns
  if (concern) throw new NotShown(WHY_NOT[concern.kind])
  // Independent fail-closed gate via the Rattle-proved, zero-import `review-guard.wasm` (`Wasm.Promise.FileKeeps Passes`)
  const reviewGuard = defaultProvedReviewGuardWasm()
  for (const a of review.asks) {
    const active = a.speaksToMe || depth > 0 || isMe(a.at)
    if (!active) continue
    const verdict = reviewGuard.decide({
      isKnownProgram: isAccount(a.program) || isTerms(a.program),
      hasPinnedLaws: a.laws.length > 0,
      hasMaxGives: a.maxGives !== null,
      termsAmbiguous: review.concerns.some(c => c.kind === 'ambiguous-terms'),
      otherConcerns: review.concerns.length,
      hiddenOutgoingCount: 0,
      exceedsCap: false,
      allLinesShown: true,
    })
    if (verdict !== 'allow') throw new NotShown(WHY_NOT['unknown-program'])
  }
  if (review.asks.some((a, i) => {
    const active = a.speaksToMe || depth > 0 || isMe(a.at)
    const boundedByLaw = !isAccount(a.program) && !isTerms(a.program) && a.laws.length > 0 && a.maxGives !== null
    return active && !boundedByLaw && (deal.asks[i]!.input !== null && a.wish === null && a.takes === null || a.begins && a.opening === null && a.terms === null)
  })) throw new NotShown(WHY_NOT['unknown-program'])
  // Somebody's key is no contract (`no_more_leaves` asks for that)
  if (review.asks.some(a => equalBytes(a.at, who))) throw unreadable()

  const sum = (s: Sum) => some(s.amount, s.resourceId)
  const person = (id: Uint8Array): string => isMe(id) ? 'you' : review.asks.some(a => equalBytes(a.at, id)) ? `the account ${toHex(id)}` : toHex(id)
  const either = (all: readonly Uint8Array[]) => all.map(person).join(' or ')
  /** What the terms of an account for something set aside let others do, in words. Like the parts of a transaction: what it can have besides doesn't compile until it is said here. */
  const conditions = ({ takers, to, price, period, fromMs, until, bound, ...more }: Omit<under.Form, 'payer'>, of: Uint8Array, payer: boolean): string => {
    more satisfies Record<string, never>
    return [
      payer ? 'whoever pays may take it' : takers === null ? 'anybody may take it' : takers.length === 0 ? 'only its owner may take it' : `${either(takers)} may take it`,
      ...price === null ? [] : [`for at least ${some(price.least, price.of)}${price.per === null ? ' for all of it' : ` for each ${some(price.per, of)}`}`],
      ...to === null ? [] : [`only to ${person(to)}`],
      ...period === null ? [] : [`no more than ${some(period.amount, of)} ${every(period.ms)}`],
      ...fromMs > 0n ? [`from ${timeText(fromMs)}`] : [],
      until === null ? 'for as long as anything is left' : until.kind === 'at' ? `until ${timeText(until.ms)}` : `for ${span(until.ms)}`,
      ...bound ? ['and its owner can\'t have it back before'] : [],
      ...price?.as ? [`what is paid for it comes under terms too: ${begunAs(price.as, price.of)}`] : [],
    ].join(', ')
  }
  const begunAs = ({ payer, ...rest }: under.Form, of: Uint8Array): string => conditions(rest, of, payer)

  const group = (g: Group) => {
    const total = g.members.reduce((n, m) => n + m.weight, 0n), equal = g.members.every(m => m.weight === 1n)
    return `${g.threshold} of ${total}${equal ? '' : ' votes'}: ${g.members.map(m => person(m.who) + (equal ? '' : ` (${m.weight})`)).join(', ')}`
  }
  /** Those who from then on need nobody's word, which no limit holds. */
  const alone = (members: Group['members'], threshold: bigint | null) => {
    for (const m of members) if (!equalBytes(m.who, who) && (threshold === null || m.weight >= threshold)) warnings.push(`${threshold === null ? 'Together with others or alone, ' : ''}${person(m.who)} can empty this account without asking you here. Is that a device or a person you trust with all of it?`)
  }
  const ruled = (r: AccountRules) => {
    const { own: ownGroup, waitMs, helpers, ...more } = r
    more satisfies Record<string, never>
    fact('Who decides about it', group(ownGroup))
    if (waitMs > 0n) fact('Changes wait', span(waitMs))
    if (helpers !== null) fact('Who helps to change that', group(helpers))
    alone(ownGroup.members, ownGroup.threshold)
    if (!ownGroup.members.some(m => equalBytes(m.who, who))) warnings.push('You aren\'t one of those who decide about it.')
  }
  const right = (t: RightTerms): string => {
    const { of, holder, to, mints, buys, holds, total, once, period, fromMs, untilMs, depth: passDepth, ...more } = t
    more satisfies Record<string, never>
    const limits = [...once === null ? [] : [`${some(once, of)} at a time`], ...period === null ? [] : [`${some(period.amount, of)} ${every(period.ms)}`], ...total === null ? [] : [`${some(total, of)} in all`]]
    return [`${holder === null ? 'anybody' : person(holder)} may ${mints ? 'make' : 'take'} ${limits.length > 0 ? `at most ${limits.join(' and ')}` : `as much ${label(of)} as they like`}`, ...to === null ? [] : [`only for ${person(to)}`], ...buys ? ['also to pay for things'] : [],
      ...holds === null ? [] : [`and may reserve it for ${to === null ? 'somebody' : 'them'} for up to ${span(holds.ms)}`],
      ...fromMs > 0n ? [`from ${timeText(fromMs)}`] : [], untilMs === null ? 'until you end it' : `until ${timeText(untilMs)}`, ...passDepth > 0 ? [`and pass it on ${passDepth} times`] : []].join(', ')
  }
  const granted = (rights: AccountOpening['rights']) => { for (const r of rights) fact('New right', right(r.terms)) }
  const noted = (notes: AccountOpening['notes']) => { for (const n of notes) words.push({ who: `Kept in the account as ${textOf(n.key)}`, text: n.value === null ? '(taken away)' : textOf(n.value) }) }
  const opened = (o: AccountOpening) => {
    const { rules, rights, notes, ...more } = o
    more satisfies Record<string, never>
    ruled(rules); granted(rights); noted(notes)
  }
  const wished = (w: AccountWish) => {
    if ('rules' in w && w.kind !== 'propose') ruled(w.rules)
    if ('rights' in w) granted(w.rights)
    if ('revokes' in w) for (const r of w.revokes) fact('Ends the right', toHex(r))
    if ('notes' in w) noted(w.notes)
    switch (w.kind) {
      case 'act':
        if (w.word !== null) fact('Uses the waiting word', toHex(w.word))
        break
      case 'take': fact('Takes by the right', toHex(w.right)); if (w.uses > 0n) throw new NotShown('It uses a right for something that this window can\'t show.'); break
      case 'pass': fact('Passes on the right', toHex(w.source)); fact('New right', right(w.right.terms)); break
      case 'end': fact('Ends the right', toHex(w.right)); break
      case 'join': fact('New among those who decide', w.members.map(m => `${person(m.who)} (${m.weight === 1n ? '1 vote' : `${m.weight} votes`})`).join(', ')); alone(w.members, null); break
      case 'propose': fact('Proposes other rules', ''); ruled(w.rules); break
      case 'stop': fact('Stops a change', 'the one that waits'); break
      case 'finish': fact('Finishes a change', 'the one that waited'); break
      case 'say': {
        if (depth > 0) throw new NotShown('A waiting plan cannot approve another waiting plan.')
        let inner: Signable
        try {
          const { own: innerOwn, plan: innerPlan } = OpenBody.decode(w.plan)
          const plan = DealPlan.decode(innerPlan)
          // Inside a waiting plan, `who`'s recorded word can speak regardless of `forSigners`, so inspect every ask in full
          inner = { deal: { ...plan, asks: plan.asks.map(a => ({ ...a, forSigners: null })), signers: [who], statements: [], shows: 0 }, own: Own.decode(innerOwn) }
        } catch { throw unreadable() }
        const shown = describeAt(inner, who, programs, look, depth + 1)
        fact('Agrees to a waiting plan', `${toHex(w.word)}, until ${timeText(w.untilMs)}`)
        for (const [k, v] of shown.facts) if (k !== 'Ledger' || v !== `${toHex(deal.logId)}/${deal.domainId}`) fact(`Waiting plan — ${k}`, v)
        for (const item of shown.words ?? []) words.push(item)
        for (const warn of shown.warnings ?? []) warnings.push(`Waiting plan: ${warn}`)
        break
      }
      case 'unsay': fact('Withdraws your word from a waiting plan', toHex(w.word)); break
      case 'change': break
      default: {
        const exhaustive: never = w
        void exhaustive
        throw unreadable()
      }
    }
  }

  const { lines, wants, pays, makes, destroys, asks } = review, mine = sheet(lines, me)
  for (const s of mine.gives) fact('You give', sum(s))
  for (const s of mine.receives) fact('You get', sum(s))
  // Self-transfers net to zero in `sheet`, yet can prove bearer key-asset membership to `account.wasm`, so show them explicitly
  for (const g of deal.gives) {
    const s = deal.from[g.from]
    if (s?.kind === 'account' && isMe(s.owner) && g.to.kind === 'account' && equalBytes(g.to.owner, s.owner)) {
      fact('Shows you hold', some(g.amount, s.resourceId))
    }
  }
  for (const { at } of asks) {
    if (isMe(at)) continue
    const its = sheet(lines, [at])
    for (const s of its.gives) fact('Leaves an account', `${toHex(at)}: ${sum(s)}`)
    for (const s of its.receives) fact('Comes into an account', `${toHex(at)}: ${sum(s)}`)
  }
  for (const w of wants) fact(isMe(w.to) ? 'You get at least' : 'An account gets at least', `${isMe(w.to) ? '' : `${toHex(w.to)}: `}${sum(w)}`)
  for (const p of pays) fact('Goes to', `${person(p.to)}: ${sum(p)}${isMe(p.from) ? '' : p.from === null ? ', which is made here' : `, from ${person(p.from)}`}`)
  for (const { at, terms: t } of asks) {
    if (!t) continue
    const { owner, of, amount, reference, ...rest } = t
    // Whose money goes in isn't said by the terms: they name whose it is from then on
    const payers = lines.filter(l => !!l.to && equalBytes(l.to, at)).map(ownerOf), mineIn = payers.length > 0 && payers.every(isMe)
    fact(mineIn ? (isMe(owner) ? 'You set aside' : `You set aside for ${person(owner)}`) : `Set aside for ${person(owner)}`, `${some(amount, of)} in the account ${toHex(at)}: ${conditions(rest, of, false)}${reference === null ? '' : `. It is for ${toHex(reference)}`}`)
  }
  for (const s of makes) fact('Makes', sum(s))
  for (const s of destroys) fact('Destroys', sum(s))
  for (const d of deal.definitions) {
    const { originLogId: _ol, originDomainId: _od, kind: _k, salt: _salt, issuerPrincipalId: _iss, freezer: _frz, maxSupply, mintedBy, metadataDigest: _md, displayDecimals, ...more } = d
    more satisfies Record<string, never>
    const id = assetId(d)
    fact('Defines', `${label(id)}, ${mintedBy === 'nobody' ? 'never more than is made here' : 'its issuer can make more'}${maxSupply === null ? '' : `, at most ${formatAmount(maxSupply, displayDecimals)}`}`)
  }
  for (const f of review.freezes) {
    const { owner, resourceId, unit, freeze: isFreeze, reason, ...more } = f
    more satisfies Record<string, never>
    fact(isFreeze ? 'Freezes' : 'Releases', `what ${person(owner)} ${isMe(owner) ? 'have' : 'has'} of ${label(unit ? unitAsset(resourceId, unit) : resourceId)}. The reason is the text with the hash ${toHex(reason)}`)
  }
  for (const { at, program, begins, opening, wish, takes, maxGives, speaksToMe, laws } of asks) {
    if (!speaksToMe && depth === 0 && !isMe(at)) { fact('Other account (not signed by you)', toHex(at)); continue }
    if (takes) {
      if (takes.kind === 'back') {
        const { kind: _k, taker: _t, amount: _a, ...more } = takes
        more satisfies Record<string, never>
        fact('Hands back to its owner', `from the account ${toHex(at)}`)
      } else {
        const { kind: _k, taker: _t, parts: _p, ...more } = takes
        more satisfies Record<string, never>
      }
    }
    if (isMe(at)) fact(begins ? 'Begins your account' : 'In your account', toHex(at))
    else {
      fact(begins ? 'Begins the account' : 'In the account', toHex(at))
      if (opening) opened(opening)
    }
    for (const law of laws) {
      fact(law.mode === 'proved' ? 'Law (proved)' : 'Law (tested)', `${law.name}: ${law.sentence}`)
      if (law.mode === 'tested') warnings.push(`Law “${law.name}” on ${toHex(at)} is tested at each step rather than proved in advance.`)
    }
    if (!isAccount(program) && !isTerms(program) && maxGives !== null) {
      if (maxGives.length === 0) fact('At most may leave', `nothing from ${toHex(at)}`)
      else for (const cap of maxGives) fact('At most may leave', `${some(cap.max, cap.of)} from ${toHex(at)}`)
      warnings.push(`The account ${toHex(at)} runs a law-governed program whose own state changes are not read by this window; at most the capped amounts above may leave it.`)
    }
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
  const [only] = pays, justPays = (w: AccountWish | null) => w?.kind === 'act' && w.word === null && w.wants.length + w.rights.length + w.revokes.length + w.notes.length === 0
  // Their own account's first payment begins it, with nothing in it that its id doesn't say
  const plain = only && lines.length === 1 && review.freezes.length === 0 && !review.book && deal.definitions.length === 0 && deal.wants.length === 0 && !isMe(only.to) && !asks.some(a => a.terms || !isAccount(a.program) && !isTerms(a.program)) && (asks.length === 0 ? isMe(only.from)
    : asks.length === 1 && asks[0]!.speaksToMe && only.from !== null && equalBytes(only.from, asks[0]!.at) && (!asks[0]!.begins || isMe(asks[0]!.at)) && justPays(asks[0]!.wish))
  const yes = plain ? `Pay ${sum(only)}` : lines.length + review.freezes.length + deal.definitions.length > 0 || review.book || asks.some(a => !isAccount(a.program) && !isTerms(a.program)) ? 'Sign this transaction' : 'Change the account'
  return { title: `${yes}?`, yes, facts, words, warnings }
}
function textOf(bytes: Uint8Array): string {
  try { return new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(bytes) } catch { return toHex(bytes) }
}

/** The name by which `describe` finds an asset. */
const idOf = ({ definition, unit }: AssetNamed): string => { const id = assetId(definition); return toHex(unit ? unitAsset(id, unit) : id) }
const unreadable = () => new NotShown('The page asks for something that can\'t be read.')

/** Transactions for a window that knows these programs. */
export const transactionKind = (programs: Readable): ApprovalKind => ({
  kind: TRANSACTION,
  async show({ of }) {
    const { creator, who: asked, deal: dealBytes, own: ownBytes, assets: given, names = {} } = (of ?? {}) as TransactionAsked
    if (typeof creator !== 'string' || !/^[0-9a-f]{64}$/u.test(creator) || !(asked instanceof Uint8Array) || !(dealBytes instanceof Uint8Array) || !(ownBytes instanceof Uint8Array) || !Array.isArray(given)) throw unreadable()
    // Copies: what is shown is what is signed, whatever the page still holds
    const who = Uint8Array.from(asked)
    let what: Signable, assets: Map<string, AssetNamed>
    try {
      what = { deal: Deal.decode(Uint8Array.from(dealBytes)), own: Own.decode(Uint8Array.from(ownBytes)) }
      assets = new Map((structuredClone(given) as AssetNamed[]).map(a => {
        if (a.name !== undefined && typeof a.name !== 'string') throw unreadable()
        if (!Number.isSafeInteger(a.definition.displayDecimals) || a.definition.displayDecimals < 0 || a.definition.displayDecimals > 18) throw unreadable()
        return [idOf(a), a]
      }))
    } catch { throw unreadable() }
    const shown = describe(what, who, programs, {
      asset(id) {
        const a = assets.get(id)
        if (!a) throw new NotShown('The page doesn\'t say which asset this is about.')
        return a
      },
    })
    // Their own key and account are "you", whatever a page calls them; only valid 32-byte hex IDs may be named
    const inIt = shown.facts.map(([, value]) => value).join(' '), own = new Set([who, ...programs.accounts.map(p => personOf(p, who).at)].map(toHex))
    const called = Object.entries(names)
      .filter(([id, name]) => /^[0-9a-f]{64}$/u.test(id) && typeof name === 'string' && !assets.has(id) && !own.has(id) && inIt.includes(id))
      .map(([id, name]) => ({ who: `The page calls ${id}`, text: name.slice(0, MAX_NAME) }))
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
