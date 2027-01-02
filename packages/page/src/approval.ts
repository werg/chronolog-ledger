/**
 * A transaction in the approval window (Chronolog's docs/APPROVALS.md): what it does, from its own bytes, and the signature of the person's key there. The window is on an
 * origin of its own, so a page that means harm can't sign for them, and gets no further than what they allowed it.
 *
 * Nothing here is taken from the page's words: all of it is in the bytes that are signed, or is found by a hash in them, as an asset's definition, a contract's module, a statement and
 * what a contract alone is shown are. What can't be shown nobody is asked about.
 *
 * It says three things apart, and which is which: **what moves**, which the book sees to whatever a contract does (the facts); **what is proved**, the laws that whoever serves the
 * window pinned; and **what a contract's maker says**, which is their word and stands apart in `words` (`told.ts`).
 */
import { approvalPurpose, checkedRows, NotShown, type ApprovalKind, type ShownWrite } from '@chronolog/peer-session/approval-window'
import {
  accountId, assetId, contentRef, Deal, DealPlan, equalBytes, mldsa65PublicKeyFromSeedSync, onceUntil, Own, principalId, sha256, SignedStatement, stateKey, suppliedAsset, toHex, treeRowPath, unitAsset, utf8,
} from '@chronolog-ledger/core'
import { formatAmount, keySigner, mayAsk, OpenBody, ownerOf, placeInList, reviewIntent, rowKeyOf, rowOf, sheet, terms as under, toldRow, toSign, personOf, wordsOf as wordsIn, type AccountRules, type AskedPart, type Beside, type ContractWords, type AccountOpening, AccountWish, type Concern, type Group, type LawDescription, type RightTerms, type Shown, type Signable, type Sum, type ToldLine } from '@chronolog-ledger/kit'
import { TRANSACTION, type AssetNamed, type TransactionAsked } from './asked.js'
import { isCut, linesText, type Around } from './told.js'
import type { Approved } from './worker.js'

/** What `describe` may go by: each throws for what isn't there. */
export interface Lookup {
  asset(id: string): AssetNamed
  /** The module of that hash, where the page gave it. */
  module?(id: string): Uint8Array | null
  /** What stood in a contract's state, by what the log's signers signed, and up to when they say so. `value` null: nothing. */
  row?(at: Uint8Array, key: Uint8Array): { readonly throughMs: bigint; readonly value: Uint8Array | null } | null
}
/**
 * The programs whose own words a window says in its own, by their ids: accounts that several decide about (`account.wasm`) and accounts for something set aside (`terms.wasm`). `laws`: what
 * whoever serves the window knows to be proved or tested of a program, never what a page says. Any other contract is shown line by line, by the words of its module. `others: false`
 * asks about none of those: for a window that is to serve just these.
 */
export interface Readable {
  readonly accounts: readonly Uint8Array[]
  readonly terms: readonly Uint8Array[]
  /** Verified laws known to this approval window for a program (keyed by 64-hex program id, or a lookup function). */
  readonly laws?: ReadonlyMap<string, readonly LawDescription[]> | ((program: Uint8Array) => readonly LawDescription[])
  readonly others?: boolean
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
const UNKNOWN = 'It asks a program that this window doesn\'t know.', UNREAD = 'It tells a contract something that this window can\'t show.'
/** No more characters than this of what contracts are told, and no more rows of their state. What nobody reads to its end is no answer to what they sign. */
const MOST_SAID = 20_000, MOST_ROWS = 12
const WHY_NOT: Record<Concern['kind'], string> = {
  'unknown-program': UNREAD,
  'unknown-contract': UNREAD,
  'for-anybody': 'It would let anybody have something of yours for nothing.',
  'unlimited-right': 'It would let somebody take from an account of yours without any limit.',
  'ambiguous-terms': 'It leaves open which asset or recipient this account pays.',
}

/** What signing this does to `who`, in words. It throws `NotShown` for whatever it can't explain. */
export function describe(what: Signable & Beside, who: Uint8Array, programs: Readable, look: Lookup): ShownWrite & { readonly yes: string } {
  return describeAt(what, who, programs, look, 0)
}
function describeAt({ deal, own, brings, statements: stated }: Signable & Beside, who: Uint8Array, programs: Readable, look: Lookup, depth: number): ShownWrite & { readonly yes: string } {
  const seen = new Map<string, AssetNamed>(), isItsName = ({ name, definition: d }: AssetNamed) => name !== undefined && !LOOKS_LIKE_OURS.test(name) && equalBytes(sha256(utf8(name)), d.metadataDigest)
  const asset = (id: Uint8Array): AssetNamed => {
    const key = toHex(id), a = seen.get(key) ?? look.asset(key)
    if (!Number.isSafeInteger(a.definition.displayDecimals) || a.definition.displayDecimals < 0 || a.definition.displayDecimals > 18) throw unreadable()
    seen.set(key, a)
    return a
  }
  // Two assets can have one name, so each gets a number that its own lines below have too
  const label = (id: Uint8Array): string => { const a = asset(id), n = [...seen.keys()].indexOf(toHex(id)) + 1; return `${isItsName(a) ? `“${a.name!.slice(0, MAX_NAME)}”` : 'asset'} [${n}]` }
  const some = (amount: bigint, of: Uint8Array): string => { const { definition: d, unit } = asset(of); return unit ? `one unit of ${label(of)}` : `${formatAmount(amount, d.displayDecimals)} ${isItsName(asset(of)) ? '' : 'of '}${label(of)}` }
  /** An asset that only a contract's words name: the page needn't have given it. */
  const assetIf = (id: Uint8Array) => { try { return { label: label(id), some: (amount: bigint) => some(amount, id) } } catch { return null } }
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
  const { from: _sources, gives: _gives, wants: _wants, asks: _asks, logId: _logId, domainId: _domainId, once: _once, signers: _signers, definitions: _definitions, validFromMs: _from, validUntilMs: _until, shows: _shows, statements: _statements, ...unknown } = deal
  const { book: _book, rules: _rules, freezes: _freezes, ...unknownToo } = own
  unknown satisfies Record<string, never>
  unknownToo satisfies Record<string, never>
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
    const { at: _at, program: _program, first: _first, input: _input, brings: _brings, fuel: _fuel, reads: _reads, pays: _pays, maxGives: _maxGives, forSigners: _forSigners, ...more } = ask
    more satisfies Record<string, never>
  }
  /**
   * Whether this signature counts where an ask goes: whose money and rights somebody answers for. **It is no matter for what is shown.** No ask would happen without this signature, and a
   * contract that doesn't hear it can still give what is paid in to somebody else.
   */
  const hears = (a: { readonly at: Uint8Array; readonly forSigners: readonly Uint8Array[] | null }) => depth > 0 || isMe(a.at) || a.forSigners === null || a.forSigners.some(s => equalBytes(s, who))
  const isOther = (program: Uint8Array) => !isAccount(program) && !isTerms(program), others = new Map<string, ContractWords | null>(), broken = new Set<string>()
  for (const { at, program, first } of deal.asks) {
    // The ledger asks for that too. So the id of their own account says how it began
    if (first && !equalBytes(accountId({ program, ...first }), at)) throw unreadable()
    if (!isOther(program)) continue
    const key = toHex(program), module = programs.others === false ? null : look.module?.(key) ?? null
    if (!module) throw new NotShown(UNKNOWN)
    if (!equalBytes(contentRef(module), program)) throw unreadable()
    try { others.set(key, wordsIn(program, module)) } catch { others.set(key, null); broken.add(key) }
  }
  const find = { isAccount, isTerms, lawsOf, wordsOf: (program: Uint8Array) => others.get(toHex(program)) ?? null }
  // Every account to which this signature speaks may act on it, whether or not the page says it is theirs.
  // Asks whose `forSigners` explicitly excludes `who` never see `who` in `Question.signers` (`signature_scope_isolated`),
  // except inside a waiting plan (`depth > 0`) where `who`'s recorded word speaks regardless of `forSigners`, or on `who`'s own account.
  const accounts = deal.asks.filter(hears).map(a => a.at)
  // In a waiting plan their recorded word can count whatever an ask says, so its rights are looked at as if it did
  const review = reviewIntent({ deal: depth > 0 ? { ...deal, asks: deal.asks.map(a => ({ ...a, forSigners: null })) } : deal, own, ...brings && { brings }, ...stated && { statements: stated } }, [...me, ...accounts], find)
  const [concern] = review.concerns
  if (concern) throw new NotShown(WHY_NOT[concern.kind])
  if (review.statements.some(s => s.core === null || s.readings === null)) throw new NotShown('It rests on a statement that this window can\'t show.')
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
      ...holds === null ? [] : !isTerms(holds.program) ? (() => { throw new NotShown(UNREAD) })() : [`and may reserve it for ${to === null ? 'somebody' : 'them'} for up to ${span(holds.ms)}`],
      ...fromMs > 0n ? [`from ${timeText(fromMs)}`] : [], untilMs === null ? 'until it is ended' : `until ${timeText(untilMs)}`, ...passDepth > 0 ? [`and pass it on ${passDepth} times`] : []].join(', ')
  }
  const granted = (rights: AccountOpening['rights']) => { for (const r of rights) fact('New right', right(r.terms)) }
  const noted = (notes: AccountOpening['notes']) => { for (const n of notes) words.push({ who: `Kept in the account as ${textOf(n.key)}`, text: n.value === null ? '(taken away)' : textOf(n.value) }) }
  const opened = (o: AccountOpening) => {
    const { rules, rights, notes, ...more } = o
    more satisfies Record<string, never>
    ruled(rules); granted(rights); noted(notes)
  }
  const wished = (w: AccountWish, mine: boolean) => {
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
        let inner: Signable & Beside
        try {
          const { own: innerOwn, plan: innerPlan } = OpenBody.decode(w.plan)
          const plan = DealPlan.decode(innerPlan)
          inner = { ...brings && { brings }, deal: { ...plan, signers: [who], statements: [], shows: 0 }, own: Own.decode(innerOwn) }
        } catch { throw unreadable() }
        const shown = describeAt(inner, who, programs, look, depth + 1)
        fact('Agrees to a waiting plan', `${toHex(w.word)}, until ${timeText(w.untilMs)}`)
        for (const [k, v] of shown.facts) if (k !== 'Ledger' || v !== `${toHex(deal.logId)}/${deal.domainId}`) fact(`Waiting plan — ${k}`, v)
        for (const { who: whose, text } of shown.words ?? []) words.push({ who: `Waiting plan — ${whose}`, text })
        for (const warn of shown.warnings ?? []) warnings.push(`Waiting plan: ${warn}`)
        break
      }
      case 'unsay': fact(`Withdraws ${mine ? 'your' : 'somebody\'s'} word from a waiting plan`, toHex(w.word)); break
      case 'change':
        if (w.word !== null) fact('Uses the waiting word', toHex(w.word))
        break
      default: {
        const exhaustive: never = w
        void exhaustive
        throw unreadable()
      }
    }
  }

  const lawful = (at: Uint8Array, laws: readonly LawDescription[]) => {
    for (const law of laws) {
      fact(law.mode === 'proved' ? 'Law (proved)' : 'Law (tested)', `${law.name}: ${law.sentence}`)
      if (law.mode === 'tested') warnings.push(`Law “${law.name}” on ${toHex(at)} is tested at each step rather than proved in advance.`)
    }
  }
  let apart = 0, length = 0
  const aside = (whose: string, text: string) => {
    length += text.length
    if (length > MOST_SAID) throw new NotShown('It tells more than anybody would read here, so it can\'t be approved here.')
    words.push({ who: whose, text })
  }
  const around = (at: Uint8Array | null, row: Around['row']): Around => ({
    row, span, time: timeText, asset: assetIf,
    who: id => isMe(id) ? 'you' : at !== null && equalBytes(id, at) ? 'this contract' : asks.some(a => equalBytes(a.at, id)) ? 'an account that is asked here too' : null,
    apart: (what, text) => { apart++; aside(`Text ${apart}, which stands at ${what}`, text); return `text ${apart}, which stands apart here` },
  })
  const WHOSE = { first: 'What the contract begins with', input: 'What you tell the contract', brings: 'What the contract alone is shown' }
  /** What accounts are asked is said in this window's own words already. Each contract is told the bytes. */
  const BESIDE = { first: 'What begins the account', input: 'What is asked of the account', brings: 'What the account alone is shown' }
  const MAKER = 'This window read the values. The names, what stands in « » and what a number is said to stand for are the words of whoever made the contract, which nobody checked'
  const NO_WORDS = 'The names are those in its bytes'
  const draw = (whose: string, lines: readonly ToldLine[], named: boolean, with_: Around) => {
    // Its own place first: what stands apart from a line comes after it
    const at = words.length, text = linesText(lines, with_)
    aside(`${whose}. ${named ? MAKER : NO_WORDS}`, text)
    words.splice(at, 0, ...words.splice(-1))
    if (isCut(lines)) warnings.push(`${whose}: something in it is too long to show, and only its length and its hash stand there.`)
  }
  /** One thing that a contract is told. */
  const said = ({ at, program, words: its, begins }: AskedPart, ask: number, { part, lines, named }: NonNullable<AskedPart['told']>[number]) => {
    /** What stood in a row of its state by what the log's signers signed. */
    const rowAt = (prefix: string, key: Uint8Array | null) => {
      const seen = key && !begins ? look.row?.(at, key) ?? null : null
      return { seen, lines: seen?.value && its ? toldRow(its, prefix, seen.value) : null }
    }
    const with_ = around(at, prefix => { const row = its?.rows.find(r => r.prefix === prefix); return row ? rowAt(prefix, rowKeyOf(row, null)).lines : null })
    draw(isOther(program) ? `${WHOSE[part]} ${toHex(at)}` : `${BESIDE[part]} ${toHex(at)}, which runs the program ${toHex(program)}, as each contract here is told it too`, lines, named, with_)
    stands.told.push({ ask, part, lines })
    // Where a contract begins, nothing stands yet
    if (!its || begins) return
    const rows = new Set<string>()
    for (const [i, line] of lines.entries()) {
      const row = rowOf(its, line)
      if (!row) continue
      const { leaf, unit, key } = line, name = key ?? `no. ${(placeInList(lines, i) ?? 0) + 1}`, id = leaf.kind === 'bytes' ? toHex(leaf.bytes) : leaf.kind === 'uint' ? String(leaf.n) : ''
      // By the value that names it, or else by what the contract calls it, where its words say that the asset of a sum stands there
      const under = unit?.kind === 'row' ? `${name} ${id}` : JSON.stringify(row.prefix), once = row.key ? toHex(row.key) : under
      if (rows.has(once)) continue
      if (rows.size === MOST_ROWS) { warnings.push(`It names more of what stands in the contract ${toHex(at)} than is shown here.`); break }
      rows.add(once)
      const { seen, lines: stood } = rowAt(row.prefix, row.key)
      if (!seen) { warnings.push(`This window hasn't seen what stands in the contract ${toHex(at)} under ${under}${row.key ? '' : ', and can\'t tell which row that is'}.`); continue }
      const when = `What stood in the contract under ${under} at ${timeText(seen.throughMs)}. It can have changed since`
      if (stood) draw(when, stood, true, with_)
      else if (seen.value === null) aside(when, '• nothing')
      else warnings.push(`What stands in the contract ${toHex(at)} under ${under} can't be read by its words.`)
    }
  }
  /** What a program is told beside what it is asked. */
  const besides = (i: number) => {
    const { at, first, reads, forSigners } = deal.asks[i]!
    // Only an ask that names no signers may rest on accounts (`hear`)
    const signers = forSigners ?? deal.signers, before = forSigners === null ? deal.asks.slice(0, i).map(a => a.at) : []
    const those = forSigners === null && depth > 0 ? 'whoever signs it in the end' : signers.length === 0 ? 'nobody who signs' : `only ${signers.map(person).join(', ')}`
    fact('Whose word counts', `${toHex(at)} hears ${those}${before.length === 0 ? ', and no account' : `, and these accounts if they agree: ${before.map(toHex).join(', ')}`}${hears(deal.asks[i]!) ? '' : '. Your signature doesn\'t count there. What is asked happens only if you sign, all the same'}`)
    stands.heard.push({ ask: i, signers, accounts: before })
    if (first && !isMe(at)) { fact('Made with the number', `${toHex(first.salt)}, for ${toHex(at)}`); stands.salts.push({ ask: i, salt: first.salt }) }
    for (const r of reads) { fact(`${isOther(deal.asks[i]!.program) ? 'The contract' : 'The account'} also reads`, `what stands in ${person(r.at)} under ${keyText(r.key)}`); stands.reads.push({ ask: i, ...r }) }
  }
  /** A contract that this window doesn't know: what it could let go, which the book sees to, and then what its maker says. */
  const other = (a: AskedPart, i: number) => {
    const { at, program, begins, laws, told = [], mayLeave } = a
    fact(begins ? 'Begins the contract' : 'In the contract', `${toHex(at)}, which runs the program ${toHex(program)}`)
    lawful(at, laws)
    besides(i)
    if (!mayLeave.some(l => !l.made)) fact('May leave the contract', 'nothing')
    for (const l of mayLeave) {
      const to = `, and only ${l.to.length === 0 ? '' : `to ${either(l.to)}, or `}to be destroyed`, issuer = asset(l.of).definition.issuerPrincipalId
      if (!l.made) fact('May leave the contract', `${l.most === null ? `anything that it holds of ${label(l.of)}` : `at most ${some(l.most, l.of)}`}${to}`)
      else fact('The contract may make', equalBytes(issuer, at) ? `${l.most === null ? `as much ${label(l.of)} as it likes` : `at most ${some(l.most, l.of)}`}${to}` : `nothing of ${label(l.of)}, which it didn't issue`)
      stands.mayLeave.push({ ask: i, ...l })
    }
    fact('Inside the contract', 'What you have there, or have coming from it, can change by its rules. This window doesn\'t check them')
    for (const t of told ?? []) said(a, i, t)
    if (mayLeave.some(l => !l.made && l.most === null && !(l.to.length > 0 && l.to.every(isMe)))) warnings.push(`Nothing limits how much the contract ${toHex(at)} gives away of what it holds.`)
    if (broken.has(toHex(program))) warnings.push(`The words in the contract ${toHex(at)} can't be shown: they are broken, or could pass for something else. Be careful with it.`)
    else if (others.get(toHex(program)) === null) warnings.push(`The contract ${toHex(at)} doesn't say what anything that it is told means. Only go on if you know.`)
    else if ((told ?? []).some(t => !t.named)) warnings.push(`The contract ${toHex(at)} is told something that doesn't fit its own words.`)
  }

  const { lines, wants, pays, makes, destroys, asks } = review, mine = sheet(lines, me), contracts = asks.some(a => isOther(a.program))
  /** What was put on the screen of all that moves, as it is put there: `mayAsk` holds the deal against it. */
  const stands = {
    nets: [] as { of: readonly Uint8Array[]; gives: Sum[]; gets: Sum[] }[], goes: [] as (typeof pays)[number][], destroys: [] as Sum[],
    told: [] as Shown['told'][number][], mayLeave: [] as Shown['mayLeave'][number][], statements: [] as Shown['statements'][number][], shows: 0,
    reads: [] as Shown['reads'][number][], heard: [] as Shown['heard'][number][], salts: [] as Shown['salts'][number][], wants: [] as Shown['wants'][number][],
  }
  /** Each sum is noted as it is said. */
  const says = (of: readonly Uint8Array[], { gives, receives }: ReturnType<typeof sheet>, out: (s: Sum) => void, into: (s: Sum) => void) => {
    const net = { of, gives: [] as Sum[], gets: [] as Sum[] }
    stands.nets.push(net)
    for (const s of gives) { out(s); net.gives.push(s) }
    for (const s of receives) { into(s); net.gets.push(s) }
  }
  says(me, mine, s => { fact('You give', sum(s)) }, s => { fact('You get', sum(s)) })
  // Self-transfers net to zero in `sheet`, yet can prove bearer key-asset membership to `account.wasm`, so show them explicitly
  for (const g of deal.gives) {
    const s = deal.from[g.from]
    if (s?.kind === 'account' && isMe(s.owner) && g.to.kind === 'account' && equalBytes(g.to.owner, s.owner)) {
      fact('Shows you hold', some(g.amount, s.resourceId))
    }
  }
  for (const { at } of asks) {
    if (isMe(at)) continue
    says([at], sheet(lines, [at]), s => { fact('Leaves an account', `${toHex(at)}: ${sum(s)}`) }, s => { fact('Comes into an account', `${toHex(at)}: ${sum(s)}`) })
  }
  for (const w of wants) { fact(isMe(w.to) ? 'You get at least' : 'Somebody gets at least', `${isMe(w.to) ? '' : `${toHex(w.to)}: `}${sum(w)}`); stands.wants.push(w) }
  for (const g of deal.gives) if (g.owed) { const s = deal.from[g.from]; if (s) fact('Counts as no price', `the ${some(g.amount, s.kind === 'account' ? s.resourceId : suppliedAsset(s))} ${s.kind === 'account' ? `from ${person(s.owner)}` : 'made here'} ${g.to.kind === 'account' ? `to ${person(g.to.owner)}` : 'to be destroyed'}: it is said to be theirs already`) }
  for (const p of pays) { fact('Goes to', `${person(p.to)}: ${sum(p)}${isMe(p.from) ? '' : p.from === null ? ', which is made here' : `, from ${person(p.from)}`}`); stands.goes.push(p) }
  for (const { at, terms: t } of asks) {
    if (!t) continue
    const { owner, of, amount, reference, ...rest } = t
    // Whose money goes in isn't said by the terms: they name whose it is from then on
    const payers = lines.filter(l => !!l.to && equalBytes(l.to, at)).map(ownerOf), mineIn = payers.length > 0 && payers.every(isMe)
    fact(mineIn ? (isMe(owner) ? 'You set aside' : `You set aside for ${person(owner)}`) : `Set aside for ${person(owner)}`, `${some(amount, of)} in the account ${toHex(at)}: ${conditions(rest, of, false)}${reference === null ? '' : `. It is for ${toHex(reference)}`}`)
  }
  for (const s of makes) fact('Makes', sum(s))
  for (const s of destroys) { fact('Destroys', sum(s)); stands.destroys.push(s) }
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
  for (const [i, ask] of asks.entries()) {
    const { at, program, begins, opening, wish, takes, laws } = ask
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
    if (isOther(program)) { other(ask, i); continue }
    for (const t of ask.told ?? []) said(ask, i, t)
    if (isMe(at)) fact(begins ? 'Begins your account' : 'In your account', toHex(at))
    else {
      fact(begins ? 'Begins the account' : 'In the account', toHex(at))
      if (opening) opened(opening)
    }
    lawful(at, laws)
    besides(i)
    if (wish) wished(wish, hears(ask))
  }
  // Each contract is told of all that the deal names as a place to give from, also where nothing does
  if (contracts) {
    // They are told each give of the signers, also one that stands above only in a sum
    for (const g of deal.gives) {
      const s = deal.from[g.from]
      if (!s) continue
      const of = s.kind === 'account' ? s.resourceId : suppliedAsset(s), from = s.kind === 'account' ? s.owner : null, to = g.to.kind === 'account' ? g.to.owner : null
      if (to && pays.some(p => equalBytes(p.to, to) && equalBytes(p.resourceId, of) && p.amount === g.amount && (from ? p.from !== null && equalBytes(p.from, from) : p.from === null))) continue
      fact('A signer gives', `${some(g.amount, of)}, ${from ? `from ${person(from)}` : 'made here'}, ${to ? `to ${person(to)}` : 'to be destroyed'}`)
    }
    const used = new Set([...deal.gives, ...asks.flatMap(a => a.wish && 'gives' in a.wish ? a.wish.gives : [])].map(g => g.from))
    for (const [i, s] of deal.from.entries()) {
      const made = s.kind === 'supply', of = made ? suppliedAsset(s) : s.resourceId, is = (at: Uint8Array | null) => !made && at !== null && equalBytes(at, s.owner)
      if (used.has(i) || lines.some(l => is(ownerOf(l)) && equalBytes(l.resourceId, of)) || stands.mayLeave.some(l => l.made === made && equalBytes(l.of, of) && (made || is(asks[l.ask]!.at)))) continue
      fact('Also names', `${made ? 'the making' : `what ${person(s.owner)} ${isMe(s.owner) ? 'have' : 'has'}`} of ${assetIf(of)?.label ?? toHex(of)}. None of it is said to move`)
    }
  }
  for (const { digest, core, kind, readings } of review.statements) {
    fact('Rests on a statement', `${digest}, signed by ${core!.signers.map(person).join(', ')}${kind === null ? `. No contract here names its kind, ${toHex(core!.typeId)}` : `. Its kind is ${JSON.stringify(kind)}`}`)
    // None may say for another what it means: each goes by its own words
    for (const { by, lines: its, named } of readings!) {
      draw(`What the statement ${digest} says${by.length === 0 ? '' : ` by the words of the contract ${by.map(toHex).join(' and ')}`}`, its, named, around(null, () => null))
      if (by.length > 0 && !named) warnings.push(`The statement ${digest} doesn't fit the words of the contract ${by.map(toHex).join(' and ')}.`)
      stands.statements.push({ core: core!, lines: its })
    }
  }
  if (deal.shows > 0) { fact('Rows of other ledgers', `Whoever enters this can add up to ${deal.shows} bytes of them, and its contracts go by those. Your signature doesn't say which`); stands.shows = deal.shows }
  if (depth > 0 && contracts) fact('Whoever enters it', 'can add statements and rows of other ledgers, and its contracts go by those')
  const cosigners = deal.signers.filter(s => !equalBytes(s, who))
  if (cosigners.length > 0) fact('Signs too', cosigners.map(toHex).join(', '))
  if (deal.validFromMs !== null) fact('Not before', timeText(deal.validFromMs))
  if (deal.validUntilMs !== null) fact('Until', timeText(deal.validUntilMs))
  else if (contracts) {
    const until = onceUntil(deal.once.id)
    if (until !== null) fact('Until', timeText(BigInt(until) * 60_000n))
    else warnings.push('It names no time until which it holds. Whoever has it can enter it much later, when the contract stands differently.')
  }
  if (review.book) fact('Announces', 'the money book that the rules of the ledger name. It takes the place of the one that stands now')
  if (review.rules !== null) fact('If the rules of the ledger change', 'this counts no more')
  ends(person)
  // Once more over the deal by itself, against what stands there by now. `review-guard.wasm` decides, which is proved over its bytes
  if (!mayAsk(deal, me, find, hears, { ...stands, concerns: review.concerns.length, ambiguous: review.concerns.some(c => c.kind === 'ambiguous-terms') })) throw new NotShown('This window can\'t show all that it does, so it can\'t be approved here.')

  // The title names a payment only where that is all there is: from them, or from an account that is asked for just that
  const [only] = pays, justPays = (w: AccountWish | null) => w?.kind === 'act' && w.word === null && w.wants.length + w.rights.length + w.revokes.length + w.notes.length === 0
  // Their own account's first payment begins it, with nothing in it that its id doesn't say
  const plain = only && lines.length === 1 && review.freezes.length === 0 && !review.book && deal.definitions.length === 0 && deal.wants.length === 0 && !isMe(only.to) && !asks.some(a => a.terms || isOther(a.program)) && deal.statements.length + deal.shows === 0 && (asks.length === 0 ? isMe(only.from)
    : asks.length === 1 && asks[0]!.speaksToMe && only.from !== null && equalBytes(only.from, asks[0]!.at) && (!asks[0]!.begins || isMe(asks[0]!.at)) && justPays(asks[0]!.wish))
  const yes = plain ? `Pay ${sum(only)}` : lines.length + review.freezes.length + deal.definitions.length > 0 || review.book ? 'Sign this transaction' : 'Change the account'
  // Whatever else it does, a contract that only its maker vouches for comes first
  if (contracts) return { title: 'Let a contract act on your word?', yes: 'Let it act', facts, words, warnings }
  return { title: `${yes}?`, yes, facts, words, warnings }
}
function textOf(bytes: Uint8Array): string {
  try { return new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(bytes) } catch { return toHex(bytes) }
}

/** The key of a row: a plain word in quotes, or its bytes. */
const keyText = (key: Uint8Array): string => { const text = textOf(key); return /^[\x21-\x7e]+$/u.test(text) && !/^(?:[0-9a-f]{2})+$/u.test(text) ? JSON.stringify(text) : toHex(key) }

/** A place in the log's state tree, to compare. */
const pathText = (path: readonly unknown[]): string => JSON.stringify(path.map(x => x instanceof Uint8Array ? { bytes: toHex(x) } : typeof x === 'bigint' ? { n: String(x) } : x))
/** The name by which `describe` finds an asset. */
const idOf = ({ definition, unit }: AssetNamed): string => { const id = assetId(definition); return toHex(unit ? unitAsset(id, unit) : id) }
const unreadable = () => new NotShown('The page asks for something that can\'t be read.')

/** Transactions for a window that knows these programs. */
export const transactionKind = (programs: Readable): ApprovalKind => ({
  kind: TRANSACTION,
  async show({ of }) {
    const { creator, who: asked, deal: dealBytes, own: ownBytes, assets: given, names = {}, programs: modules = [], brings = [], statements = [], rows = null } = (of ?? {}) as TransactionAsked
    if (typeof creator !== 'string' || !/^[0-9a-f]{64}$/u.test(creator) || !(asked instanceof Uint8Array) || !(dealBytes instanceof Uint8Array) || !(ownBytes instanceof Uint8Array) || !Array.isArray(given) || ![modules, brings, statements].every(all => Array.isArray(all) && all.every(x => x instanceof Uint8Array))) throw unreadable()
    // Copies: what is shown is what is signed, whatever the page still holds
    const who = Uint8Array.from(asked)
    let what: Signable & Beside, assets: Map<string, AssetNamed>, code: Map<string, Uint8Array>, seen: ReturnType<typeof checkedRows> | null
    try {
      what = { deal: Deal.decode(Uint8Array.from(dealBytes)), own: Own.decode(Uint8Array.from(ownBytes)), brings: brings.map(b => Uint8Array.from(b)), statements: statements.map(b => SignedStatement.decode(Uint8Array.from(b))) }
      code = new Map(modules.map(b => { const module = Uint8Array.from(b); return [toHex(contentRef(module)), module] }))
      seen = rows === null ? null : checkedRows(rows, toHex(what.deal.logId), what.deal.domainId)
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
      module: id => code.get(id) ?? null,
      row(at, key) {
        const path = pathText(treeRowPath(what.deal.domainId, stateKey(at, key))), row = seen?.rows.find(r => pathText(r.path) === path)
        return seen && row ? { throughMs: BigInt(seen.throughMs), value: row.found === false ? null : row.value as Uint8Array } : null
      },
    })
    // Their own key and account are "you", whatever a page calls them; only valid 32-byte hex IDs may be named
    const inIt = [...shown.facts.map(([, value]) => value), ...(shown.words ?? []).flatMap(w => [w.who, w.text])].join(' '), own = new Set([who, ...programs.accounts.map(p => personOf(p, who).at)].map(toHex))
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
