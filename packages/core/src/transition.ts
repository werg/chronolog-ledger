import { decodeCanonicalCbor, DEFAULT_DECODE_LIMITS, encodeCanonicalCbor } from '@chronolog/peer-session/canonical'
import { array, expectTag, text, uint } from './cbor.js'
import { amount, canonical, choice, Codec, domainId, flag, id, list, nullable, oneOf, raw, record, signature, str, u32, u64, where, type Of } from './codec.js'
import { compareBytes, concatBytes, encodeUtf8LenPrefixed, equalBytes, fixedBytes, prefixedHash, sha256, toHex, utf8 } from './ids.js'
import type { Bytes32 } from './types.js'
import type { U256 } from './u256.js'

/**
 * Spec 03 & Spec 11 §2: canonical types (`rules` -> `book` -> `contracts`).
 * Exact mirror of `crates/book/src/{types,gives,ask,work}.rs` and `crates/rules/src/{types,config,freezing}.rs`.
 */

/** Default notice period for book and contract program exchanges: 4 days (Spec 05 §5). */
export const DEFAULT_NOTICE_MS = 4n * 86_400_000n

export const Definition = record({
  kind: oneOf('fungible', 'non-fungible'),
  originLogId: id,
  originDomainId: domainId,
  /** Somebody, or an account with a program. */
  issuerPrincipalId: id,
  /** Who can freeze what others have of it: somebody who signs, or a thing that is asked. Null: nobody ever. */
  freezer: nullable(id),
  salt: id,
  displayDecimals: u32,
  /** Who may make more of it: only the transition that defines it, or its issuer, who signs or is a thing that is asked. */
  mintedBy: oneOf('nobody', 'issuer'),
  /** The most of it there may be at a time. */
  maxSupply: nullable(amount),
  metadataDigest: id,
})
export type Definition = Of<typeof Definition>

function marked(value: Bytes32, freezable: boolean): Bytes32 {
  const out = Uint8Array.from(value)
  out[31] = (out[31]! & ~1) | Number(freezable)
  return out
}
/** Whether somebody can freeze what others have of this, told from its id alone. */
export const canFreeze = (what: Bytes32): boolean => (fixedBytes(what)[31]! & 1) === 1
/** Whether `owner` is frozen in this asset has a topic of its own, which only the asset's freezer ever writes. */
export const frozenId = (owner: Bytes32, what: Bytes32): Bytes32 => prefixedHash('chronolog-ledger/frozen/v1', fixedBytes(owner), fixedBytes(what))
/** An asset is called by all that is said of it, so nobody can put another in its place. The last bit says whether it has a freezer. */
export const assetId = (d: Definition): Bytes32 => marked(prefixedHash('chronolog-ledger/asset/v1', Definition.encode(d)), d.freezer !== null)
export const SupplyRecord = record({ totalMinted: amount, totalBurned: amount, circulating: amount })
export type SupplyRecord = Of<typeof SupplyRecord>

const SUPPLY = { resourceId: id, unit: nullable(id) }
export interface SupplyOf { readonly resourceId: Bytes32; readonly unit: Bytes32 | null }

/** Where a deal gives from: an account in one asset, or what there isn't yet of an asset or of one unit of a collection. A give from that makes it. */
export const Source = choice({ account: { owner: id, resourceId: id }, supply: SUPPLY })
export type Source = Of<typeof Source>

/** Where a give goes: to an account, or back to the supply, which destroys it. */
export const To = choice({ account: { owner: id }, supply: SUPPLY })
export type To = Of<typeof To>

/**
 * So much goes out of one of those the deal gives from (`from`: its place there). `owed`: it is theirs already, by the word of who gives it, such as what comes
 * back to them: it pays for nothing that is asked for them (Spec 28 §13).
 */
export const Give = record({ to: To, from: u32, owed: flag, amount })
export type Give = Of<typeof Give>

/** What somebody has to get from others in all. Anybody may be wanted for: all that it can do is to refuse. */
export const Want = record({ of: id, to: id, amount })
export type Want = Of<typeof Want>

/** A row of another account's state (a program reads its own directly, Spec 03 §2.2). */
export const StateKey = record({ at: id, key: raw })
export type StateKey = Of<typeof StateKey>

export const Pays = record({ of: id, to: id })
export type Pays = Of<typeof Pays>

/** At least so much of this asset is left in the account once the deal is through. */
export const Keep = record({ of: id, amount })
export type Keep = Of<typeof Keep>

/** How far a word goes beyond its own account: nowhere, to the whole deal, or to what these accounts are asked here. */
export const Agrees = choice({ no: {}, deal: {}, to: { accounts: list(id) } })
export type Agrees = Of<typeof Agrees>

/** What a contract that says yes tells `book` (Spec 28 §13). `relies`: whose agreement it went by, each asked before it. Refusals use Chronolog's `no:<number>` code. */
export const Word = record({ gives: list(Give), keeps: list(Keep), wants: list(Want), agrees: Agrees, relies: list(id) })
export type Word = Of<typeof Word>

/** Per-asset spend ceiling for an ask (Spec 18 §6). */
export const GivesCap = record({ of: id, max: amount })
export type GivesCap = Of<typeof GivesCap>

/** All that an account with a program begins with: the program, a salt that sets two equal ones apart, and what the program is told then (Spec 28 §13.4). */
export const First = record({ program: id, salt: id, input: raw })
export type First = Of<typeof First>
/** What an account with a program is called, by all that it begins with. So its id is known before it begins, and whoever begins it can choose nothing in it. */
export const accountId = (first: First): Bytes32 => prefixedHash('chronolog-ledger/account', First.encode(first))
/** What begins an account where it is asked: with the program of the ask, all that its id is the hash of. */
export const Begins = record({ salt: id, input: raw })
export type Begins = Of<typeof Begins>
/** What a program below is asked its bound of: what it begins with, if it begins, and what is wanted of it. */
export const Told = record({ first: nullable(raw), input: nullable(raw) })
export type Told = Of<typeof Told>

/**
 * An account with a program that a `Deal` asks (Spec 04, Spec 03 §2.1). `first`: it begins here, and `at` is the hash of the program, the salt and the input.
 * `input`: what is wanted of it, null only where it begins and that is all.
 */
export const Ask = record({
  at: id,
  program: id,
  first: nullable(Begins),
  input: nullable(raw),
  brings: nullable(id),
  reads: list(StateKey),
  pays: list(Pays),
  fuel: u32,
  maxGives: nullable(list(GivesCap)),
  forSigners: nullable(list(id)),
})
export type Ask = Of<typeof Ask>

export const Once = record({ at: id, id })
export type Once = Of<typeof Once>

export const Freeze = record({ owner: id, resourceId: id, unit: nullable(id), freeze: flag, reason: id })
export type Freeze = Of<typeof Freeze>

export const Frozen = record({ atMs: u64, owner: id, reason: id, resourceId: id })
export type Frozen = Of<typeof Frozen>

// ---- Spec 03 §2.1: The entry in layers ----

/** What a program below uses, as it said itself, word for word: `[name, how]`, and `[name, how, turn]` where it isn't in the first turn. */
export interface TopicUse { readonly name: string; readonly how: string; readonly turn?: number }
/** How Chronolog's runner tells it apart, in one word. */
export const topicUse = ({ name, how, fixed, spends, turn = 0 }: { readonly name: string; readonly how: 'read' | 'write' | 'add'; readonly fixed?: true; readonly spends?: true; readonly turn?: number }): TopicUse =>
  ({ name, how: spends ? 'spend' : fixed ? 'fixed' : how, ...turn > 0 && { turn } })
const HOWS: readonly string[] = ['add', 'fixed', 'read', 'spend', 'write']
/** Chronolog's `MAX_BATCH_NAME_BYTES`, and its `MAX_BATCH_USES`, which no turn is beyond. */
const MAX_NAME = 512, MAX_TURN = 512
export const TopicUse = new Codec<TopicUse>(({ name, how, turn = 0 }) => array([text(name), text(how), ...turn > 0 ? [uint(BigInt(turn))] : []]), v => {
  const [name, how, turn, ...more] = expectTag(v, 'array').items
  if (!name || !how || more.length) throw new TypeError('unexpected use of a topic')
  const at = turn && Number(u64.read(turn))
  if (at === 0) throw new TypeError('unexpected use of a topic')
  const use = { name: str.read(name), how: str.read(how), ...at && { turn: at } }
  // What the runner can't read is no use: a book that handed it on would itself be what nobody can read
  if (!HOWS.includes(use.how) || (at ?? 0) > MAX_TURN || utf8(use.name).length > MAX_NAME || use.name !== '' && use.name.split('/').includes('')) throw new TypeError('unexpected use of a topic')
  return use
})

export const NeedsBelow = record({ uses: list(TopicUse), signers: list(id) })
export type NeedsBelow = Of<typeof NeedsBelow>

export const StatementCore = record({ logId: id, domainId, typeId: id, signers: list(id), payload: canonical })
export type StatementCore = Of<typeof StatementCore>

export const SignedStatement = record({ core: StatementCore, signatures: list(signature) }).part()
export type SignedStatement = Of<typeof SignedStatement>

/** What a transaction's signers agree to about money and contracts (Spec 03 §2.1). */
export const Deal = record({
  asks: list(Ask),
  from: list(Source),
  once: Once,
  gives: list(Give),
  logId: id,
  shows: u32,
  wants: list(Want),
  signers: list(id),
  domainId,
  statements: list(id),
  definitions: list(Definition),
  validFromMs: nullable(u64),
  validUntilMs: nullable(u64),
})
export type Deal = Of<typeof Deal>

/** The plan part of a `Deal`: everything except `signers`, `statements`, and `shows` (Spec 03 §2.1). */
export const DealPlan = record({
  asks: list(Ask),
  from: list(Source),
  once: Once,
  gives: list(Give),
  logId: id,
  wants: list(Want),
  domainId,
  definitions: list(Definition),
  validFromMs: nullable(u64),
  validUntilMs: nullable(u64),
})
export type DealPlan = Of<typeof DealPlan>

/** Rules' own part of an entry, opaque to `book` and vaults (`own = SHA-256(CBOR(Own))`, Spec 03 §2.1). */
export const Own = record({
  /** It announces the money book that the rules name, which takes the place of the one that stands from `bookFrom` on. */
  book: flag,
  rules: nullable(id),
  freezes: list(Freeze),
})
export type Own = Of<typeof Own>

export const EMPTY_OWN: Own = { book: false, rules: null, freezes: [] }
export const EMPTY_OWN_BYTES: Uint8Array = Own.encode(EMPTY_OWN)
export const EMPTY_OWN_HASH: Bytes32 = sha256(EMPTY_OWN_BYTES)
export const ownHash = (own: Own): Bytes32 => sha256(Own.encode(own))
/** The rules' part as an entry has it. Null: they are told nothing, which has no other form. */
export const ownPart = (own: Own): Uint8Array | null => { const bytes = Own.encode(own); return equalBytes(bytes, EMPTY_OWN_BYTES) ? null : bytes }
export const ownOf = (part: Uint8Array | null): Own => part ? Own.decode(part) : EMPTY_OWN

/** What the money book is asked (Spec 03 §2.1). */
export const Below = record({
  fuel: u32,
  input: raw,
  /** The book that stands from when another one was announced until that takes its place, and what it said that it needs. Null: the one that the rules name, of which they know that. */
  other: nullable(record({ needs: NeedsBelow, program: id })),
})
export type Below = Of<typeof Below>

/** What the log carries as an entry's payload (Spec 03 §2.1). `signatures`: one place for each of the deal's signers, null for whoever writes the entry. */
export const Payload = record({
  own: nullable(raw),
  book: Below,
  signatures: list(nullable(signature)),
})
export type Payload = Of<typeof Payload>

/** Input handed to the money book by `rules` or a vault's `judge` (Spec 03 §2.1). */
export const BookInput = record({
  /** The hash of the rules' part. Null: they were told nothing. */
  own: nullable(id),
  deal: Deal,
  brings: list(raw),
  /** What each ask needs, in the order of the asks, as its program says it. */
  needs: list(NeedsBelow),
  changes: list(id),
  statements: list(SignedStatement),
  freezeAssets: list(id),
})
export type BookInput = Of<typeof BookInput>

/** A change of a contract's program that the rules hand down. The stock ones never do (Spec 04 §6). */
export const ProgramChange = choice({
  next: { topic: str, fromMs: u64, program: nullable(id), config: nullable(raw), notice: nullable(u64), stops: nullable(flag) },
  notice: { topic: str, notice: u64 },
  stays: { topic: str },
})
export type ProgramChange = Of<typeof ProgramChange>
/** What the rules give the book beside its input. The signatures stand in no input: what is signed can't hold them. */
export const RulesToBook = record({ changes: list(ProgramChange), signatures: list(nullable(signature)), checkFreezes: list(record({ resourceId: id, unit: nullable(id) })) })
export type RulesToBook = Of<typeof RulesToBook>

// ---- Configuration & rules identity ----

export const BookConfig = record({
  format: oneOf('chronolog-ledger/book-config/1'),
  maxFuel: u64,
  noticeMs: u64,
  /** Others check each of its steps, so none may be too large to be shown. */
  checkable: flag,
})
export type BookConfig = Of<typeof BookConfig>
export const bookConfig = (c: { readonly maxFuel: bigint; readonly noticeMs?: bigint; readonly checkable?: boolean }): BookConfig => ({
  format: 'chronolog-ledger/book-config/1',
  maxFuel: c.maxFuel,
  noticeMs: c.noticeMs ?? DEFAULT_NOTICE_MS,
  checkable: c.checkable ?? false,
})

export const Home = record({ logId: id, domainId, source: nullable(str) })
export type Home = Of<typeof Home>

export const RulesConfig = record({
  book: id,
  home: nullable(Home),
  format: oneOf('chronolog-ledger/rules-config/1'),
  maxFuel: u64,
  /** From when this money book is to stand, once an entry has announced it (`Own.book`); null: the one that the ledger began with. */
  bookFrom: nullable(u64),
  noticeMs: u64,
  bookConfig: raw,
})
export type RulesConfig = Of<typeof RulesConfig>
export const rulesConfig = (c: {
  readonly book: Bytes32
  readonly maxFuel: bigint
  readonly bookMaxFuel?: bigint
  readonly bookFrom?: bigint | null
  readonly noticeMs?: bigint
  readonly home?: Home | null
}): RulesConfig => {
  const noticeMs = c.noticeMs ?? DEFAULT_NOTICE_MS
  const bc = BookConfig.encode(bookConfig({ maxFuel: c.bookMaxFuel ?? c.maxFuel, noticeMs, checkable: !!c.home }))
  return {
    format: 'chronolog-ledger/rules-config/1',
    book: c.book,
    home: c.home ?? null,
    maxFuel: c.maxFuel,
    noticeMs,
    bookConfig: bc,
    bookFrom: c.bookFrom ?? null,
  }
}

export const CHECKABLE_FUEL = 200_000n
export const LedgerRules = record({ logId: id, domainId, config: raw, module: id })
export type LedgerRules = Of<typeof LedgerRules>
export const rulesHash = (r: LedgerRules): Bytes32 => prefixedHash('chronolog-ledger/rules/v1', LedgerRules.encode(r))

// ---- Marks, balances, and hashes ----

export const Mark = choice({
  once: { onceId: id },
  unit: { unit: id },
})
export type Mark = Of<typeof Mark>
export const Marked = record({ txId: id })
export type Marked = Of<typeof Marked>

export function encodeBalance(value: U256): Uint8Array {
  if (value < 1n || value >> 128n) throw new RangeError('balance')
  return encodeCanonicalCbor(value)
}
export function decodeBalance(row: Uint8Array): U256 {
  const n = decodeCanonicalCbor(row, DEFAULT_DECODE_LIMITS)
  if ((typeof n !== 'bigint' && typeof n !== 'number') || n < 1 || BigInt(n) >> 128n) throw new TypeError('balance')
  return BigInt(n)
}

export const assetPrincipal = (asset: Bytes32): Bytes32 => prefixedHash('chronolog-ledger/asset-principal/v2', fixedBytes(asset))
export const unitAsset = (collection: Bytes32, unit: Bytes32): Bytes32 =>
  marked(prefixedHash('chronolog-ledger/unit/v1', fixedBytes(collection), fixedBytes(unit)), canFreeze(collection))
export const suppliedAsset = (s: SupplyOf): Bytes32 => (s.unit ? unitAsset(s.resourceId, s.unit) : s.resourceId)

const PERIOD_MINUTES = 32 * 24 * 60
export function onceUntil(value: Bytes32): number | null {
  fixedBytes(value)
  const n = new DataView(value.buffer, value.byteOffset).getUint32(0)
  return n === 0xffffffff ? null : n
}
export function onceId(untilMinute: number | null, secret: Uint8Array): Bytes32 {
  if (untilMinute !== null && !(Number.isInteger(untilMinute) && untilMinute >= 0 && untilMinute < 0xffffffff)) throw new RangeError('once')
  const out = new Uint8Array(32)
  new DataView(out.buffer).setUint32(0, untilMinute ?? 0xffffffff)
  out.set(fixedBytes(secret, 28), 4)
  return out
}
export function markPlace(m: Mark): { table: 'marks' | 'marks/even' | 'marks/odd'; key: Uint8Array } {
  const key = (n: number, value: Bytes32) => concatBytes(Uint8Array.of(n), value)
  switch (m.kind) {
    case 'once': {
      const until = onceUntil(m.onceId)
      return { table: until === null ? 'marks' : Math.floor(until / PERIOD_MINUTES) % 2 ? 'marks/odd' : 'marks/even', key: key(0, m.onceId) }
    }
    case 'unit': return { table: 'marks', key: key(2, m.unit) }
  }
}

/** `SHA-256("chronolog-ledger/tx/v3" || SHA-256(CBOR(deal)) || own)` (Spec 03 §2.1). */
export const txId = (deal: Deal, own: Bytes32 = EMPTY_OWN_HASH): Bytes32 =>
  prefixedHash('chronolog-ledger/tx/v3', sha256(Deal.encode(deal)), fixedBytes(own))

/** What of a deal is settled before anybody has signed it. */
export const dealPlan = ({ signers: _, statements: __, shows: ___, ...plan }: Deal): DealPlan => plan
/** `SHA-256("chronolog-ledger/plan/v2" || SHA-256(CBOR(plan)) || own)` (Spec 03 §2.1). */
export const planId = (deal: Deal, own: Bytes32 = EMPTY_OWN_HASH): Bytes32 =>
  prefixedHash('chronolog-ledger/plan/v2', sha256(DealPlan.encode(dealPlan(deal))), fixedBytes(own))

export const statementType = (name: string) => prefixedHash('chronolog-ledger/statement-type/v1', encodeUtf8LenPrefixed(name))
export const statementDigest = (core: StatementCore) => prefixedHash('chronolog-ledger/statement/v1', StatementCore.encode(core))
