import { decodeCanonicalCbor, DEFAULT_DECODE_LIMITS, encodeCanonicalCbor } from '@chronolog/peer-session/canonical'
import { amount, canonical, choice, domainId, flag, id, list, nullable, oneOf, raw, record, signature, str, u32, u64, where, type Of } from './codec.js'
import { concatBytes, encodeUtf8LenPrefixed, fixedBytes, prefixedHash } from './ids.js'
import type { Bytes32 } from './types.js'
import type { U256 } from './u256.js'

/** Spec 03: assets, rows, things that are asked, signed statements, and the intent that a transition's signers sign. The same as `crates/ledger/src/{types,rows,ask}.rs`. */

export const Definition = record({
  kind: oneOf('fungible', 'non-fungible'),
  originLogId: id, originDomainId: domainId,
  /** Somebody, or a thing. */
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
/** An asset's id with its last bit set if somebody can freeze what others have of it, and clear if nobody ever can. */
function marked(id: Bytes32, freezable: boolean): Bytes32 {
  const out = Uint8Array.from(id)
  out[31] = out[31]! & ~1 | Number(freezable)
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

/** Somebody the terms of a row name: one, whoever lays it, or the thing that begins with an ask of the same transition. */
export const Named = choice({ one: { principalId: id }, layer: {}, ask: { index: u32 } })
export type Named = Of<typeof Named>
const some = where(amount, n => n > 0n, 'a piece of nothing')
/** How a row may leave its owner without them (Spec 17 §2). Days are counted from 1970, and are the same everywhere. */
export const RowTerms = record({
  /** Who may let it go. Null: anybody. */
  by: nullable(Named),
  /** For each begun `per` of it the owner gets at least `least` of `of`, from others and in the same transition. Without `per` the row is one piece. */
  of: id, least: amount, per: nullable(some),
  /** To whom alone, besides the owner. */
  only: nullable(Named),
  /** The first day on which it may leave. */
  from: u64,
  /** From then on only the owner may touch it. In `days`: so many after the one on which it is laid, 36,525 at most. */
  until: choice({ day: { number: u64 }, days: { number: where(u64, n => n > 0n && n <= 36_525n, 'days') } }),
  /** Whether the owner has to wait for `until` too. */
  bound: flag,
})
export type RowTerms = Of<typeof RowTerms>
/** Periodic draw allowance attached to a laid row (standing order / agent purse, Spec 17 §2 & `CORE.md`). */
export const StandingSpec = record({ nextMs: u64, periodMs: u64, perPeriod: amount })
export type StandingSpec = Of<typeof StandingSpec>
/** What an owner attaches to a row they lay. `form`: under which terms they take what they are paid, as whoever pays has to write them. Null: free. */
export const Laying = record({ form: nullable(RowTerms), lanes: nullable(u32), terms: RowTerms, standing: nullable(StandingSpec) })
export type Laying = Of<typeof Laying>
/** What there is of an asset that is counted, or of one unit of a collection. What lies in rows of a unit is one of `unitAsset`. */
const SUPPLY = { resourceId: id, unit: nullable(id) }
export interface SupplyOf { readonly resourceId: Bytes32; readonly unit: Bytes32 | null }
/** A row that a transition takes from: what somebody has free of an asset, one that was laid, or what there isn't yet of an asset. A take from that makes it. */
export const RowSource = choice({ balance: { owner: id, resourceId: id }, row: { rowId: id }, supply: SUPPLY })
export type RowSource = Of<typeof RowSource>
/** Where a take goes: to somebody, to the thing that begins with an ask of the same transition, or back to the supply, which destroys it. */
export const Goes = choice({ one: { principalId: id }, ask: { index: u32 }, supply: SUPPLY })
export type Goes = Of<typeof Goes>
/**
 * So much of `rows[row]` goes there on the word of `by`: somebody who signs, or an asset, for what its issuer makes of it (`assetPrincipal`). What a thing lets go is in
 * its program's answer. Only the owner of the row may attach something to it there.
 */
export const RowTake = record({ row: u32, amount, by: id, to: Goes, laid: nullable(Laying) })
export type RowTake = Of<typeof RowTake>
/** What somebody who signs has to get from others in all, beside what their rows say. */
export const RowWant = record({ to: id, of: id, amount, form: nullable(RowTerms) })
export type RowWant = Of<typeof RowWant>
/** A row that was laid, as it lies there: every name and day filled in. */
export const LaidRow = record({ owner: id, resourceId: id, amount, laid: Laying })
export type LaidRow = Of<typeof LaidRow>

/** A row of a thing's state. `at`: whose. Null: its own. */
export const StateKey = record({ at: nullable(id), key: raw })
export type StateKey = Of<typeof StateKey>
export const Pays = record({ of: id, to: nullable(id) })
export type Pays = Of<typeof Pays>
/** So much of row number `row` goes there, by a thing's word. */
export const Gives = record({ row: u32, amount, to: Goes, laid: nullable(Laying) })
export type Gives = Of<typeof Gives>
/** What a thing must get from others in all. */
export const Gets = record({ of: id, amount, form: nullable(RowTerms) })
export type Gets = Of<typeof Gets>
/** What a program answers. The number of a no is the program's own. */
export const ProgramAnswer = choice({
  no: { number: u32 },
  /** `over`: it is no thing any more. `state`: by the places of `reads`, in order. `becomes`: the program it has from now on, which the entry brings. `laws`: those it is under from now on, which the ask names. */
  yes: { once: flag, over: flag, state: list(record({ at: u32, value: nullable(raw) })), takes: list(Gives), wants: list(Gets), becomes: nullable(id), laws: nullable(id) },
})
export type ProgramAnswer = Of<typeof ProgramAnswer>

/** Per-asset spend ceiling for an ask (Spec 18 §6). */
export const GivesCap = record({ of: id, max: amount })
export type GivesCap = Of<typeof GivesCap>

/** `program`: what the thing has, which was convicted. `rest`: the hash of the laws without their way out, so that the bytes show which one they name. */
export const Instead = record({ rest: id, program: id })
export type Instead = Of<typeof Instead>

/**
 * A thing is asked: an account whose word is its program's (Spec 04). The program is shown the entry and what is named here, and answers with what the
 * thing lets go, what it must get and how its state changes.
 */
export const Ask = record({
  /** Null: a new one begins here (`thingId`). */
  thing: nullable(id),
  /** The one its asker has agreed to. */
  program: id,
  /** Optional law bundle hash governing this thing; requires `admitted/<hash(laws, program)>` (Spec 17 §5). */
  laws: nullable(id),
  /** The laws that it may go over to here, if its answer says so and its program was let in under them (Spec 17 §8). */
  nextLaws: nullable(id),
  /** The thing's own program was convicted, and the way out that its laws name (`program`) answers for it, in this ask alone (Spec 17 §6). */
  instead: nullable(Instead),
  /** What is wanted of it, in its program's own words. */
  input: raw,
  /** The rows of state that it is shown, and of which it may write its own. */
  reads: list(StateKey),
  /** The accounts that its answer may pay, each in one asset. Null: itself. */
  pays: list(Pays),
  /** How many rows its answer may lay. */
  lays: u32,
  /** The most work its program may take. The entry counts all of it, used or not. */
  fuel: u32,
  /** Optional per-asset spend ceiling (Spec 18 §6): when present, the ask's program may move at most `cap.max` of each listed asset and zero of any unlisted asset. */
  maxGives: nullable(list(GivesCap)),
  /** Optional signer scope (Spec 18 §6): when present, only these signers (strictly sorted subset of `body.signers`) are shown in `Question.signers` to this ask. */
  forSigners: nullable(list(id)),
})
export type Ask = Of<typeof Ask>

/** Enrolled proof checkers and liar bound `L` for law-governed program admission (Spec 17 §5-6). */
export const AdmissionPolicy = record({ liars: u32, checkers: list(id) })
export type AdmissionPolicy = Of<typeof AdmissionPolicy>
/** One checker's revealed proof-check claim for `AdmissionAct.admit`. */
export const CheckerClaim = record({ checker: id, marks: id, statement: id })
export type CheckerClaim = Of<typeof CheckerClaim>
/** On-log law-admission action targeting `admitted/<hash(laws, module)>`. */
export const AdmissionAct = choice({
  commit: { laws: id, module: id, checker: id, commitment: id },
  admit: { laws: id, module: id, proof: id, claims: list(CheckerClaim) },
  convict: { laws: id, module: id, refuters: list(id), statement: id },
})
export type AdmissionAct = Of<typeof AdmissionAct>
/** Canonical payload of an `ADMIT_CLAIM` signed statement. */
export const AdmitClaimPayload = record({ laws: id, module: id, proof: id, marks: id, passed: flag })
export type AdmitClaimPayload = Of<typeof AdmitClaimPayload>
/** Canonical payload of an `ADMIT_REFUTE` signed statement. */
export const AdmitRefutePayload = record({ laws: id, module: id, proof: id, reason: str })
export type AdmitRefutePayload = Of<typeof AdmitRefutePayload>
/** Conviction record attached to a stopped `AdmittedRecord`. */
export const Conviction = record({ atMs: u64, guilty: list(id), refuters: list(id), reason: str })
export type Conviction = Of<typeof Conviction>
/** Permanent on-log row at `(admitted/<hash>, 'admitted', [])`. */
export const AdmittedRecord = record({
  laws: id,
  module: id,
  proof: id,
  claims: list(id),
  marks: list(id),
  admittedAtMs: u64,
  convicted: nullable(Conviction),
})
export type AdmittedRecord = Of<typeof AdmittedRecord>

/**
 * What is carried out at most once, whoever signs it and however often: an intention, and the account where its mark lies. That is one of the signers,
 * or a thing that is asked here. The first four bytes of `id` are the minute until which it can be tried, or `ff ff ff ff` for ever (`onceUntil`).
 */
export const Once = record({ at: id, id })
export type Once = Of<typeof Once>

/** Freezes an account in an asset, or in one unit of a collection, or releases it. `reason`: the hash of a text that says why, and where to object. */
export const Freeze = record({ owner: id, resourceId: id, unit: nullable(id), freeze: flag, reason: id })
export type Freeze = Of<typeof Freeze>
/** That somebody is frozen, as its topic keeps it. `resourceId`: for a unit, what lies in rows of it (`unitAsset`). */
export const Frozen = record({ atMs: u64, owner: id, reason: id, resourceId: id })
export type Frozen = Of<typeof Frozen>

export const IntentBody = record({
  /** The things whose word it needs, each once. */
  asks: list(Ask),
  once: Once,
  logId: id, domainId,
  /** Good under these rules of the ledger alone (`rulesHash`). Null: also under later ones. */
  rules: nullable(id),
  /** Nothing in it counts before the one or after the other. */
  validFromMs: nullable(u64), validUntilMs: nullable(u64),
  signers: list(id),
  /** What `takes` take from, each once. */
  rows: list(RowSource),
  /** All carried out or none. */
  takes: list(RowTake),
  wants: list(RowWant),
  freezes: list(Freeze),
  /** Whose the laid rows are that it takes from, where what lies there can be frozen. */
  holders: list(record({ owner: id, resourceId: id })),
  /**
   * How many bytes of other logs it shows at most (`shownSize`). They count once, and once more for each ask, since each is given all of them. The transition names them itself,
   * so that whoever puts it in order and another ledger that judges it later count the same. What shows more is refused.
   */
  shows: u32,
  /** The statements it relies on, by their digests. */
  statements: list(id),
  /** Programs this transition adds to the ledger's: WebAssembly modules. */
  programs: list(raw),
  /** Law-governed program admission commits, claims, and convictions (Spec 17 §5-6). */
  admissions: list(AdmissionAct),
  definitions: list(Definition),
})
export type IntentBody = Of<typeof IntentBody>
/**
 * `signatures` has one place for each of the body's `signers`. It is null for whoever signs the entry this comes in, and for nobody else:
 * that signature covers the body too.
 */
export const TransitionIntent = record({ body: IntentBody, signatures: list(nullable(signature)) }).part()
export type TransitionIntent = Of<typeof TransitionIntent>

/**
 * Something principals signed outside the transaction: an agreement, a vote, a quote. `typeId` is
 * the hash of the type's name (`statementType`); `payload` is canonical CBOR the type defines. Each
 * signer signs the digest. The intent names the statements it uses, so its signers commit to them.
 */
export const StatementCore = record({ logId: id, domainId, typeId: id, signers: list(id), payload: canonical })
export type StatementCore = Of<typeof StatementCore>
export const SignedStatement = record({ core: StatementCore, signatures: list(signature) }).part()
export type SignedStatement = Of<typeof SignedStatement>

/** Something that can happen once in a topic, and has. */
export const Mark = choice({
  /** An intention was carried out in the name of this account. */
  once: { onceId: id },
  /** This unit of the collection was made. It can be destroyed, and is never made again. */
  unit: { unit: id },
})
export type Mark = Of<typeof Mark>
/** By which transaction. */
export const Marked = record({ txId: id })
export type Marked = Of<typeof Marked>

/** What an account has free of one asset, as it stands in the state: a whole number, since Chronolog adds to it without asking the ledger. An empty account has none. */
export function encodeBalance(amount: U256): Uint8Array {
  if (amount < 1n || amount >> 128n) throw new RangeError('balance')
  return encodeCanonicalCbor(amount)
}
export function decodeBalance(row: Uint8Array): U256 {
  const n = decodeCanonicalCbor(row, DEFAULT_DECODE_LIMITS)
  if (typeof n !== 'bigint' && typeof n !== 'number' || n < 1 || BigInt(n) >> 128n) throw new TypeError('balance')
  return BigInt(n)
}

/** Who an asset is where it gives and takes back what there is of it. It can never be a key's `principalId`. */
export const assetPrincipal = (asset: Bytes32): Bytes32 => prefixedHash('chronolog-ledger/asset-principal/v2', fixedBytes(asset))
/** What a unit of a collection is called in rows: an asset of which there is one. */
export const unitAsset = (collection: Bytes32, unit: Bytes32): Bytes32 => marked(prefixedHash('chronolog-ledger/unit/v1', fixedBytes(collection), fixedBytes(unit)), canFreeze(collection))
/** What of a supply lies in rows. */
export const suppliedAsset = (s: SupplyOf): Bytes32 => s.unit ? unitAsset(s.resourceId, s.unit) : s.resourceId

const PERIOD_MINUTES = 32 * 24 * 60
/** The minute after which nobody can carry it out any more, or null if that never comes. */
export function onceUntil(id: Bytes32): number | null {
  const n = new DataView(id.buffer, id.byteOffset).getUint32(0)
  return n === 0xffffffff ? null : n
}
/** An id for something that can be tried until the end of a minute, or for ever, made of 28 bytes that nobody can guess. */
export function onceId(untilMinute: number | null, secret: Uint8Array): Bytes32 {
  if (untilMinute !== null && !(Number.isInteger(untilMinute) && untilMinute >= 0 && untilMinute < 0xffffffff)) throw new RangeError('once')
  const id = new Uint8Array(32)
  new DataView(id.buffer).setUint32(0, untilMinute ?? 0xffffffff)
  id.set(fixedBytes(secret, 28), 4)
  return id
}
/** Where a mark lies in its topic. The first byte of the key says what of the two it is, since people choose the ids of what they carry out. */
export function markPlace(m: Mark): { table: 'marks' | 'marks/even' | 'marks/odd'; key: Uint8Array } {
  const key = (n: number, id: Bytes32) => concatBytes(Uint8Array.of(n), id)
  switch (m.kind) {
    case 'once': {
      const until = onceUntil(m.onceId)
      return { table: until === null ? 'marks' : Math.floor(until / PERIOD_MINUTES) % 2 ? 'marks/odd' : 'marks/even', key: key(0, m.onceId) }
    }
    case 'unit': return { table: 'marks', key: key(2, m.unit) }
  }
}

export const txId = (body: IntentBody) => prefixedHash('chronolog-ledger/tx/v2', IntentBody.encode(body))
/**
 * The transition without who signs it and what statements it relies on, for whoever agrees to exactly this one in a statement before that is known.
 * All of `once` is in it, so what they agreed to happens at most once.
 */
export const planId = (body: IntentBody) => prefixedHash('chronolog-ledger/plan/v1', IntentBody.encode({ ...body, signers: [], statements: [] }))
export const statementType = (name: string) => prefixedHash('chronolog-ledger/statement-type/v1', encodeUtf8LenPrefixed(name))
export const ADMIT_CLAIM = statementType('chronolog-ledger/admit-claim/v1')
export const ADMIT_REFUTE = statementType('chronolog-ledger/admit-refute/v1')
export const statementDigest = (core: StatementCore) => prefixedHash('chronolog-ledger/statement/v1', StatementCore.encode(core))
