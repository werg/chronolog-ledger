import { array, bytes, encodeLedgerCbor } from './cbor.js'
import { u256ToBytes } from './u256.js'
import { bytesToHex, concatBytes, hexToBytes, sha256Sync, utf8 } from '@chronolog/peer-session/canonical'

/** Ledger identifiers and hash domains, over Chronolog's SHA-256 and byte helpers. */
export { compareBytes, concatBytes, equalBytes, utf8 } from '@chronolog/peer-session/canonical'
export const sha256 = (data: Uint8Array): Uint8Array => sha256Sync(data)
export const toHex = (a: Uint8Array): string => bytesToHex(a)
export const fromHex = (hex: string): Uint8Array => hexToBytes(hex)

export function fixedBytes(b: Uint8Array, size = 32): Uint8Array {
  if (!(b instanceof Uint8Array) || b.length !== size) throw new RangeError(`expected ${size} bytes`)
  return b
}

export function uint32be(n: number): Uint8Array {
  if (!Number.isInteger(n) || n < 0 || n > 0xffffffff) throw new RangeError('u32')
  const b = new Uint8Array(4)
  new DataView(b.buffer).setUint32(0, n)
  return b
}

export function encodeUtf8LenPrefixed(s: string): Uint8Array {
  const bytes = utf8(s)
  return concatBytes(uint32be(bytes.length), bytes)
}

/** The name of laws (Spec 17 §6): the way out that they name, and the hash of all the rest. */
export const lawsId = (exit: Uint8Array, rest: Uint8Array): Uint8Array => prefixedHash('chronolog-ledger/laws/v1', fixedBytes(exit), fixedBytes(rest))
export function prefixedHash(prefix: string, ...parts: Uint8Array[]): Uint8Array {
  return sha256(concatBytes(utf8(prefix), ...parts))
}
/** `['ml-dsa-65', key]` as canonical CBOR, up to the key. */
const SCHEME = concatBytes(Uint8Array.of(0x82, 0x69), utf8('ml-dsa-65'), Uint8Array.of(0x59, 0x07, 0xa0))
export const principalId = (key: Uint8Array) => prefixedHash('chronolog/principal/v2', SCHEME, fixedBytes(key, 1952))
/** The thing that begins with ask `index` of a transaction, which a genesis is too. */
export const thingId = (tx: Uint8Array, index: number) => prefixedHash('chronolog-ledger/thing/v1', fixedBytes(tx), uint32be(index))
/** The row that take `index` of a transition lays. Those that things lay are counted after all takes (`laidPlace`). */
export const rowId = (tx: Uint8Array, index: number) => prefixedHash('chronolog-ledger/row/v1', fixedBytes(tx), uint32be(index))
/** Lane `lane` of the row that take `index` of a transition lays (`lanes` in `2..=16`). */
export const laneRowId = (tx: Uint8Array, index: number, lane: number) =>
  prefixedHash('chronolog-ledger/lane-row/v1', fixedBytes(tx), uint32be(index), uint32be(lane))
/** The place of the `j`th row that ask `i` lays, among all that the transition lays. */
export const laidPlace = (i: number, j: number) => 32 + 16 * i + j
export const sigPayload = (log: Uint8Array, domain: string, tx: Uint8Array) =>
  prefixedHash('chronolog-ledger/tx-sig/v1', fixedBytes(log), encodeUtf8LenPrefixed(domain), fixedBytes(tx))
/** What somebody signs who pays for the entry that another key writes of a transaction: at most `most`, once for each `number`. */
export function feePayload(log: Uint8Array, domain: string, tx: Uint8Array, most: bigint, number: bigint): Uint8Array {
  const at = new Uint8Array(8)
  new DataView(at.buffer).setBigUint64(0, number)
  return prefixedHash('chronolog-ledger/fee/v1', fixedBytes(log), encodeUtf8LenPrefixed(domain), fixedBytes(tx), u256ToBytes(most), at)
}
/** Chronolog's content address of bytes that link nothing: how a program is named. */
export const contentRef = (content: Uint8Array): Uint8Array =>
  prefixedHash('', encodeUtf8LenPrefixed('chronolog/cas/v1'), Uint8Array.of(0), encodeLedgerCbor(array([bytes(content), array([])])))
/** The topic id of a law-governed program's admission row: `admitted/<hash of laws and module>`. */
/** What a ledger has of a member of its log lies under this, by the number of their seat there. */
export const memberId = (seat: number): Uint8Array => prefixedHash('chronolog-ledger/member/v1', uint32be(seat))
export const admittedId = (laws: Uint8Array, module: Uint8Array): Uint8Array =>
  prefixedHash('chronolog-ledger/admitted/v1', fixedBytes(laws), fixedBytes(module))
/** Anti-copying commit hash for a checker's proof-check run (Spec 17 §6). */
export const admitCommit = (laws: Uint8Array, module: Uint8Array, proof: Uint8Array, checker: Uint8Array, marks: Uint8Array): Uint8Array =>
  prefixedHash('chronolog-ledger/admit-commit/v1', fixedBytes(laws), fixedBytes(module), fixedBytes(proof), fixedBytes(checker), fixedBytes(marks))
