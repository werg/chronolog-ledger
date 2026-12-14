import { array, encodeLedgerCbor, nil, text, uint, type CborVal } from './cbor.js'
import { concatBytes, fromHex, sha256, toHex, utf8 } from './sha256.js'
import type { SignatureVerifier } from './types.js'

/**
 * Chronolog finality anchors, read offline.
 *
 * A signer named in a log's genesis settlement policy publishes a hash-chained sequence
 * of statements per domain, each listing the entries it has seen. Chronolog decides the
 * final cut from them. The ledger never waits on that cut in ordinary flows; it reads
 * anchors only when a transaction opts into settlement, for example to verify an exported
 * claim without contacting the log. The wire shape and signed bytes match
 * `@chronolog/peer-session` `log-anchors.ts` on Chronolog main.
 */
export const ANCHOR_SIGNING_TAG = 'chronolog/anchor/v1'
export const MAX_ANCHOR_COVERS = 4096

export type AnchorCover = readonly [entryId: string, authorTime: number | null]

export interface AnchorStatementBody {
  readonly logId: string
  readonly domain: string
  /** ML-DSA-65 public key, lowercase hex. */
  readonly signer: string
  readonly seq: number
  /** Hash of the signer's previous statement for this domain; null at seq 0. */
  readonly prev: string | null
  /** The signer's clock; it never decreases along the chain. */
  readonly atMs: number
  /** Newly listed entries, strictly ascending by id, with the author time each shows. */
  readonly covers: readonly AnchorCover[]
}

export interface AnchorStatement extends AnchorStatementBody {
  readonly v: 1
  readonly signature: Uint8Array
}

const HASH = /^[0-9a-f]{64}$/
const KEY = /^[0-9a-f]{3904}$/

const safe = (n: unknown): n is number => typeof n === 'number' && Number.isSafeInteger(n) && n >= 0

/** The bytes a signer signs and hashes: the tag, then canonical CBOR of the body fields. */
export function anchorStatementPreimage(s: AnchorStatementBody): Uint8Array {
  const covers: CborVal[] = s.covers.map(([id, t]) => array([text(id), t === null ? nil : uint(BigInt(t))]))
  const body = array([text(s.logId), text(s.domain), text(s.signer), uint(BigInt(s.seq)),
    s.prev === null ? nil : text(s.prev), uint(BigInt(s.atMs)), array(covers)])
  return concatBytes(utf8(ANCHOR_SIGNING_TAG), encodeLedgerCbor(body))
}

export const anchorStatementHash = (s: AnchorStatementBody): string => toHex(sha256(anchorStatementPreimage(s)))

/** The first malformed field, or null. The signature is checked separately. */
export function anchorStatementProblem(s: AnchorStatement): string | null {
  if (s === null || typeof s !== 'object' || s.v !== 1) return 'version'
  if (typeof s.logId !== 'string' || !HASH.test(s.logId)) return 'logId'
  if (typeof s.domain !== 'string' || s.domain.length === 0 || s.domain.length > 256) return 'domain'
  if (typeof s.signer !== 'string' || !KEY.test(s.signer)) return 'signer'
  if (!safe(s.seq)) return 'seq'
  if (s.seq === 0 ? s.prev !== null : typeof s.prev !== 'string' || !HASH.test(s.prev)) return 'prev'
  if (!safe(s.atMs) || s.atMs >= 1e15) return 'atMs'
  if (!Array.isArray(s.covers) || s.covers.length > MAX_ANCHOR_COVERS) return 'covers'
  let last = ''
  for (const c of s.covers) {
    if (!Array.isArray(c) || c.length !== 2 || typeof c[0] !== 'string' || !HASH.test(c[0]) || c[0] <= last) return 'covers'
    if (c[1] !== null && !safe(c[1])) return 'covers'
    last = c[0]
  }
  if (!(s.signature instanceof Uint8Array)) return 'signature'
  return null
}

export function verifyAnchorStatement(s: AnchorStatement, verify: SignatureVerifier): boolean {
  try {
    return anchorStatementProblem(s) === null && verify(fromHex(s.signer), anchorStatementPreimage(s), s.signature)
  } catch {
    return false
  }
}

export type AnchorChainResult =
  | { readonly ok: true; readonly hashes: readonly string[] }
  | { readonly ok: false; readonly code: string; readonly seq: number }

/**
 * Check one signer's statements for one domain, from seq 0: each is valid, each names
 * the hash of its predecessor, and the signer's clock never decreases.
 */
export function verifyAnchorChain(statements: readonly AnchorStatement[], verify: SignatureVerifier): AnchorChainResult {
  const hashes: string[] = []
  for (const [i, s] of statements.entries()) {
    const first = statements[0]!
    if (!verifyAnchorStatement(s, verify)) return { ok: false, code: 'anchor:invalid', seq: i }
    if (s.seq !== i) return { ok: false, code: 'anchor:gap', seq: i }
    if (s.logId !== first.logId || s.domain !== first.domain || s.signer !== first.signer)
      return { ok: false, code: 'anchor:foreign', seq: i }
    if (i > 0 && (s.prev !== hashes[i - 1] || s.atMs < statements[i - 1]!.atMs))
      return { ok: false, code: 'anchor:broken_link', seq: i }
    hashes.push(anchorStatementHash(s))
  }
  return { ok: true, hashes }
}
