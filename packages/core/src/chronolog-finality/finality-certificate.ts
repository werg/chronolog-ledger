/**
 * Chronolog's offline finality certificate codec (`chronolog-finality-certificate/v1`): the
 * validator, canonical encoding, ref, and the decided-set and held-fact prolly trees.
 *
 * TODO(upstream: finality certificate on main and exported from @chronolog/peer-session; then import it and delete the copy).
 * Everything from `FINALITY_CERTIFICATE_FORMAT` to the end of this file is byte-identical to lines
 * 31-237 of packages/peer-session/src/finality-certificate.ts at Chronolog 542bbc31
 * (conformance/chronolog-main-parity.test.ts checks it). Only these imports are the ledger's.
 *
 * The verifier (`verifyFinalityCertificate`) is not copied: it needs Chronolog's anchor book, domain
 * decision, authority view and settlement resolution, none of which the vendored tarball exports.
 * TODO(upstream: export verifyFinalityCertificate). Until then a certificate is validated, decoded
 * evidence: its decided sets and refs are checked, its anchor replay is not.
 */
import { hexToBytes } from '@chronolog/canonical'
import { decodeKernelCbor, encodeKernelCbor } from '../chronolog-kernel/cbor-helper.js'
import { buildProllyTree, prollyTreeRoot, rangeProllyEntries, type ProllyEntry } from '../chronolog-prolly/index.js'
import { casRef, computeCasHash, parseCasRef, type ContentAddressedStore } from '@chronolog/peer-session/kernel'

/** Chronolog's authority domain (packages/peer-session/src/datalog-authority.ts). */
const AUTHORITY_DOMAIN = 'authority'

export const FINALITY_CERTIFICATE_FORMAT = 'chronolog-finality-certificate/v1'
const DECIDED_DOMAIN = 'chronolog/finality/decided/v1'
const HELD_DOMAIN = 'chronolog/finality/held/v1'
const STATE_FORMAT = 'chronolog/finality/anchor-quorum-state/v1'
const MAX_SEGMENTS = 1024
const MAX_SEGMENT_FACTS = 65_536
const MAX_EVIDENCE = 65_536
const MAX_IDS = 1 << 20
const MAX_NODE_BYTES = 8 * 1024 * 1024

export type FinalityCut =
  | { readonly lane: 'authored-order'; readonly finalThroughMs: number }
  | { readonly lane: 'settled-sequence'; readonly height: number }

export interface FinalitySegment {
  /** The first position the binding holds for (`null`: from the genesis). */
  readonly from: number | null
  /** The verifier binding, as canonical CBOR value: what the segment's authority facts fix. */
  readonly binding: unknown
  /** The authority facts that fix the binding and the signer context, by CAS ref. */
  readonly authority: readonly string[]
}

export interface FinalityCertificate {
  readonly format: typeof FINALITY_CERTIFICATE_FORMAT
  readonly genesis: string
  readonly domain: string
  /** The authority domain's certificate; `null` only when `domain` is the authority domain. */
  readonly authority: string | null
  readonly cut: FinalityCut
  readonly segments: readonly FinalitySegment[]
  /** Evidence items, in the order they were fed to the verifier. */
  readonly evidence: readonly string[]
  /** Prolly map of every held fact the decision ranges over. */
  readonly held: string
  readonly start: null | { readonly checkpoint: string; readonly verifierStateRoot: string }
  readonly decided: { readonly accepted: string; readonly refused: string; readonly count: { readonly accepted: number; readonly refused: number } }
  readonly end: { readonly verifierStateRoot: string }
}

/** A held fact's value: the author time it shows (null: hidden) and its other ids, sorted. */
export interface FinalityHeldFact { readonly shownTime: number | null; readonly aliases?: readonly string[] }

export interface FinalityVerdict {
  readonly cut: FinalityCut
  readonly decided: { readonly accepted: readonly string[]; readonly refused: readonly string[] }
  readonly end: { readonly verifierStateRoot: string }
}

// ── Codec ──

const REF = /^cas:sha256-[0-9a-f]{64}$/u
const ID = /^[0-9a-f]{64}$/u
const fail = (why: string): never => { throw new Error(`FINALITY_CERTIFICATE_INVALID:${why}`) }
const record = (v: unknown, why: string): Record<string, unknown> =>
  v !== null && typeof v === 'object' && !Array.isArray(v) && !(v instanceof Uint8Array) && !(v instanceof Map) ? v as Record<string, unknown> : fail(why)
const exact = (r: Record<string, unknown>, keys: readonly string[], why: string): void => {
  if (Object.keys(r).length !== keys.length || keys.some(k => !Object.hasOwn(r, k))) fail(why)
}
const ref = (v: unknown, why: string): string => typeof v === 'string' && REF.test(v) ? v : fail(why)
const count = (v: unknown, why: string): number => typeof v === 'number' && Number.isSafeInteger(v) && v >= 0 && v <= MAX_IDS ? v : fail(why)
const position = (v: unknown, why: string): number => typeof v === 'number' && Number.isSafeInteger(v) ? v : fail(why)
const refList = (v: unknown, max: number, why: string): string[] => Array.isArray(v) && v.length <= max ? v.map(x => ref(x, why)) : fail(why)

/** The canonical form of a certificate; anything else (an extra field, a bad ref, an unknown lane) throws `FINALITY_CERTIFICATE_INVALID:<why>`. */
export function validateFinalityCertificate(raw: unknown): FinalityCertificate {
  const c = record(raw, 'shape')
  exact(c, ['format', 'genesis', 'domain', 'authority', 'cut', 'segments', 'evidence', 'held', 'start', 'decided', 'end'], 'shape')
  if (c.format !== FINALITY_CERTIFICATE_FORMAT) fail('format')
  if (typeof c.domain !== 'string' || c.domain.length === 0 || c.domain.length > 256) fail('domain')
  const domain = c.domain as string
  const authority = c.authority === null ? null : ref(c.authority, 'authority')
  if ((authority === null) !== (domain === AUTHORITY_DOMAIN)) fail('authority')
  const cutRaw = record(c.cut, 'cut')
  let cut: FinalityCut
  if (cutRaw.lane === 'authored-order') {
    exact(cutRaw, ['lane', 'finalThroughMs'], 'cut')
    cut = { lane: 'authored-order', finalThroughMs: position(cutRaw.finalThroughMs, 'cut') }
  } else if (cutRaw.lane === 'settled-sequence') {
    exact(cutRaw, ['lane', 'height'], 'cut')
    cut = { lane: 'settled-sequence', height: count(cutRaw.height, 'cut') }
  } else return fail('cut')
  if (!Array.isArray(c.segments) || c.segments.length < 1 || c.segments.length > MAX_SEGMENTS) fail('segments')
  let last = Number.NEGATIVE_INFINITY
  const segments = (c.segments as unknown[]).map((raw, i): FinalitySegment => {
    const s = record(raw, 'segment')
    exact(s, ['from', 'binding', 'authority'], 'segment')
    if ((i === 0) !== (s.from === null)) fail('segment-from')
    const from = s.from === null ? null : position(s.from, 'segment-from')
    if (from !== null && from <= last) fail('segment-order')
    if (from !== null) last = from
    if (s.binding === undefined || s.binding === null) fail('binding')
    return { from, binding: s.binding, authority: refList(s.authority, MAX_SEGMENT_FACTS, 'segment-authority') }
  })
  const startRaw = c.start === null ? null : record(c.start, 'start')
  if (startRaw !== null) exact(startRaw, ['checkpoint', 'verifierStateRoot'], 'start')
  const decided = record(c.decided, 'decided')
  exact(decided, ['accepted', 'refused', 'count'], 'decided')
  const counts = record(decided.count, 'decided')
  exact(counts, ['accepted', 'refused'], 'decided')
  const end = record(c.end, 'end')
  exact(end, ['verifierStateRoot'], 'end')
  return {
    format: FINALITY_CERTIFICATE_FORMAT, genesis: ref(c.genesis, 'genesis'), domain, authority, cut, segments,
    evidence: refList(c.evidence, MAX_EVIDENCE, 'evidence'),
    held: ref(c.held, 'held'),
    start: startRaw === null ? null : { checkpoint: ref(startRaw.checkpoint, 'start'), verifierStateRoot: ref(startRaw.verifierStateRoot, 'start') },
    decided: { accepted: ref(decided.accepted, 'decided'), refused: ref(decided.refused, 'decided'), count: { accepted: count(counts.accepted, 'decided'), refused: count(counts.refused, 'decided') } },
    end: { verifierStateRoot: ref(end.verifierStateRoot, 'end') },
  }
}

/** Canonical CBOR of a valid certificate. */
export function encodeFinalityCertificate(certificate: FinalityCertificate): Uint8Array {
  return encodeKernelCbor(validateFinalityCertificate(certificate))
}

/** Decode and validate; the bytes must be the canonical encoding. */
export function decodeFinalityCertificate(bytes: Uint8Array): FinalityCertificate {
  const certificate = validateFinalityCertificate(decodeKernelCbor(bytes))
  const again = encodeKernelCbor(certificate)
  if (again.length !== bytes.length || again.some((b, i) => b !== bytes[i])) fail('noncanonical')
  return certificate
}

/** The links a certificate node carries: every ref it names. */
function certificateLinks(c: FinalityCertificate): string[] {
  const refs = [c.genesis, c.held, c.decided.accepted, c.decided.refused, ...c.evidence, ...c.segments.flatMap(s => s.authority)]
  if (c.authority !== null) refs.push(c.authority)
  if (c.start !== null) refs.push(c.start.checkpoint)
  return [...new Set(refs.map(parseCasRef))].sort()
}

/** Store a certificate as a CAS node linking what it names; returns its ref. */
export async function putFinalityCertificate(cas: ContentAddressedStore, certificate: FinalityCertificate): Promise<string> {
  const c = validateFinalityCertificate(certificate)
  return casRef(await cas.put(encodeKernelCbor(c), certificateLinks(c), 'public'))
}

export function finalityCertificateRef(certificate: FinalityCertificate): string {
  const c = validateFinalityCertificate(certificate)
  return casRef(computeCasHash(encodeKernelCbor(c), certificateLinks(c)))
}

async function node(cas: ContentAddressedStore, r: string, why: string) {
  const n = await cas.get(parseCasRef(r), 'public')
  if (n === null) return fail(`missing:${why}`)
  if (n.bytes.byteLength > MAX_NODE_BYTES) fail(`too-large:${why}`)
  return n
}

export async function readFinalityCertificate(cas: ContentAddressedStore, r: string): Promise<FinalityCertificate> {
  const n = await node(cas, r, 'certificate')
  const c = decodeFinalityCertificate(n.bytes)
  if (finalityCertificateRef(c) !== r) fail('certificate-ref')
  return c
}

// ── Prolly sets and the held map ──

const setEntry = (id: string): ProllyEntry => ({ key: hexToBytes(id), value: encodeKernelCbor(id) })
const heldEntry = (id: string, h: FinalityHeldFact): ProllyEntry => ({ key: hexToBytes(id), value: encodeKernelCbor({ id, ...h }) })

/** A decided set of fact ids, as a hash-keyed prolly tree; returns its root ref. */
export async function putDecidedSet(cas: ContentAddressedStore, ids: Iterable<string>): Promise<string> {
  return casRef(await buildProllyTree(cas, [...ids].map(setEntry), { domain: DECIDED_DOMAIN }))
}

/** Every id of a decided set; the set must be exactly what its root commits to. */
export async function readDecidedSet(cas: ContentAddressedStore, root: string): Promise<string[]> {
  const entries = await rangeProllyEntries(cas, parseCasRef(root), { partition: 'public', limit: MAX_IDS + 1 })
  if (entries.length > MAX_IDS) fail('decided-size')
  const ids = entries.map(e => { const id = decodeKernelCbor(e.value); return typeof id === 'string' && ID.test(id) ? id : fail('decided-entry') })
  if (prollyTreeRoot(ids.map(setEntry), { domain: DECIDED_DOMAIN }) !== parseCasRef(root)) fail('decided-root')
  return ids.sort()
}

export async function putHeldFacts(cas: ContentAddressedStore, held: ReadonlyMap<string, FinalityHeldFact>): Promise<string> {
  const entries = [...held].map(([id, h]) => heldEntry(id, h.aliases === undefined || h.aliases.length === 0 ? { shownTime: h.shownTime } : { shownTime: h.shownTime, aliases: [...new Set(h.aliases)].sort() }))
  return casRef(await buildProllyTree(cas, entries, { domain: HELD_DOMAIN }))
}

export async function readHeldFacts(cas: ContentAddressedStore, root: string): Promise<Map<string, FinalityHeldFact>> {
  const entries = await rangeProllyEntries(cas, parseCasRef(root), { partition: 'public', limit: MAX_IDS + 1 })
  if (entries.length > MAX_IDS) fail('held-size')
  const out = new Map<string, FinalityHeldFact>()
  const aliasOf = new Set<string>()
  for (const e of entries) {
    const v = record(decodeKernelCbor(e.value), 'held-entry')
    const keys = Object.hasOwn(v, 'aliases') ? ['id', 'shownTime', 'aliases'] : ['id', 'shownTime']
    exact(v, keys, 'held-entry')
    if (typeof v.id !== 'string' || !ID.test(v.id) || (v.shownTime !== null && (typeof v.shownTime !== 'number' || !Number.isSafeInteger(v.shownTime) || v.shownTime < 0))) fail('held-entry')
    let aliases: string[] | undefined
    if (v.aliases !== undefined) {
      if (!Array.isArray(v.aliases) || v.aliases.length === 0 || v.aliases.some((a, i) => typeof a !== 'string' || !ID.test(a) || a === v.id || (i > 0 && a <= (v.aliases as string[])[i - 1]!))) fail('held-aliases')
      aliases = v.aliases as string[]
      for (const a of aliases) aliasOf.add(a)
    }
    out.set(v.id as string, aliases === undefined ? { shownTime: v.shownTime as number | null } : { shownTime: v.shownTime as number | null, aliases })
  }
  // An id both held and another fact's alias names one fact twice
  for (const a of aliasOf) if (out.has(a)) fail('held-alias-conflict')
  if (aliasOf.size !== [...out.values()].reduce((n, h) => n + (h.aliases?.length ?? 0), 0)) fail('held-alias-conflict')
  if (prollyTreeRoot([...out].map(([id, h]) => heldEntry(id, h)), { domain: HELD_DOMAIN }) !== parseCasRef(root)) fail('held-root')
  return out
}

