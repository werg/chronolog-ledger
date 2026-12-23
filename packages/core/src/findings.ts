import { array, asRecord, bytes, encodeLedgerCbor, expectTag, record, text, toCbor, uint, type CborVal } from './cbor.js'
import { encodeUtf8LenPrefixed, equalBytes, fixedBytes, prefixedHash, sha256, toHex, utf8 } from './ids.js'
import { decodeLedgerImport, encodeLedgerImport, type ImportSource, type LedgerImport } from './imports.js'
import { digest, domainId, fields, list, nullable, oneOf, raw, readPart, readValue, str, u64, type Reader } from './reader.js'
import { decodeSignedStatement, decodeTransitionIntent, encodeSignedStatement, encodeTransitionIntent, type SignedStatement, type TransitionIntent } from './transition.js'
import type { Bytes32, U64 } from './types.js'

/**
 * What one ledger can establish itself about another by running its rules (Spec 07): that steps lead
 * from one state to another, or that a state refuses a transaction.
 */

/** What a ledger's config says (`chronolog-ledger/config/1`), as its binding has it. */
export interface LedgerConfig {
  /** The most a transaction may count. */
  readonly maxFuel: U64
  readonly programs: 'open' | 'genesis'
  readonly sources: readonly ImportSource[]
  /** For a ledger whose steps can be shown to others: the one with the vault. Only objects are imported from it, since that is all it can tell of its own past. */
  readonly checkable: { readonly home: { readonly logId: Bytes32; readonly domainId: string } } | null
}
/** The most fuel the rules of such a ledger may allow (`judge.rs`): home runs a step shown to it within one fact, next to what its own contracts take. */
export const CHECKABLE_FUEL = 4_000_000n
const CONFIG = 'chronolog-ledger/config/1'
const id32 = (b: Bytes32) => bytes(fixedBytes(b))
export const encodeLedgerConfig = (c: LedgerConfig): Uint8Array => encodeLedgerCbor(record({ format: text(CONFIG), maxFuel: uint(c.maxFuel), programs: text(c.programs),
  sources: array(c.sources.map(s => record({ logId: id32(s.logId), domainId: text(s.domainId), committeeConfigHash: id32(s.committeeConfigHash) }))),
  checkable: toCbor(c.checkable && { home: { logId: fixedBytes(c.checkable.home.logId), domainId: c.checkable.home.domainId } }) }))
export const decodeLedgerConfig = (b: Uint8Array): LedgerConfig => {
  const { format: _, ...config } = readValue(b, fields<LedgerConfig & { format: string }>({ format: oneOf(CONFIG), maxFuel: u64, programs: oneOf('open', 'genesis'),
    sources: list(fields<ImportSource>({ logId: digest, domainId, committeeConfigHash: digest })),
    checkable: nullable(fields<NonNullable<LedgerConfig['checkable']>>({ home: fields<{ logId: Bytes32; domainId: string }>({ logId: digest, domainId }) })) }))
  return config
}
/** All that decides what a transaction does on a ledger, but for the transaction and the state. */
export interface LedgerRules {
  readonly logId: Bytes32
  readonly domainId: string
  /** `encodeLedgerConfig`. */
  readonly config: Uint8Array
  /** The content hash of its program. */
  readonly module: Bytes32
}
export const encodeLedgerRules = (r: LedgerRules): Uint8Array =>
  encodeLedgerCbor(record({ logId: id32(r.logId), domainId: text(r.domainId), config: bytes(r.config), module: id32(r.module) }))
export const decodeLedgerRules = (b: Uint8Array): LedgerRules => readValue(b, fields<LedgerRules>({ logId: digest, domainId, config: raw, module: digest }))
/** What a vault knows a ledger's rules by. */
export const rulesHash = (r: LedgerRules): Bytes32 => prefixedHash('chronolog-ledger/rules/v1', encodeLedgerRules(r))

/** A transaction and all it brings, apart from when and in which fact it came. */
export interface Transaction {
  readonly intent: TransitionIntent
  /** The keys of everyone whose signature it carries. */
  readonly keys: readonly Uint8Array[]
  readonly statements: readonly SignedStatement[]
  readonly imports: readonly LedgerImport[]
}
/** `encodeTransaction`'s bytes are what a transaction is known by, so a reader keeps them. */
export const encodeTransaction = (t: Transaction): Uint8Array => encodeLedgerCbor(record({ intent: encodeTransitionIntent(t.intent),
  keys: array(t.keys.map(k => bytes(fixedBytes(k, 1952)))), statements: array(t.statements.map(encodeSignedStatement)), imports: array(t.imports.map(encodeLedgerImport)) }))
export const decodeTransaction = (b: Uint8Array): Transaction => readValue(b, fields<Transaction>({ intent: x => decodeTransitionIntent(x),
  keys: list(x => fixedBytes(raw(x), 1952)), statements: list(x => decodeSignedStatement(x)), imports: list(x => decodeLedgerImport(x)) }))
/** What a fact brings: a transaction, whose bytes a step commits to, and what shows the findings among its statements. */
export const encodePayload = (transaction: Uint8Array, evidence: readonly Uint8Array[]): Uint8Array => encodeLedgerCbor(toCbor({ evidence: [...evidence], transaction }))
export const transactionHash = (encoded: Uint8Array): Bytes32 => prefixedHash('chronolog-ledger/transaction/v1', encoded)

/** One accepted transaction of a ledger's history, with what its program was told of the fact. */
export interface StepInput {
  /** `encodeTransaction`. */
  readonly transaction: Uint8Array
  readonly atMs: U64
  readonly factId: Bytes32
  /** Chronolog's name of the request, from which come those of its effects. */
  readonly request: Bytes32
}
export const encodeStepInput = (s: StepInput): Uint8Array =>
  encodeLedgerCbor(record({ transaction: bytes(s.transaction), atMs: uint(s.atMs), factId: id32(s.factId), request: id32(s.request) }))
export const decodeStepInput = (b: Uint8Array): StepInput => readValue(b, fields<StepInput>({ transaction: raw, atMs: u64, factId: digest, request: digest }))

/** A step as a claim commits to it: the hash of its input, the root after it, its time, and in a private ledger the hash of its edit's keys (`stepKeysHash`). */
export interface StepLeaf { readonly input: Bytes32; readonly after: Bytes32; readonly clockMs: U64; readonly keysHash: Bytes32 | null }
export const stepInputHash = (encoded: Uint8Array): Bytes32 => prefixedHash('chronolog-ledger/step-input/v1', encoded)
const NOTHING = new Uint8Array(32)
const leafHash = (l: StepLeaf) => prefixedHash('chronolog-ledger/step/v1', fixedBytes(l.input), fixedBytes(l.after), encodeLedgerCbor(uint(l.clockMs)), encodeLedgerCbor(toCbor(l.keysHash)))
const nodeHash = (a: Bytes32, b: Bytes32) => prefixedHash('chronolog-ledger/steps/v1', a, b)
/** The levels of the steps tree, from the leaves to the root. Empty leaves fill it up to a power of two. */
function levels(leaves: readonly StepLeaf[]): Bytes32[][] {
  const all = [leaves.map(leafHash)]
  let empty: Bytes32 = NOTHING
  for (let row = all[0]!; row.length > 1; all.push(row)) {
    const below = row, filler = empty
    row = Array.from({ length: Math.ceil(below.length / 2) }, (_, i) => nodeHash(below[2 * i]!, below[2 * i + 1] ?? filler))
    empty = nodeHash(filler, filler)
  }
  return all
}
/** The root over the steps of a claim; zeros for none. */
export const stepsRoot = (leaves: readonly StepLeaf[]): Bytes32 => levels(leaves).at(-1)![0] ?? NOTHING
/** The siblings from leaf `index` up to the root. */
export function stepPath(leaves: readonly StepLeaf[], index: number): Bytes32[] {
  let empty: Bytes32 = NOTHING
  return levels(leaves).slice(0, -1).map((row, h) => {
    const sibling = row[(index >> h) ^ 1] ?? empty
    empty = nodeHash(empty, empty)
    return sibling
  })
}
/** Whether `leaf` is step `index` of the `count` under `root`. */
export function isStep(root: Bytes32, count: bigint, index: bigint, leaf: StepLeaf, path: readonly Bytes32[]): boolean {
  if (index >= count || path.length > 63 || (1n << BigInt(path.length)) < count || (path.length > 0 && (1n << BigInt(path.length - 1)) >= count)) return false
  let at = leafHash(leaf)
  path.forEach((sibling, h) => { at = (index >> BigInt(h)) & 1n ? nodeHash(fixedBytes(sibling), at) : nodeHash(at, fixedBytes(sibling)) })
  return equalBytes(at, root)
}

/**
 * That `count` steps, committed to by `steps`, lead by `rules` from the state `from` to the state `to`,
 * which a committee signed as the one at `throughMs`. `fromMs` and `toMs` are the latest time any step
 * had by either, which is what the times of later steps go by: a committee can sign a state long after
 * its last step, and that must not shut out what people do meanwhile.
 */
export interface Claim {
  readonly rules: Bytes32
  readonly from: Bytes32
  readonly fromMs: U64
  readonly to: Bytes32
  readonly toMs: U64
  readonly throughMs: U64
  readonly count: U64
  readonly steps: Bytes32
}
/**
 * What a ledger found itself (Spec 07 §3). As the payload of a statement of type `FINDING` with no
 * signers it stands on evidence the transaction carries, which the kernel checks, and not on anyone's word.
 */
export type Finding =
  /** The transaction carries the one with this hash (`transactionHash`). */
  | { readonly kind: 'carried'; readonly input: Bytes32 }
  /** It carries every step of the claim. */
  | { readonly kind: 'data'; readonly claim: Claim }
  /** By `rules`, the state `root` refuses that transaction at `atMs`. */
  | { readonly kind: 'refused'; readonly rules: Bytes32; readonly root: Bytes32; readonly atMs: U64; readonly input: Bytes32 }
  /** A committee signed that state of a ledger. */
  | { readonly kind: 'signed'; readonly log: Bytes32; readonly domain: Bytes32; readonly committee: Bytes32; readonly root: Bytes32; readonly throughMs: U64 }
  /** Step `index` follows the rules, from where the step before it ended to where the claim says it does. */
  | { readonly kind: 'step'; readonly claim: Claim; readonly index: U64 }
export const FINDING: Bytes32 = sha256(utf8('chronolog-ledger/finding/v1'))
/** A finding as a predicate decodes it. */
export function encodeFinding(f: Finding): Uint8Array {
  const { kind, ...rest } = f
  return encodeLedgerCbor(toCbor([{ carried: 'Carried', data: 'Data', refused: 'Refused', signed: 'Signed', step: 'Step' }[kind], kind === 'carried' ? f.input : kind === 'data' ? f.claim : rest]))
}
const readClaim = fields<Claim>({ rules: digest, from: digest, fromMs: u64, to: digest, toMs: u64, throughMs: u64, count: u64, steps: digest })
const FINDINGS: Readonly<Record<string, Reader<Finding>>> = {
  Carried: v => ({ kind: 'carried', input: digest(v) }), Data: v => ({ kind: 'data', claim: readClaim(v) }),
  Refused: v => ({ kind: 'refused', ...fields<{ rules: Bytes32; root: Bytes32; atMs: U64; input: Bytes32 }>({ rules: digest, root: digest, atMs: u64, input: digest })(v) }),
  Signed: v => ({ kind: 'signed', ...fields<{ log: Bytes32; domain: Bytes32; committee: Bytes32; root: Bytes32; throughMs: U64 }>({ log: digest, domain: digest, committee: digest, root: digest, throughMs: u64 })(v) }),
  Step: v => ({ kind: 'step', ...fields<{ claim: Claim; index: U64 }>({ claim: readClaim, index: u64 })(v) }),
}
export const decodeFinding = (b: Uint8Array): Finding => readValue(b, v => {
  const [name, value, ...more] = expectTag(v, 'array').items, read = Object.hasOwn(FINDINGS, str(name)) ? FINDINGS[str(name)] : undefined
  if (!read || !value || more.length) throw new TypeError('finding')
  return read(value)
})

/** What the signer of a step in a private state commits to: the keys of the edit in the tree of all topics, and those of the edits in them. */
export const stepKeysHash = (above: Bytes32 | null, topics: Bytes32 | null): Bytes32 | null =>
  above || topics ? prefixedHash('chronolog/step-keys/v1', above ?? NOTHING, topics ?? NOTHING) : null
/**
 * Where the topics of a step stand in the state before it: their roots in the order of their names, null where nothing is, and a `witness` for them in the tree
 * of all topics. `keys` are those of the edit that puts in the new ones, in a private state.
 */
export interface Above { readonly topics: readonly { readonly name: string; readonly root: Bytes32 | null }[]; readonly witness: Uint8Array; readonly keys: Uint8Array | null }
/** What convinces the kernel of a finding. A `witness` is what the ledger's own program takes as evidence for the step, and only that knows its form. */
export type Evidence =
  | { readonly kind: 'carried'; readonly transaction: Uint8Array }
  | { readonly kind: 'data'; readonly steps: readonly { readonly input: Uint8Array; readonly after: Bytes32; readonly clockMs: U64; readonly keysHash: Bytes32 | null }[] }
  | { readonly kind: 'refused'; readonly rules: Uint8Array; readonly above: Above; readonly transaction: Uint8Array; readonly witness: Uint8Array }
  | { readonly kind: 'signed'; readonly certified: Pick<LedgerImport, 'attestation' | 'certificate' | 'committee'> }
  /** `before` is the step before, absent for the first. `committed` is what the step's signer committed to of `editKeys`, which only the ledger's own program can read. */
  | { readonly kind: 'step'; readonly rules: Uint8Array; readonly input: Uint8Array; readonly after: Bytes32; readonly clockMs: U64; readonly path: readonly Bytes32[]
      readonly before: { readonly leaf: StepLeaf; readonly path: readonly Bytes32[] } | null
      readonly above: Above; readonly witness: Uint8Array; readonly editKeys: Uint8Array | null; readonly committed: Bytes32 | null }
export function encodeEvidence(e: Evidence): Uint8Array {
  switch (e.kind) {
    case 'signed': {
      // As an import carries them, with a row that says nothing
      const x = asRecord(encodeLedgerImport({ ...e.certified, row: { kind: 'unused', actor: NOTHING, importId: NOTHING }, proof: new Uint8Array() }))
      return encodeLedgerCbor(record({ kind: text(e.kind), certified: record(x) }))
    }
    case 'step': return encodeLedgerCbor(toCbor({ ...e, before: e.before && { ...e.before.leaf, path: e.before.path } }))
    default: return encodeLedgerCbor(toCbor(e))
  }
}
const BEFORE = fields<StepLeaf & { path: Bytes32[] }>({ input: digest, after: digest, clockMs: u64, keysHash: nullable(digest), path: list(digest) })
const ABOVE = fields<Above>({ topics: list(fields<Above['topics'][number]>({ name: str, root: nullable(digest) })), witness: raw, keys: nullable(raw) })
const EVIDENCE: Readonly<Record<Evidence['kind'], Reader<Evidence>>> = {
  carried: fields({ kind: oneOf('carried'), transaction: raw }),
  data: fields({ kind: oneOf('data'), steps: list(fields({ input: raw, after: digest, clockMs: u64, keysHash: nullable(digest) })) }),
  refused: fields({ kind: oneOf('refused'), rules: raw, above: ABOVE, transaction: raw, witness: raw }),
  signed: fields({ kind: oneOf('signed'), certified: (x: CborVal) => decodeLedgerImport(x) }),
  step: fields({ kind: oneOf('step'), rules: raw, input: raw, after: digest, clockMs: u64, path: list(digest), above: ABOVE, witness: raw, editKeys: nullable(raw), committed: nullable(digest),
    before: (x: CborVal) => { if (x.tag === 'null') return null; const { path, ...leaf } = BEFORE(x); return { leaf, path } } }),
}
export const decodeEvidence = (b: Uint8Array): Evidence => readPart(b, v => {
  const kind = str(asRecord(v).kind) as Evidence['kind']
  if (!Object.hasOwn(EVIDENCE, kind)) throw new TypeError('evidence')
  return EVIDENCE[kind](v)
})
