import { array, asRecord, bytes, encodeLedgerCbor, expectTag, record, text, toCbor, uint, type CborVal } from './cbor.js'
import { encodeUtf8LenPrefixed, equalBytes, fixedBytes, prefixedHash, sha256, toHex, utf8 } from './ids.js'
import { decodeLedgerImport, encodeLedgerImport, type ImportSource, type LedgerImport } from './imports.js'
import { digest, fields, list, oneOf, raw, readPart, readValue, str, u64, type Reader } from './reader.js'
import { decodeSignedStatement, decodeTransitionIntent, encodeSignedStatement, encodeTransitionIntent, type SignedStatement, type TransitionIntent } from './transition.js'
import type { Bytes32, U64 } from './types.js'

/**
 * What one ledger can establish itself about another by running its rules (Spec 07): that steps lead
 * from one state to another, or that a state refuses a transaction.
 */

/** What the kernel accepts and writes, by name: a ledger shows only steps of rules that name its own. */
export const KERNEL = 'chronolog-ledger/kernel/v1'
/** All that decides what a transaction does on a ledger, but for the transaction and the state. */
export interface LedgerRules {
  readonly kernel: typeof KERNEL
  readonly logId: Bytes32
  readonly domainId: string
  /** The hash of the pinned CRL interpreter. */
  readonly crl: Bytes32
  readonly authorityCutMs: U64
  /** Statement fuel a transaction may declare. */
  readonly maxFuel: U64
  readonly programs: 'open' | 'genesis'
  readonly revokedPrincipals: readonly Bytes32[]
  readonly sources: readonly ImportSource[]
  /** Who has which role. The log's own authority is not asked. */
  readonly holders: readonly RoleHolder[]
  /** The ledger with the vault. Only objects are imported from it: that is all it can tell of its own past. */
  readonly home: { readonly logId: Bytes32; readonly domainId: string }
}
export interface RoleHolder { readonly principalId: Bytes32; readonly role: string }
const id32 = (b: Bytes32) => bytes(fixedBytes(b))
export const encodeLedgerRules = (r: LedgerRules): Uint8Array => encodeLedgerCbor(record({ kernel: text(r.kernel), logId: id32(r.logId), domainId: text(r.domainId),
  crl: id32(r.crl), authorityCutMs: uint(r.authorityCutMs), maxFuel: uint(r.maxFuel), programs: text(r.programs), revokedPrincipals: array(r.revokedPrincipals.map(id32)),
  sources: array(r.sources.map(s => record({ logId: id32(s.logId), domainId: text(s.domainId), committeeConfigHash: id32(s.committeeConfigHash) }))),
  holders: array(r.holders.map(h => record({ principalId: id32(h.principalId), role: text(h.role) }))), home: record({ logId: id32(r.home.logId), domainId: text(r.home.domainId) }) }))
export const decodeLedgerRules = (b: Uint8Array): LedgerRules => readValue(b, fields<LedgerRules>({ kernel: oneOf(KERNEL), logId: digest, domainId: str, crl: digest,
  authorityCutMs: u64, maxFuel: u64, programs: oneOf('open', 'genesis'), revokedPrincipals: list(digest),
  sources: list(fields<ImportSource>({ logId: digest, domainId: str, committeeConfigHash: digest })), holders: list(fields<RoleHolder>({ principalId: digest, role: str })),
  home: fields<LedgerRules['home']>({ logId: digest, domainId: str }) }))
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
export const transactionHash = (encoded: Uint8Array): Bytes32 => prefixedHash('chronolog-ledger/transaction/v1', encoded)

/** One accepted transaction of a ledger's history, with what the kernel is told of its fact. */
export interface StepInput {
  /** `encodeTransaction`. */
  readonly transaction: Uint8Array
  readonly atMs: U64
  readonly factId: Bytes32
  /** The request its effects are named by (Chronolog's `applicationEffectId`): the fact's author (hex), command and partition. */
  readonly author: string
  readonly commandId: string
  readonly partition: string
}
export const encodeStepInput = (s: StepInput): Uint8Array => encodeLedgerCbor(record({ transaction: bytes(s.transaction), atMs: uint(s.atMs), factId: id32(s.factId),
  author: text(s.author), commandId: text(s.commandId), partition: text(s.partition) }))
export const decodeStepInput = (b: Uint8Array): StepInput => readValue(b, fields<StepInput>({ transaction: raw, atMs: u64, factId: digest, author: str, commandId: str, partition: str }))

/** Chronolog's `applicationEffectId(request, slot, 0)`, for a request on the ledger's log. Pure, as the reducer needs it (`conformance/dispute-cost.test.ts` compares them). */
export function stepEffectId(logId: Bytes32, { author, commandId, partition }: Pick<StepInput, 'author' | 'commandId' | 'partition'>, slot: string): string {
  const commit = (kind: string, value: unknown) =>
    toHex(prefixedHash('', encodeUtf8LenPrefixed('chronolog/interpretation/v1'), Uint8Array.of(0), encodeLedgerCbor(toCbor({ kind, value }))))
  return commit('effect', { request: commit('request', { logId: toHex(logId), topic: 'application', partition, author, commandId }), slot, generation: 0n })
}

/** A step as a claim commits to it: the hash of its input, the tables root after it, and the latest time any step had by then. */
export interface StepLeaf { readonly input: Bytes32; readonly after: Bytes32; readonly clockMs: U64 }
export const stepInputHash = (encoded: Uint8Array): Bytes32 => prefixedHash('chronolog-ledger/step-input/v1', encoded)
const NOTHING = new Uint8Array(32)
const leafHash = (l: StepLeaf) => prefixedHash('chronolog-ledger/step/v1', fixedBytes(l.input), fixedBytes(l.after), encodeLedgerCbor(uint(l.clockMs)))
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

/** What convinces the kernel of a finding. A `witness` holds what of a state running a transaction reads; only the kernel's tables know its form. */
export type Evidence =
  | { readonly kind: 'carried'; readonly transaction: Uint8Array }
  | { readonly kind: 'data'; readonly steps: readonly { readonly input: Uint8Array; readonly after: Bytes32; readonly clockMs: U64 }[] }
  | { readonly kind: 'refused'; readonly rules: Uint8Array; readonly transaction: Uint8Array; readonly witness: Uint8Array }
  | { readonly kind: 'signed'; readonly certified: Pick<LedgerImport, 'attestation' | 'certificate' | 'committee'> }
  /** `before` is the step before, absent for the first. */
  | { readonly kind: 'step'; readonly rules: Uint8Array; readonly input: Uint8Array; readonly after: Bytes32; readonly clockMs: U64; readonly path: readonly Bytes32[]
      readonly before: { readonly leaf: StepLeaf; readonly path: readonly Bytes32[] } | null; readonly witness: Uint8Array }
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
const BEFORE = fields<StepLeaf & { path: Bytes32[] }>({ input: digest, after: digest, clockMs: u64, path: list(digest) })
const EVIDENCE: Readonly<Record<Evidence['kind'], Reader<Evidence>>> = {
  carried: fields({ kind: oneOf('carried'), transaction: raw }),
  data: fields({ kind: oneOf('data'), steps: list(fields({ input: raw, after: digest, clockMs: u64 })) }),
  refused: fields({ kind: oneOf('refused'), rules: raw, transaction: raw, witness: raw }),
  signed: fields({ kind: oneOf('signed'), certified: (x: CborVal) => decodeLedgerImport(x) }),
  step: fields({ kind: oneOf('step'), rules: raw, input: raw, after: digest, clockMs: u64, path: list(digest), witness: raw,
    before: (x: CborVal) => { if (x.tag === 'null') return null; const { path, ...leaf } = BEFORE(x); return { leaf, path } } }),
}
export const decodeEvidence = (b: Uint8Array): Evidence => readPart(b, v => {
  const kind = str(asRecord(v).kind) as Evidence['kind']
  if (!Object.hasOwn(EVIDENCE, kind)) throw new TypeError('evidence')
  return EVIDENCE[kind](v)
})
