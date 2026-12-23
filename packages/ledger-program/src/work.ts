import {
  asRecord, decodeLedgerCbor, decodeTransitionIntent, encodeLedgerCbor, encodeLedgerImport, encodeSignedStatement, encodeTransitionIntent, isUnits, type CborVal, type IntentBody,
  type LedgerImport, type SignedStatement, type TransitionIntent,
} from '@chronolog-ledger/core'

/**
 * What a transition costs whoever runs it, counted from the transition and what comes with it alone, before
 * anything is looked up (Spec 03 §2.2; `formal/lean/ChronologLedger/Work.lean`, `crates/ledger/src/work.rs`).
 *
 * One unit is one step of a predicate. Every part whose size the sender chooses has a price, each for its
 * dearest kind, so that no transition takes a replica much longer than its count says.
 */

/** The transition by itself, with its receipts. */
export const TRANSITION_WORK = 2_000n
/** Reading and hashing a byte. It covers the signatures too: each needs 3,309 bytes of its own. */
export const BYTE_WORK = 1n
/** A byte of evidence, which may be a great many small steps. */
export const EVIDENCE_WORK = 3n
/** A row of a few hundred bytes read and written, and the definition of what it holds. */
export const ROW_WORK = 1_000n
/** An object with all that is in it, or a capability with all it came from. */
export const OBJECT_WORK = 10_000n
/** Reading and checking a program, and making what a predicate sees. */
export const PREDICATE_WORK = 40_000n
/** The most fuel the rules of a checkable ledger may allow: home runs that within one fact, next to what its own contracts take. */
export const CHECKABLE_FUEL = 4_000_000n

const sum = (xs: readonly number[]) => xs.reduce((n, x) => n + x, 0)

/** The work of a transition that brings `bytes`, without the steps of its predicates and without evidence. */
function work(b: IntentBody, bytes: number): bigint {
  const refs = (kind: string) => b.readOnlyRefs.filter(r => r.kind === kind).length
  const rows = b.withdrawals.length + sum(b.proposedOutputs.map(o => o.resources.length)) + b.definitions.length + refs('import') +
    // Every unit minted is a row
    sum(b.resourceDeltas.map(d => isUnits(d.entry) ? 1 + d.entry.units.length : 1))
  const objects = b.consumedInputs.length + b.proposedOutputs.length + b.capabilityUses.length + b.resourceDeltas.length + b.revocations.length + refs('object')
  return TRANSITION_WORK + BYTE_WORK * BigInt(bytes) + ROW_WORK * BigInt(rows) + OBJECT_WORK * BigInt(objects) +
    PREDICATE_WORK * BigInt(b.redeemersByTarget.length + b.programs.length)
}
/** The most steps its predicates may take. */
export const stepsAllowed = (b: IntentBody): bigint => b.redeemersByTarget.reduce((n, r) => n + r.fuelLimit, 0n)

const fieldOf = (raw: Uint8Array, name: string): CborVal | undefined => {
  const v = decodeLedgerCbor(raw)
  return v.tag === 'map' ? asRecord(v)[name] : undefined
}
const bytesOf = (v: CborVal | undefined) => v?.tag === 'bytes' ? v.value : null
/** The transaction that evidence shows a step of, or a refusal: whoever is shown it runs it. */
function shownTransaction(evidence: Uint8Array): Uint8Array | null {
  const kind = fieldOf(evidence, 'kind')
  if (kind?.tag !== 'text') return null
  if (kind.value === 'refused') return bytesOf(fieldOf(evidence, 'transaction'))
  const input = kind.value === 'step' ? bytesOf(fieldOf(evidence, 'input')) : null
  return input && bytesOf(fieldOf(input, 'transaction'))
}
/**
 * What the step it shows may take by its own word. A ledger whose steps can be shown lets none take more
 * than `CHECKABLE_FUEL`, and refuses what asks for more.
 */
function shownWork(evidence: Uint8Array): bigint {
  try {
    const t = shownTransaction(evidence), intent = t && fieldOf(t, 'intent')
    if (!intent) return 0n
    const { body } = decodeTransitionIntent(intent), asked = work(body, t.length) + stepsAllowed(body)
    return asked < CHECKABLE_FUEL ? asked : CHECKABLE_FUEL
  } catch (error) {
    if (error instanceof TypeError || error instanceof RangeError) return 0n
    throw error
  }
}

/**
 * What bytes alone cost: a transition over the ledger's limit with them is not even decoded. `bytes` is all
 * it brings beside evidence: the intent, the keys, the statements and the imports.
 */
export const bytesWork = (bytes: number, evidence: readonly Uint8Array[]): bigint => BYTE_WORK * BigInt(bytes) + EVIDENCE_WORK * BigInt(sum(evidence.map(e => e.length)))
/** The whole count, but for the steps its own predicates take. */
export const workOf = (b: IntentBody, bytes: number, evidence: readonly Uint8Array[] = []): bigint =>
  evidence.reduce((n, e) => n + shownWork(e), work(b, bytes) + bytesWork(0, evidence))

/** The most a transition can count, whatever becomes of it: who puts transitions in order keeps the sum of these in bounds. */
export const workBound = (b: IntentBody, bytes: number, evidence: readonly Uint8Array[] = []): bigint => workOf(b, bytes, evidence) + stepsAllowed(b)

/** How many bytes a transition and what comes with it are, but for evidence. */
export const bytesBrought = (t: { intent: TransitionIntent; keys: readonly Uint8Array[]; statements?: readonly SignedStatement[]; imports?: readonly LedgerImport[] }): number =>
  sum([encodeTransitionIntent(t.intent), ...(t.statements ?? []).map(encodeSignedStatement), ...(t.imports ?? []).map(encodeLedgerImport)].map(v => encodeLedgerCbor(v).length)) +
  sum(t.keys.map(k => k.length))
