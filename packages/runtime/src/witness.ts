import {
  asRecord, decodeLedgerCbor, encodeLedgerCbor, equalBytes, fixedBytes, fromHex, MAX_CBOR_BYTES, prefixedHash, toCbor, toHex,
  type Bytes32, type CborVal, type TransitionIntent,
} from '@chronolog-ledger/core'
import {
  executeTransition, LEDGER_STATE_FORMAT, LedgerState, ledgerStateRoot, MissingTableNode, prollyTablesBackend, Rejection,
  type BatchContext, type EffectIntention,
} from '@chronolog-ledger/ledger-program'
import { ContentAddressedStore, MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { commandRequestKey } from '@chronolog/peer-session/effects'

/**
 * Stateless verification of one ledger transition over the ledger's tables tree.
 *
 * The ledger's state commitment is its tables root: one Chronolog prolly tree (`state.ts`). A
 * witness is the CAS nodes the kernel reads while it runs the transition, recorded as it reads
 * them; the predicate programs are entries of that tree like any other. A verifier holding only the trusted pre-root seeds a memory CAS
 * with exactly those nodes, re-runs the kernel from the pre-root and recomputes the post-root. A node
 * the witness lacks is `WITNESS_INCOMPLETE`, never a host fault. Chronolog owns heads, order,
 * finality and the log's state root, so none of them is part of a witness; the caller supplies the
 * fact's context (`BatchContext`) as every replica derives it, `effectId` of the fact's request
 * included (Chronolog's `applicationEffectId`). Verification returns the effect intentions the transition wrote.
 */
const encode = (x: unknown) => encodeLedgerCbor(toCbor(x))
const format = 'chronolog-ledger-witness/v4'
const ref = (root: Bytes32) => 'cas:sha256-' + toHex(root)

/** A CAS node as Chronolog stores it: its bytes and the 32-byte hashes it links. */
export interface WitnessNode { bytes: Uint8Array; links: Uint8Array[] }

/** What some reads of the tables need, for a reader who trusts only the root. */
export interface LedgerWitness {
  format: typeof format
  /** The tables root (32 bytes). */
  root: Bytes32
  /** Every tables-tree CAS node the reads touch, sorted by hash. */
  nodes: WitnessNode[]
}

/** The pre-state a verifier trusts: the ledger's identity (not committed by the tables) and its tables root. */
export interface LedgerPreState {
  readonly logId: Bytes32
  readonly domainId: string
  readonly stateDigest: Bytes32
}

export type VerifyStepResult =
  | { ok: false; code: string; stage: number }
  | { ok: true; postStateDigest: Bytes32; txId: Bytes32; effects: EffectIntention[]
      fuelUsed: bigint; witnessBytes: number }

/** The pre-state root a witness claims to open. */
export const witnessStateDigest = (w: LedgerWitness) => w.root

/**
 * The Chronolog request a fact's effects are named under (`CommandRequestIdentity`, @chronolog/protocol):
 * the page log, the fact's partition, its author (hex) and its `commandId`. The reducer's
 * `ctx.effectId(slot)` is `applicationEffectId(request, slot, 0)`.
 */
export interface EffectRequest {
  readonly logId: string
  readonly topic: 'application'
  /** `public` or `encrypted/<key group>`. */
  readonly partition: 'public' | `encrypted/${string}`
  readonly author: string
  readonly commandId: string
}

/** The request's commitment (`commandRequestKey`, 32 bytes). Throws on a malformed request. */
export const effectRequestKey = (request: EffectRequest): Bytes32 => fromHex(commandRequestKey(request))

/**
 * Digest of the effect intentions a transition wrote, in kernel order (`chronolog-ledger/effects/v3`),
 * each with the Chronolog effect id it is released under.
 */
export const effectsDigest = (effects: readonly EffectIntention[]): Bytes32 =>
  prefixedHash('chronolog-ledger/effects/v3', encode(effects.map(e => [fromHex(e.id), e.topic, e.payload])))

export function encodeLedgerWitness(witness: LedgerWitness): Uint8Array {
  return encode(witness)
}

function unpack(v: CborVal): unknown {
  switch (v.tag) {
    case 'null': return null
    case 'array': return v.items.map(unpack)
    case 'map': return Object.fromEntries(Object.entries(asRecord(v)).map(([k, x]) => [k, unpack(x)]))
    default: return v.value
  }
}

/** Structural decoding only: `verifyStep` authenticates every node. The bytes must be canonical. */
export function decodeLedgerWitness(raw: Uint8Array): LedgerWitness {
  const w = unpack(decodeLedgerCbor(raw)) as LedgerWitness
  if (w === null || typeof w !== 'object' || w.format !== format || !(w.root instanceof Uint8Array) ||
      !Array.isArray(w.nodes) || !w.nodes.every(n => n !== null && typeof n === 'object' && n.bytes instanceof Uint8Array &&
        Array.isArray(n.links) && n.links.every(l => l instanceof Uint8Array)) || !equalBytes(encodeLedgerWitness(w), raw))
    throw new TypeError('invalid ledger witness')
  return w
}

/** A CAS view that records every node a synchronous prolly walk reads. */
function recording(cas: ContentAddressedStore) {
  const read = new Map<string, WitnessNode>()
  const store = new Proxy(cas, {
    get(target, name) {
      if (name === 'getSync') {
        return (hash: string, partition?: Parameters<ContentAddressedStore['getSync']>[1]) => {
          const node = target.getSync(hash, partition)
          if (node !== null) read.set(hash, { bytes: new Uint8Array(node.bytes), links: node.links.map(fromHex) })
          return node
        }
      }
      const value = Reflect.get(target, name, target) as unknown
      return typeof value === 'function' ? (value as (...args: unknown[]) => unknown).bind(target) : value
    },
  })
  return { store, read }
}

/** The nodes `read` reads from `state`'s tables: enough to repeat it from the root alone (`openWitness`). */
export function witnessReads(state: LedgerState, read: (tables: LedgerState) => void): LedgerWitness {
  const backend = state.backend as Partial<ReturnType<typeof prollyTablesBackend>>
  if (!(backend.cas instanceof ContentAddressedStore)) throw new TypeError('witness: the state is not over a prolly CAS')
  const root = ledgerStateRoot(state.fork()), { store, read: nodes } = recording(backend.cas)
  read(new LedgerState(state.logId, state.domainId, { format: LEDGER_STATE_FORMAT, tables: ref(root) }, prollyTablesBackend(store)))
  return { format, root, nodes: [...nodes.entries()].sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0).map(([, node]) => node) }
}

/** The witness of a transition: the nodes it reads, those its commit reads included. */
export const generateTransitionWitness = (state: LedgerState, intent: TransitionIntent, ctx: BatchContext): LedgerWitness =>
  witnessReads(state, tables => {
    const result = executeTransition(tables, intent, ctx)
    if (result.ok) result.state.tablesRoot()
  })

/**
 * The tables under the trusted root `pre.stateDigest`, holding only the witness's nodes. A node enters
 * under the hash of its own bytes and links, so a forged one names nothing the tree reaches; a read
 * the witness does not cover throws `MissingTableNode`. Throws `Rejection` for a witness of another root.
 */
export function openWitness(pre: LedgerPreState, w: LedgerWitness): LedgerState {
  check(w.format === format && equalBytes(fixedBytes(w.root), fixedBytes(pre.stateDigest)), 'ERR_PRESTATE_HEADER_MISMATCH')
  check(Array.isArray(w.nodes))
  const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
  for (const node of w.nodes) cas.putSync(node.bytes, node.links.map(l => toHex(fixedBytes(l))), 'public')
  return new LedgerState(fixedBytes(pre.logId), pre.domainId, { format: LEDGER_STATE_FORMAT, tables: ref(w.root) }, prollyTablesBackend(cas))
}

function check(condition: unknown, code = 'WITNESS_INCOMPLETE'): asserts condition {
  if (!condition) throw new Rejection(code)
}

function verify(pre: LedgerPreState, w: LedgerWitness, intent: TransitionIntent,
    ctx: BatchContext & { maxWitnessBytes?: number }): VerifyStepResult {
  let witnessBytes: number
  try { witnessBytes = encodeLedgerWitness(w).length }
  catch (error) {
    if (error instanceof RangeError && error.message === 'CBOR byte cap') throw new Rejection('WITNESS_BUDGET_EXCEEDED')
    throw error
  }
  check(witnessBytes <= (ctx.maxWitnessBytes ?? MAX_CBOR_BYTES), 'WITNESS_BUDGET_EXCEEDED')
  const state = openWitness(pre, w)
  const result = executeTransition(state, intent, ctx)
  if (!result.ok) return { ok: false, code: result.code, stage: result.stage }
  return { ok: true, postStateDigest: ledgerStateRoot(result.state), txId: result.txId, effects: result.effects,
    fuelUsed: result.fuelUsed, witnessBytes }
}

/**
 * Verify one transition against a trusted pre-state root. The fact's context (author time, fact
 * id, authority, attachments) comes from the caller, as every replica derives it from the Chronolog
 * fact. No ambient store, network, or clock is consulted. Stage 0 is proof failure.
 */
export function verifyStep(pre: LedgerPreState, witness: LedgerWitness, intent: TransitionIntent,
    ctx: BatchContext & { maxWitnessBytes?: number }): VerifyStepResult {
  try {
    return verify(pre, witness, intent, ctx)
  } catch (error) {
    if (error instanceof Rejection) return { ok: false, code: error.code, stage: 0 }
    if (error instanceof MissingTableNode || error instanceof TypeError || error instanceof RangeError)
      return { ok: false, code: 'WITNESS_INCOMPLETE', stage: 0 }
    throw error
  }
}
