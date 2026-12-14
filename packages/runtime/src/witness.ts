import {
  asRecord, decodeLedgerCbor, encodeLedgerCbor, equalBytes, fixedBytes, fromHex, MAX_CBOR_BYTES, prefixedHash, toCbor, toHex,
  type Bytes32, type CborVal, type TransitionIntent,
} from '@chronolog-ledger/core'
import { decodeProgram, encodeProgram, programRef, type Program } from '@chronolog-ledger/crl-ref'
import { escrow_v1, ESCROW_V1_REF } from '@chronolog-ledger/ledger-program'
import {
  executeTransition, LEDGER_STATE_FORMAT, LedgerState, ledgerStateRoot, MissingTableNode, prollyTablesBackend, Rejection,
  requiredPredicates, type BatchContext, type EffectIntent,
} from '@chronolog-ledger/ledger-program'
import { ContentAddressedStore, MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { applicationEffectId, commandRequestKey } from '@chronolog/peer-session'

/**
 * Stateless verification of one ledger transition over the ledger's tables tree.
 *
 * The ledger's state commitment is its tables root: one Chronolog prolly tree (`state.ts`). A
 * witness is the CAS nodes the kernel reads while it runs the transition (recorded as it reads
 * them) plus the predicate programs. A verifier holding only the trusted pre-root seeds a memory CAS
 * with exactly those nodes, re-runs the kernel from the pre-root and recomputes the post-root. A node
 * the witness lacks is `WITNESS_INCOMPLETE`, never a host fault. Chronolog owns heads, order,
 * finality and the log's state root, so none of them is part of a witness; the caller supplies the
 * fact's context (`BatchContext`) as every replica derives it. Effect intentions are not in the tree
 * (the reducer keys them by Chronolog's `ctx.effectId`); verification returns them in the clear as
 * the kernel decided them, and `effectsDigest` binds each to its effect id under the fact's request.
 */
const encode = (x: unknown) => encodeLedgerCbor(toCbor(x))
const format = 'chronolog-ledger-witness/v3'
const ref = (root: Bytes32) => 'cas:sha256-' + toHex(root)

/** A CAS node as Chronolog stores it: its bytes and the 32-byte hashes it links. */
export interface WitnessNode { bytes: Uint8Array; links: Uint8Array[] }

export interface TransitionWitness {
  format: typeof format
  /** The pre-state tables root (32 bytes). */
  root: Bytes32
  /** Every tables-tree CAS node the transition reads, sorted by hash. */
  nodes: WitnessNode[]
  /** Encoded programs of the predicates the transition requires, by sorted digest. */
  programs: Uint8Array[]
}

/** The pre-state a verifier trusts: the ledger's identity (not committed by the tables) and its tables root. */
export interface LedgerPreState {
  readonly logId: Bytes32
  readonly domainId: string
  readonly stateDigest: Bytes32
}

export type VerifyStepResult =
  | { ok: false; code: string; stage: number }
  | { ok: true; postStateDigest: Bytes32; txId: Bytes32; effects: EffectIntent[]; programRefs: Bytes32[]
      fuelUsed: bigint; witnessBytes: number }

/** The pre-state root a witness claims to open. */
export const witnessStateDigest = (w: TransitionWitness) => w.root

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

/** The Chronolog effect id each intention is released under, in kernel order. */
export function effectIds(effects: readonly EffectIntent[], request: EffectRequest): string[] {
  return effects.map(e => applicationEffectId(request, e.slot, 0))
}

/**
 * Digest of a transition's effect intentions in kernel order, each with the Chronolog effect id it
 * is released under (`chronolog-ledger/effects/v2`): a statement binds which effects may be released,
 * not only what they say.
 */
export function effectsDigest(effects: readonly EffectIntent[], request: EffectRequest): Bytes32 {
  const ids = effectIds(effects, request)
  return prefixedHash('chronolog-ledger/effects/v2', encode(effects.map((e, i) => [fromHex(ids[i]!), e.slot, e.topic, e.payload])))
}

export function encodeTransitionWitness(witness: TransitionWitness): Uint8Array {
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
export function decodeTransitionWitness(raw: Uint8Array): TransitionWitness {
  const w = unpack(decodeLedgerCbor(raw)) as TransitionWitness
  if (w === null || typeof w !== 'object' || w.format !== format || !(w.root instanceof Uint8Array) ||
      !Array.isArray(w.nodes) || !w.nodes.every(n => n !== null && typeof n === 'object' && n.bytes instanceof Uint8Array &&
        Array.isArray(n.links) && n.links.every(l => l instanceof Uint8Array)) ||
      !Array.isArray(w.programs) || !w.programs.every(p => p instanceof Uint8Array) || !equalBytes(encodeTransitionWitness(w), raw))
    throw new TypeError('invalid transition witness')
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

function predicates(state: LedgerState, intent: TransitionIntent) {
  const inputs = intent.body.consumedInputs.flatMap(r => state.objects.get(toHex(r.objectId)) ?? [])
  const refs = requiredPredicates(state, intent.body, inputs)
  return [...new Set(refs.map(r => toHex(r.predicateRef[1])))].sort()
}

/**
 * Run the transition on `state`'s tables while recording the nodes it reads (the committed post-state
 * included), and return them with the predicate programs it requires.
 */
export function generateTransitionWitness(state: LedgerState, intent: TransitionIntent, ctx: BatchContext): TransitionWitness {
  const backend = state.backend as Partial<ReturnType<typeof prollyTablesBackend>>
  if (!(backend.cas instanceof ContentAddressedStore)) throw new TypeError('witness: the state is not over a prolly CAS')
  const root = ledgerStateRoot(state.fork())
  const { store, read } = recording(backend.cas)
  const replay = new LedgerState(state.logId, state.domainId, { format: LEDGER_STATE_FORMAT, tables: ref(root), intentions: {} },
    prollyTablesBackend(store))
  const programs = predicates(replay, intent).flatMap(hash => {
    const p = hash === toHex(ESCROW_V1_REF[1]) ? escrow_v1 : ctx.programs?.get(hash)
    return p ? [encodeProgram(p)] : []
  })
  const result = executeTransition(replay, intent, ctx)
  if (result.ok) result.state.tablesRoot()
  return {
    format, root, programs,
    nodes: [...read.entries()].sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0).map(([, node]) => node),
  }
}

function check(condition: unknown, code = 'WITNESS_INCOMPLETE'): asserts condition {
  if (!condition) throw new Rejection(code)
}

function verify(pre: LedgerPreState, w: TransitionWitness, intent: TransitionIntent,
    ctx: BatchContext & { maxWitnessBytes?: number }): VerifyStepResult {
  let witnessBytes: number
  try { witnessBytes = encodeTransitionWitness(w).length }
  catch (error) {
    if (error instanceof RangeError && error.message === 'CBOR byte cap') throw new Rejection('WITNESS_BUDGET_EXCEEDED')
    throw error
  }
  check(witnessBytes <= (ctx.maxWitnessBytes ?? MAX_CBOR_BYTES), 'WITNESS_BUDGET_EXCEEDED')
  check(w.format === format && equalBytes(fixedBytes(w.root), fixedBytes(pre.stateDigest)), 'ERR_PRESTATE_HEADER_MISMATCH')
  check(Array.isArray(w.nodes) && Array.isArray(w.programs))
  // A node enters under the hash of its own bytes and links: a forged node names nothing the tree reaches
  const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
  for (const node of w.nodes) cas.putSync(node.bytes, node.links.map(l => toHex(fixedBytes(l))), 'public')
  const state = new LedgerState(fixedBytes(pre.logId), pre.domainId,
    { format: LEDGER_STATE_FORMAT, tables: ref(w.root), intentions: {} }, prollyTablesBackend(cas))

  const programs = new Map<string, Program>()
  const required = predicates(state, intent)
  check(w.programs.length === required.length)
  for (const [i, raw] of w.programs.entries()) {
    let p: Program
    try { p = decodeProgram(raw) } catch { throw new Rejection('CAS_HASH_MISMATCH') }
    const hash = toHex(programRef(p)[1])
    check(hash === required[i], 'CAS_HASH_MISMATCH')
    programs.set(hash, p)
  }
  const result = executeTransition(state, intent, { ...ctx, programs })
  if (!result.ok) return { ok: false, code: result.code, stage: result.stage }
  return { ok: true, postStateDigest: ledgerStateRoot(result.state), txId: result.txId, effects: result.effects,
    programRefs: [...programs.keys()].map(fromHex), fuelUsed: result.fuelUsed, witnessBytes }
}

/**
 * Verify one transition against a trusted pre-state root. The fact's context (author time, fact
 * id, authority, attachments) comes from the caller, as every replica derives it from the Chronolog
 * fact. No ambient store, network, or clock is consulted. Stage 0 is proof failure.
 */
export function verifyStep(pre: LedgerPreState, witness: TransitionWitness, intent: TransitionIntent,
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
