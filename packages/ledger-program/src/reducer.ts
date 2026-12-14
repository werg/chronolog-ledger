import {
  decodeLedgerCbor, decodeSignedBilateralAgreement, decodeTransitionIntent, fromHex, principalId, toHex, utf8,
  type SignedBilateralAgreement, type TransitionIntent,
} from '@chronolog-ledger/core'
import { decodeProgram, programRef, type Program } from '@chronolog-ledger/crl-ref'
import { crlViaInvokeJson, type InvokeJson } from './crl-call.js'
import { executeTransition, type BatchContext, type LedgerSignatureVerifier } from './kernel.js'
import { LedgerState, type LedgerStateJson, type LedgerTablesBackend } from './state.js'

/**
 * The ledger binding's signed config (`ctx.config`, part of the program hash). It is the ledger
 * authority on a page log: changing any field is a rebind, a Chronolog authority act.
 */
export interface LedgerProgramConfig {
  readonly format: typeof LEDGER_PROGRAM_FORMAT
  /** The pinned CRL interpreter (`cas:sha256-<hash>`). A config ref is admitted content. */
  readonly crl: string
  /**
   * Which evaluator runs CRL predicates. Both are deterministic and agree with the Lean model on
   * outcome and statement fuel (`conformance/transition-parity.test.ts`); the choice is signed.
   * - `wasm`: the pinned interpreter `crl` through `chronolog:wasm`.
   * - `reference`: the ledger's reference evaluator (`@chronolog-ledger/crl-ref` eval.ts) in the reducer.
   * TODO(upstream: a page-log fact fuel budget that admits a CRL wasm call). At a20f857a the page-log
   * fold meters with the kernel's `DEFAULT_COST_SCHEDULE`, whose `wasmOps` weight 1 overrides the
   * sandbox's unscheduled 10,000 instructions per fuel: each wasm instruction costs one fuel against
   * a fixed 1,000,000 per fact (log-session.ts `fuelBudget`). The escrow Init predicate alone takes
   * ~2.46M interpreter instructions (`vm:fuel_exhausted`, ledger-session.test.ts), so `LedgerSession`
   * binds `reference` until that budget or weight changes (or is set per domain).
   */
  readonly predicates: 'wasm' | 'reference'
  /** The ledger log id intents name (hex): the page log's id for a ledger bound by `LedgerSession`. */
  readonly logId: string
  /** The ledger domain id intents name. */
  readonly domainId: string
  /** The authority cut (author-time ms) intents and capabilities pin (decimal). Raised by rebinding. */
  readonly authorityCutMs: string
  /** Statement fuel a transition may declare (decimal); keep CRL fuel below Chronolog's per-fact limit. */
  readonly maxFuel: string
  readonly revokedPrincipals: readonly string[]
  readonly revokedCaps: readonly string[]
  /**
   * Scope capabilities CRL predicates see (`ctxCaps`): `[principal id hex, tag]`.
   * TODO(upstream: shared authority model — escrow.arbiter via roles and ctx.can). Then derive ctxCaps
   * from the authority instead of the binding config.
   */
  readonly caps: readonly (readonly [string, string])[]
}
export const LEDGER_PROGRAM_FORMAT = 'chronolog-ledger-program/v1'

/** One ledger transition, the payload of a `transition` command. Every value is hex CBOR. */
export interface TransitionPayload {
  readonly intent: string
  /** ML-DSA-65 public keys of the required signers (each principal id is the hash of its key). */
  readonly keys: readonly string[]
  readonly agreements?: readonly string[]
  /** Programs of non-built-in predicates the transition invokes (`encodeProgram`). */
  readonly programs?: readonly string[]
}

export interface ReducerTx {
  readonly intent: string
  readonly payload: unknown
  readonly factId: string
  readonly authorTimestampMs: number
}
export interface ReducerCtx {
  readonly config: unknown
  effectId(slot: string): string
}
export type ReduceResult = { ok: true; state: LedgerStateJson } | { ok: false; code: string; detail?: string }

export interface LedgerReducerHost {
  readonly verifySignature: LedgerSignatureVerifier
  readonly invokeJson: InvokeJson
  /** The tables tree's store: `chronolog:prolly` in the sandbox; Node's default when omitted. */
  readonly tables?: LedgerTablesBackend
}

const HEX = /^(?:[0-9a-f]{2})*$/
const isHex = (v: unknown, bytes?: number): v is string =>
  typeof v === 'string' && HEX.test(v) && (bytes === undefined || v.length === bytes * 2)
const decimal = (v: unknown): bigint => {
  if (typeof v !== 'string' || !/^(?:0|[1-9][0-9]{0,19})$/.test(v)) throw new TypeError('config:decimal')
  return BigInt(v)
}

export function readConfig(value: unknown): LedgerProgramConfig {
  const c = value as LedgerProgramConfig
  if (c === null || typeof c !== 'object' || c.format !== LEDGER_PROGRAM_FORMAT || typeof c.crl !== 'string' ||
      !/^cas:sha256-[0-9a-f]{64}$/.test(c.crl) || (c.predicates !== 'wasm' && c.predicates !== 'reference') || !isHex(c.logId, 32) || typeof c.domainId !== 'string' ||
      !Array.isArray(c.revokedPrincipals) || !c.revokedPrincipals.every(x => isHex(x, 32)) ||
      !Array.isArray(c.revokedCaps) || !c.revokedCaps.every(x => isHex(x, 32)) ||
      !Array.isArray(c.caps) || !c.caps.every(x => Array.isArray(x) && x.length === 2 && isHex(x[0], 32) && typeof x[1] === 'string'))
    throw new TypeError('config:invalid')
  decimal(c.authorityCutMs)
  decimal(c.maxFuel)
  return c
}

class CodecRefusal extends Error {}
function decodePayload(raw: unknown) {
  const p = raw as TransitionPayload
  if (p === null || typeof p !== 'object' || !isHex(p.intent) || !Array.isArray(p.keys) || !p.keys.every(k => isHex(k, 1952)) ||
      (p.agreements !== undefined && !(Array.isArray(p.agreements) && p.agreements.every(a => isHex(a)))) ||
      (p.programs !== undefined && !(Array.isArray(p.programs) && p.programs.every(a => isHex(a)))))
    throw new CodecRefusal()
  try {
    const intent: TransitionIntent = decodeTransitionIntent(decodeLedgerCbor(fromHex(p.intent)))
    const keys = new Map<string, Uint8Array>()
    for (const k of p.keys) { const key = fromHex(k); keys.set(toHex(principalId(key)), key) }
    const agreements: SignedBilateralAgreement[] = (p.agreements ?? []).map(a => decodeSignedBilateralAgreement(decodeLedgerCbor(fromHex(a))))
    const programs = new Map<string, Program>()
    for (const raw of p.programs ?? []) {
      const program = decodeProgram(fromHex(raw))
      programs.set(toHex(programRef(program)[1]), program)
    }
    return { intent, keys, agreements, programs }
  } catch (error) {
    if (error instanceof RangeError || error instanceof TypeError || (error instanceof Error && /CBOR|CRL|codec/i.test(error.message)))
      throw new CodecRefusal()
    throw error
  }
}

/**
 * The ledger's page-log program: `reduce(state, tx, ctx)` runs one ledger transition (command
 * `transition`) through the kernel. Predicates run on the reference CRL evaluator: a binding may ask for
 * the pinned CRL interpreter through `chronolog:wasm` (`predicates: 'wasm'`), but `LedgerSession` binds
 * `reference` until the fuel TODO on `LedgerProgramConfig.predicates` is resolved.
 * A refused transition leaves the state as it was (Chronolog records the refusal).
 * A payout writes its effect intention under `ctx.effectId`; the same fact's `effects` part releases
 * it (`chronolog/effects`), and Chronolog hands it out once that release is final.
 */
export function createLedgerReducer(host: LedgerReducerHost) {
  return {
    reduce(state: unknown, tx: ReducerTx, ctx: ReducerCtx): ReduceResult {
      const config = readConfig(ctx.config)
      if (tx.intent !== 'transition') return { ok: false, code: 'ledger:unknown_command', detail: String(tx.intent) }
      let decoded: ReturnType<typeof decodePayload>
      try { decoded = decodePayload(tx.payload) } catch (error) {
        if (error instanceof CodecRefusal) return { ok: false, code: 'codec:invalid_cbor' }
        throw error
      }
      const ledger = new LedgerState(fromHex(config.logId), config.domainId, state as LedgerStateJson, host.tables)
      const batch: BatchContext = {
        factId: fromHex(tx.factId),
        effectiveTimeMs: BigInt(tx.authorTimestampMs), remainingStatementFuel: decimal(config.maxFuel),
        authority: {
          authorityCutMs: decimal(config.authorityCutMs), keys: decoded.keys,
          revokedPrincipals: new Set(config.revokedPrincipals), revokedCaps: new Set(config.revokedCaps),
          caps: config.caps.map(([p, tag]) => [fromHex(p), utf8(tag)] as const),
        },
        agreements: decoded.agreements, programs: decoded.programs,
        verifySignature: host.verifySignature,
        ...(config.predicates === 'wasm' ? { wasmInterpreter: crlViaInvokeJson(host.invokeJson, config.crl) } : {}),
      }
      const result = executeTransition(ledger, decoded.intent, batch)
      if (!result.ok) return { ok: false, code: result.code, detail: 'stage ' + result.stage }
      for (const e of result.effects) {
        const id = ctx.effectId(e.slot)
        result.state.intentions[id] = { id, topic: e.topic, payload: e.payload }
      }
      return { ok: true, state: result.state.toJson() }
    },
    query(state: unknown, input: unknown): unknown {
      const s = state as LedgerStateJson
      if (input === null || input === undefined) return s
      const ledger = () => new LedgerState(new Uint8Array(32), '', s, host.tables)
      const bytes = (b: Uint8Array | undefined) => b === undefined ? null : toHex(b)
      const q = input as { query?: unknown; arguments?: Record<string, unknown> }
      const arg = (name: string) => {
        const v = q.arguments?.[name]
        if (!isHex(v)) throw new TypeError('query:argument')
        return v
      }
      switch (q.query) {
        // The effects program's source query: `{ id, topic, payload }` or null.
        case 'intention': return s.intentions[arg('effectId')] ?? null
        case 'objects': return ledger().objects.keys()
        case 'object': return bytes(ledger().objects.bytes(arg('objectId')))
        case 'supply': return bytes(ledger().supply.bytes(arg('resourceId')))
        case 'receipt': return ledger().receipts.get(arg('txId')) ?? null
        default: throw new TypeError('query:unknown')
      }
    },
  }
}
