import {
  compareBytes, decodeLedgerCbor, decodeObjectImport, decodeSignedStatement, decodeTransitionIntent, fromHex, principalId, toHex, utf8, validateCommitteeConfig,
  type ImportSource, type ObjectImport, type SignedStatement, type TransitionIntent,
} from '@chronolog-ledger/core'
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
   * - `reference`: the ledger's reference evaluator (`@chronolog-ledger/crl-ref` eval.ts) in the reducer,
   *   for comparison and debugging.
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
  /**
   * Roles CRL predicates see (`ctxHasCap`): `[principal id hex, tag]`.
   * TODO(upstream: shared authority model). Then read them from the log's authority (`ctx.can`).
   */
  readonly caps: readonly (readonly [string, string])[]
  /** `genesis`: the ledger runs only the predicates bound with it. `open`: a transition may add more. */
  readonly programs: 'open' | 'genesis'
  /** The ledgers whose objects this one accepts, each with the committee it believes. */
  readonly sources: readonly LedgerSourceConfig[]
}
/** `ImportSource` as JSON: the source ledger's log (hex) and domain, and its committee by key (hex) and weight (decimal), in any order. */
export interface LedgerSourceConfig {
  readonly logId: string
  readonly domainId: string
  readonly committee: readonly { readonly key: string; readonly weight: string }[]
}
export const LEDGER_PROGRAM_FORMAT = 'chronolog-ledger-program/v2'

/** One ledger transition, the payload of a `transition` command. Every value is hex CBOR. */
export interface TransitionPayload {
  readonly intent: string
  /** ML-DSA-65 public keys of the required signers and the statements' signers (each principal id is the hash of its key). */
  readonly keys: readonly string[]
  /** The signed statements the intent names, in its order. */
  readonly statements?: readonly string[]
  /** The objects of other ledgers the intent names (`ObjectImport`), in its order. */
  readonly imports?: readonly string[]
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
      !/^cas:sha256-[0-9a-f]{64}$/.test(c.crl) || (c.predicates !== 'wasm' && c.predicates !== 'reference') || (c.programs !== 'open' && c.programs !== 'genesis') || !isHex(c.logId, 32) || typeof c.domainId !== 'string' ||
      !Array.isArray(c.revokedPrincipals) || !c.revokedPrincipals.every(x => isHex(x, 32)) ||
      !Array.isArray(c.caps) || !c.caps.every(x => Array.isArray(x) && x.length === 2 && isHex(x[0], 32) && typeof x[1] === 'string'))
    throw new TypeError('config:invalid')
  decimal(c.authorityCutMs)
  decimal(c.maxFuel)
  if (!Array.isArray(c.sources)) throw new TypeError('config:invalid')
  const sources = readSources(c.sources)
  if (sources.some((s, i) => sources.some((x, j) => j < i && x.domainId === s.domainId && toHex(x.logId) === toHex(s.logId)) ||
      (toHex(s.logId) === c.logId && s.domainId === c.domainId))) throw new TypeError('config:invalid')
  return c
}
/** The sources of a config, their committees in the order certificates index them. */
export const readSources = (sources: LedgerProgramConfig['sources']): ImportSource[] => sources.map(s => {
  if (s === null || typeof s !== 'object' || !isHex(s.logId, 32) || typeof s.domainId !== 'string' || !Array.isArray(s.committee) ||
      !s.committee.every(m => isHex(m?.key, 1952))) throw new TypeError('config:invalid')
  const members = s.committee.map(m => ({ pubKey: fromHex(m.key), principalId: principalId(fromHex(m.key)), weight: decimal(m.weight) }))
    .sort((a, b) => compareBytes(a.principalId, b.principalId))
  if (!validateCommitteeConfig({ members }).ok) throw new TypeError('config:invalid')
  return { logId: fromHex(s.logId), domainId: s.domainId, committee: { members } }
})

class CodecRefusal extends Error {}
function decodePayload(raw: unknown) {
  const p = raw as TransitionPayload
  if (p === null || typeof p !== 'object' || !isHex(p.intent) || !Array.isArray(p.keys) || !p.keys.every(k => isHex(k, 1952)) ||
      ![p.statements, p.imports].every(xs => xs === undefined || (Array.isArray(xs) && xs.every(x => isHex(x)))))
    throw new CodecRefusal()
  try {
    const intent: TransitionIntent = decodeTransitionIntent(decodeLedgerCbor(fromHex(p.intent)))
    const keys = new Map<string, Uint8Array>()
    for (const k of p.keys) { const key = fromHex(k); keys.set(toHex(principalId(key)), key) }
    const statements: SignedStatement[] = (p.statements ?? []).map(a => decodeSignedStatement(fromHex(a)))
    const imports: ObjectImport[] = (p.imports ?? []).map(x => decodeObjectImport(fromHex(x)))
    return { intent, keys, statements, imports }
  } catch (error) {
    if (error instanceof RangeError || error instanceof TypeError || (error instanceof Error && /CBOR|CRL|codec/i.test(error.message)))
      throw new CodecRefusal()
    throw error
  }
}

/**
 * The ledger's page-log program: `reduce(state, tx, ctx)` runs one ledger transition (command
 * `transition`) through the kernel, its predicates on the evaluator the binding signs
 * (`LedgerProgramConfig.predicates`).
 * A refused transition leaves the state as it was (Chronolog records the refusal).
 * Consuming a guarded object writes an effect intention under `ctx.effectId`; the same fact's
 * `effects` part may release it (`chronolog/effects`), and Chronolog hands it out once that release
 * is final.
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
          revokedPrincipals: new Set(config.revokedPrincipals),
          caps: config.caps.map(([p, tag]) => [fromHex(p), utf8(tag)] as const), programs: config.programs,
          sources: decoded.imports.length ? readSources(config.sources) : [],
        },
        statements: decoded.statements, imports: decoded.imports, effectId: slot => ctx.effectId(slot),
        verifySignature: host.verifySignature,
        ...(config.predicates === 'wasm' ? { wasmInterpreter: crlViaInvokeJson(host.invokeJson, config.crl) } : {}),
      }
      const result = executeTransition(ledger, decoded.intent, batch)
      if (!result.ok) return { ok: false, code: result.code, detail: 'stage ' + result.stage }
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
        case 'intention': return ledger().intentions.get(arg('effectId')) ?? null
        case 'objects': return ledger().objects.keys()
        case 'object': return bytes(ledger().objects.bytes(arg('objectId')))
        case 'programs': return ledger().programs.keys()
        case 'definition': return bytes(ledger().definitions.bytes(arg('resourceId')))
        case 'grant': return bytes(ledger().grants.bytes(arg('objectId')))
        // One balance (decimal), or all of a principal's by resource id
        case 'balance': return (ledger().accounts.get(arg('principalId') + arg('resourceId'))?.balance ?? 0n).toString()
        case 'balances': {
          const l = ledger(), who = arg('principalId')
          if (who.length !== 64) throw new TypeError('query:argument')
          return Object.fromEntries(l.accounts.keys(who).map(k => [k.slice(64), l.accounts.get(k)!.balance.toString()]))
        }
        case 'supply': return bytes(ledger().supply.bytes(arg('resourceId')))
        case 'receipt': return ledger().receipts.get(arg('txId')) ?? null
        default: throw new TypeError('query:unknown')
      }
    },
  }
}
