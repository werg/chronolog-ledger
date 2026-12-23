import {
  compareBytes, decodeLedgerImport, decodeSignedStatement, decodeTransitionIntent, fromHex, KERNEL, MAX_PART_BYTES, principalId, toHex, utf8, validateCommitteeConfig,
  type ImportSource, type LedgerImport, type LedgerRules, type SignedStatement, type TransitionIntent,
} from '@chronolog-ledger/core'
import { runProgram } from '@chronolog-ledger/crl-ref'
import { crlViaInvokeJson, type InvokeJson } from './crl-call.js'
import { findingHolds, runByRules } from './judge.js'
import { executeTransition, type BatchContext, type LedgerSignatureVerifier, type PredicateRunner } from './kernel.js'
import { LedgerState, type LedgerStateJson, type LedgerTablesBackend } from './state.js'
import { bytesWork, CHECKABLE_FUEL } from './work.js'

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
   * The roles on the log that CRL predicates may ask about (`ctxHasCap`), sorted, at most 16. Who has
   * them is the log's authority's to say, at each fact (`rolesOf`). Chronolog 0.3.3 answers for its own
   * names: `reader`, `member`, `writer`, `publisher`, `administrator` and `agent`; asking for any other
   * is a program error, which refuses the fact.
   * TODO(upstream: capabilities a log declares, such as `escrow.arbiter`, in `ctx.can`; Spec 00 §5).
   */
  readonly roles: readonly string[]
  /** `genesis`: the ledger runs only the predicates bound with it. `open`: a transition may add more. */
  readonly programs: 'open' | 'genesis'
  /** The ledgers and committees this log's authority believes (`ImportSource`). One ledger may have several, while its committee changes. */
  readonly sources: readonly LedgerSourceConfig[]
  /**
   * For a ledger that vaults elsewhere check instead of trusting whoever signs for it (Spec 07): all
   * that decides its transitions is in this config (`checkableRules`). So `holders` says who has which role, as
   * pairs of a principal (hex) and a role, and `roles` is empty: the log's authority is not asked. `home`
   * is the ledger with the vault. It refuses transitions that could not be run there (`runByRules`).
   */
  readonly checkable?: { readonly holders: readonly (readonly [string, string])[]; readonly home: { readonly logId: string; readonly domainId: string } }
}
/** `ImportSource` as JSON: the source's log (hex) and domain, and its `committeeConfigHash` (hex). */
export interface LedgerSourceConfig {
  readonly logId: string
  readonly domainId: string
  readonly committee: string
}
export const LEDGER_PROGRAM_FORMAT = 'chronolog-ledger-program/v3'

/** One ledger transition, the payload of a `transition` command. Every value is hex CBOR. */
export interface TransitionPayload {
  readonly intent: string
  /** ML-DSA-65 public keys of the required signers and the statements' signers (each principal id is the hash of its key). */
  readonly keys: readonly string[]
  /** The signed statements the intent names, in its order. */
  readonly statements?: readonly string[]
  /** The objects of other ledgers the intent names (`LedgerImport`), in its order. */
  readonly imports?: readonly string[]
  /** What shows the findings among the statements (`Evidence`), in their order. */
  readonly evidence?: readonly string[]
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
  /** Whether `actor` (a public key in hex) has `capability` on the log, by its authority at this fact. */
  can(capability: string, actor: string): boolean
}
export type ReduceResult = { ok: true; state: LedgerStateJson } | { ok: false; code: string; detail?: string }

export interface LedgerReducerHost {
  readonly verifySignature: LedgerSignatureVerifier
  readonly invokeJson: InvokeJson
  /** The tables tree's store: `chronolog:prolly` in the sandbox; Node's default when omitted. */
  readonly tables?: LedgerTablesBackend
}

const ROLE = /^[a-z][a-z0-9_.-]{0,63}$/
const NOT_HEX = /[^0-9a-f]/
export const isHex = (v: unknown, bytes?: number): v is string =>
  typeof v === 'string' && v.length % 2 === 0 && (bytes === undefined || v.length === bytes * 2) && !NOT_HEX.test(v)
const decimal = (v: unknown): bigint => {
  if (typeof v !== 'string' || !/^(?:0|[1-9][0-9]{0,19})$/.test(v)) throw new TypeError('config:decimal')
  return BigInt(v)
}

export function readConfig(value: unknown): LedgerProgramConfig {
  const c = value as LedgerProgramConfig
  if (c === null || typeof c !== 'object' || c.format !== LEDGER_PROGRAM_FORMAT || typeof c.crl !== 'string' ||
      !/^cas:sha256-[0-9a-f]{64}$/.test(c.crl) || (c.predicates !== 'wasm' && c.predicates !== 'reference') || (c.programs !== 'open' && c.programs !== 'genesis') || !isHex(c.logId, 32) || typeof c.domainId !== 'string' ||
      !Array.isArray(c.revokedPrincipals) || !c.revokedPrincipals.every(x => isHex(x, 32)) ||
      !Array.isArray(c.roles) || c.roles.length > 16 || !c.roles.every((x, i) => typeof x === 'string' && ROLE.test(x) && (i === 0 || c.roles[i - 1]! < x)))
    throw new TypeError('config:invalid')
  decimal(c.authorityCutMs)
  decimal(c.maxFuel)
  if (!Array.isArray(c.sources)) throw new TypeError('config:invalid')
  if (c.checkable !== undefined && (c.roles.length || decimal(c.maxFuel) > CHECKABLE_FUEL || !Array.isArray(c.checkable?.holders) || !c.checkable.holders.every(h => Array.isArray(h) && h.length === 2 && isHex(h[0], 32) && typeof h[1] === 'string' && ROLE.test(h[1])) || !isHex(c.checkable.home?.logId, 32) || typeof c.checkable.home.domainId !== 'string'))
    throw new TypeError('config:invalid')
  const sources = readSources(c.sources).map(x => toHex(x.logId) + toHex(x.committeeConfigHash) + x.domainId)
  if (new Set(sources).size !== sources.length || c.sources.some(x => x.logId === c.logId && x.domainId === c.domainId)) throw new TypeError('config:invalid')
  return c
}
export const readSources = (sources: LedgerProgramConfig['sources']): ImportSource[] => sources.map(s => {
  if (s === null || typeof s !== 'object' || !isHex(s.logId, 32) || typeof s.domainId !== 'string' || !isHex(s.committee, 32)) throw new TypeError('config:invalid')
  return { logId: fromHex(s.logId), domainId: s.domainId, committeeConfigHash: fromHex(s.committee) }
})

/** The rules of a `checkable` ledger: what a vault that checks it knows it by (`rulesHash`). */
export function checkableRules(c: LedgerProgramConfig): LedgerRules {
  if (!c.checkable) throw new TypeError('ledger: not checkable')
  return { kernel: KERNEL, logId: fromHex(c.logId), domainId: c.domainId, crl: fromHex(c.crl.slice(-64)), authorityCutMs: decimal(c.authorityCutMs), maxFuel: decimal(c.maxFuel),
    programs: c.programs, revokedPrincipals: c.revokedPrincipals.map(fromHex), sources: readSources(c.sources),
    holders: c.checkable.holders.map(([who, role]) => ({ principalId: fromHex(who), role })), home: { logId: fromHex(c.checkable.home.logId), domainId: c.checkable.home.domainId } }
}

class CodecRefusal extends Error {}
class TooLarge extends Error {}
function decodePayload(raw: unknown, maxFuel: bigint) {
  const p = raw as TransitionPayload
  if (p === null || typeof p !== 'object' || !isHex(p.intent) || !Array.isArray(p.keys) || !p.keys.every(k => isHex(k, 1952)) ||
      ![p.statements, p.imports, p.evidence].every(xs => xs === undefined || (Array.isArray(xs) && xs.every(x => isHex(x)))))
    throw new CodecRefusal()
  const bytes = [p.intent, ...p.keys, ...p.statements ?? [], ...p.imports ?? []].reduce((n, x) => n + x.length / 2, 0), evidence = (p.evidence ?? []).map(fromHex)
  // What costs too much by its bytes alone is not decoded
  if (bytesWork(bytes, evidence) > maxFuel) throw new TooLarge()
  try {
    const intent: TransitionIntent = decodeTransitionIntent(fromHex(p.intent))
    const keys = p.keys.map(fromHex)
    const statements: SignedStatement[] = (p.statements ?? []).map(a => decodeSignedStatement(fromHex(a)))
    const imports: LedgerImport[] = (p.imports ?? []).map(x => decodeLedgerImport(fromHex(x)))
    if (evidence.some(x => x.length > MAX_PART_BYTES)) throw new CodecRefusal()
    return { intent, keys, statements, imports, evidence, bytes }
  } catch (error) {
    if (error instanceof RangeError || error instanceof TypeError || (error instanceof Error && /CBOR|CRL|codec/i.test(error.message)))
      throw new CodecRefusal()
    throw error
  }
}

/**
 * The roles of everyone whose signature the transition carries, by principal and role. The kernel
 * refuses a transition that lacks one of their keys, so its author cannot leave a role out.
 */
function rolesOf(roles: readonly string[], { intent, statements, keys }: ReturnType<typeof decodePayload>, ctx: ReducerCtx): [Uint8Array, Uint8Array][] {
  if (!roles.length) return []
  const byId = new Map(keys.map(k => [toHex(principalId(k)), k]))
  const signers = new Map([intent.body.requiredSigners, ...statements.map(s => s.core.signers)].flat().map(who => [toHex(who), who]))
  return [...signers].sort(([a], [b]) => a < b ? -1 : 1).flatMap(([hex, who]) => {
    const key = byId.get(hex)
    return key ? roles.filter(role => ctx.can(role, toHex(key))).map((role): [Uint8Array, Uint8Array] => [who, utf8(role)]) : []
  })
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
      try { decoded = decodePayload(tx.payload, decimal(config.maxFuel)) } catch (error) {
        if (error instanceof TooLarge) return { ok: false, code: 'bounds:exceeded', detail: 'stage 0' }
        if (error instanceof CodecRefusal) return { ok: false, code: 'codec:invalid_cbor' }
        throw error
      }
      const ledger = new LedgerState(fromHex(config.logId), config.domainId, state as LedgerStateJson, host.tables)
      const fact = { factId: fromHex(tx.factId), effectiveTimeMs: BigInt(tx.authorTimestampMs), effectId: (slot: string) => ctx.effectId(slot) }
      const runner: PredicateRunner = config.predicates === 'wasm' ? crlViaInvokeJson(host.invokeJson, config.crl) : { runProgram: (p, c, _redeemer, limit) => runProgram(p, c, limit) }
      const batch: BatchContext = {
        ...fact, remainingStatementFuel: decimal(config.maxFuel), bytes: decoded.bytes,
        authority: {
          authorityCutMs: decimal(config.authorityCutMs), keys: decoded.keys,
          revokedPrincipals: new Set(config.revokedPrincipals),
          caps: rolesOf(config.roles, decoded, ctx), programs: config.programs,
          sources: decoded.imports.length ? readSources(config.sources) : [],
        },
        statements: decoded.statements, imports: decoded.imports,
        findings: { evidence: decoded.evidence, holds: findingHolds({ verifySignature: host.verifySignature, interpreter: crl => toHex(crl) === config.crl.slice(-64) ? runner : null }) },
        verifySignature: host.verifySignature, wasmInterpreter: runner,
      }
      if (config.checkable) {
        const step = decoded.evidence.length ? { ok: false as const, code: 'finding:mismatch', stage: 2 }
          : runByRules(checkableRules(config), ledger, decoded, fact, { verifySignature: host.verifySignature, runner })
        return step.ok ? { ok: true, state: step.result.state.toJson() } : { ok: false, code: step.code, detail: 'stage ' + step.stage }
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
        case 'receipt': return ledger().receipts.get(arg('planId')) ?? null
        default: throw new TypeError('query:unknown')
      }
    },
  }
}
