import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { expect } from 'vitest'
import {
  decodeLedgerImport, decodeSignedStatement, decodeTransitionIntent, encodeLedgerCbor, encodeResourceDescriptor, encodeSignedStatement, encodeTransitionIntent, encodeVersionedObject,
  equalBytes, fromHex, MAX_PART_BYTES, principalId, resourceId, sha256, toCbor, toHex, u256ToBytes, utf8,
  type ImportSource, type IntentBody, type ResourceDescriptor, type SignedStatement, type TransitionIntent, type VersionedObject,
} from '@chronolog-ledger/core'
import { encodeProgram } from '@chronolog-ledger/crl-ref'
import { buildIntent, NO_DATUM, signIntent, type IntentPlan, type LedgerRef, type Signer } from '@chronolog-ledger/kit'
import {
  bytesWork, createLedgerReducer, emptyState, executeTransition, findingHolds, genesisState, LEDGER_PROGRAM_FORMAT, LedgerState, ledgerStateRoot,
  type BatchContext, type EffectIntention, type LedgerGenesis, type LedgerProgramConfig, type LedgerSignatureVerifier, type TransitionPayload,
} from '@chronolog-ledger/ledger-program'
import { CRL_INTERPRETER_SHA256, CrlWasmInterpreter } from '@chronolog-ledger/runtime'
import { binary, nodeInvokeJson } from './interpreter-fixture.js'
import { native, RUST_COMMANDS } from './rust-oracle.js'
import type { Carried } from './source-ledger.js'

/**
 * What the Lean parity suites share. A `Scenario` is a ledger genesis and the transitions run on it,
 * one after another; a refused one leaves the state as it was. Every engine gets the same bytes: the
 * Lean oracle (`leanRows`), the kernel with either evaluator (`kernelRows`) and the reducer
 * (`reducerRows`; `transition-parity.test.ts` also runs it in Chronolog's QuickJS sandbox).
 */
export const repeated = (n: number, b: number) => new Uint8Array(n).fill(b)
export const fixed = (b: number) => repeated(32, b)
export const key = (b: number) => repeated(1952, b)

// TEST DOUBLE, not a signature. The Lean oracle has no ML-DSA-65, so both sides use this SHA-256
// relation to produce identical signed bytes. Use it only against the oracle; every other ledger
// test signs with real keys (`@chronolog-ledger/kit/testing` `testSigner`).
export function fixtureSign(pk: Uint8Array, msg: Uint8Array): Uint8Array {
  const sig = new Uint8Array(3309)
  sig.set(sha256(Uint8Array.from([...pk, ...msg])), 0)
  return sig
}
/** `fixture-crypto.mjs` is the same relation for the bundled reducer. */
export const fixtureVerify: LedgerSignatureVerifier = (pk, msg, sig) =>
  pk.length === 1952 && sig.length === 3309 && equalBytes(fixtureSign(pk, msg), sig)

export const fixtureSigner = (n: number): Signer => ({ publicKey: key(n), principalId: principalId(key(n)), sign: d => fixtureSign(key(n), d) })
export const [alice, bob, carol, dave] = [1, 2, 3, 4].map(fixtureSigner) as [Signer, Signer, Signer, Signer]
export const SIGNERS: readonly Signer[] = [alice, bob, carol, dave]
export const LEDGER: LedgerRef = { logId: fixed(1), domainId: 'escrow', authorityCutMs: 1n }

/** mulberry32: the same numbers for the same seed everywhere. */
export function random(seed: number) {
  let a = seed >>> 0
  const next = () => {
    a = (a + 0x6d2b79f5) >>> 0
    let t = a
    t = Math.imul(t ^ (t >>> 15), t | 1)
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61)
    return ((t ^ (t >>> 14)) >>> 0) / 2 ** 32
  }
  const below = (n: number) => Math.floor(next() * n)
  return { below, chance: (p: number) => next() < p, pick: <T>(xs: readonly T[]): T => xs[below(xs.length)]!,
    some: <T>(xs: readonly T[], most: number): T[] => [...xs].sort(() => next() - 0.5).slice(0, below(most + 1)) }
}
export type Random = ReturnType<typeof random>

export const encode = (x: unknown) => encodeLedgerCbor(toCbor(x))
export const bySort = (a: Uint8Array, b: Uint8Array) => toHex(a) < toHex(b) ? -1 : 1
export function descriptor(issuer: Signer, name: string, more: Partial<ResourceDescriptor> = {}): ResourceDescriptor {
  const salt = sha256(utf8(name))
  return { resourceId: resourceId(LEDGER.logId, LEDGER.domainId, issuer.principalId, salt), kind: 'fungible', originLogId: LEDGER.logId,
    originDomainId: LEDGER.domainId, issuerPrincipalId: issuer.principalId, salt, displayDecimals: 0, supplyPolicy: 'capability-controlled',
    maxSupply: null, policyPredicateRef: null, metadataDigest: sha256(utf8(name)), ...more }
}
export const genesisObject = (name: string, more: Partial<VersionedObject> & Pick<VersionedObject, 'ownership'>): VersionedObject => ({
  objectId: sha256(utf8('object ' + name)), version: 0n, domainId: LEDGER.domainId, resources: [], datum: NO_DATUM, capability: null,
  provenance: { originLogId: LEDGER.logId, originDomainId: LEDGER.domainId, createdTxId: fixed(0) }, ...more })

/** What a ledger's binding signs, as far as a transition can tell. */
export interface Binding {
  cut: bigint
  revoked: readonly Uint8Array[]
  caps: readonly (readonly [Uint8Array, string])[]
  programs: 'open' | 'genesis'
  maxFuel: bigint
  sources: readonly ImportSource[]
}
const BINDING: Binding = { cut: 1n, revoked: [], caps: [], programs: 'genesis', maxFuel: 4_000_000n, sources: [] }

export interface StepOptions {
  /** The fact's author time; `Scenario.now` when absent. */
  time?: bigint
  /** The ledger rebound for this transition only. */
  binding?: Partial<Binding>
  keys?: readonly Uint8Array[]
  /** Statements the fact carries in place of those the plan names. */
  statements?: readonly (SignedStatement | Uint8Array)[]
  /** The imports the fact carries. */
  imports?: readonly Carried[]
  /** What is to show the findings among the statements. */
  evidence?: readonly Uint8Array[]
  /** Change the body before it is signed. */
  edit?: (body: IntentBody) => void
  /** Change the signed transition. */
  tamper?: (intent: TransitionIntent) => TransitionIntent
}
export interface Step {
  name: string
  /** `accepted`, or `<code>@<stage>`; stage 0 is a transition that does not decode. Null in a generated scenario. */
  expected: string | null
  /** The transition's canonical bytes, and its statements'. */
  intent: Uint8Array
  statements: readonly Uint8Array[]
  imports: readonly Pick<Carried, 'bytes'>[]
  evidence: readonly Uint8Array[]
  keys: readonly Uint8Array[]
  time: bigint
  factId: Uint8Array
  binding: Binding
  /** Whether a page log bound as the scenario is can hold it: later than everything accepted, under the same binding. */
  onLog: boolean
}
export interface Row { code: string; root: string; fuel: bigint; effects: readonly EffectIntention[] }

export const effectIdOf = (slot: string) => toHex(sha256(utf8(slot)))
const wasm = new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)

/** What a step brings beside evidence. */
export const bytesOf = (step: Step) => [step.intent, ...step.keys, ...step.statements, ...step.imports.map(x => x.bytes)].reduce((n, x) => n + x.length, 0)
/** What the reducer decodes before the kernel runs. */
function decodeStep(step: Step) {
  if (step.evidence.some(x => x.length > MAX_PART_BYTES)) throw new RangeError('CBOR byte cap')
  return { intent: decodeTransitionIntent(step.intent), statements: step.statements.map(s => decodeSignedStatement(s)), imports: step.imports.map(x => decodeLedgerImport(x.bytes)) }
}
export function kernelStep(state: LedgerState, step: Step, evaluator: 'reference' | 'wasm' = 'reference') {
  const { binding: b } = step, { intent, statements, imports } = decodeStep(step)
  const ctx: BatchContext = { effectiveTimeMs: step.time, factId: step.factId, remainingStatementFuel: b.maxFuel, verifySignature: fixtureVerify,
    authority: { authorityCutMs: b.cut, keys: step.keys, revokedPrincipals: new Set(b.revoked.map(toHex)),
      caps: b.caps.map(([p, role]) => [p, utf8(role)] as const), programs: b.programs, sources: b.sources },
    statements, imports, findings: { evidence: step.evidence, holds: findingHolds({ verifySignature: fixtureVerify, interpreter: () => null }) }, effectId: effectIdOf, bytes: bytesOf(step), ...(evaluator === 'wasm' ? { wasmInterpreter: wasm } : {}) }
  return { result: executeTransition(state, intent, ctx), intent, ctx }
}

export class Scenario {
  readonly steps: Step[] = []
  readonly binding: Binding
  state: LedgerState
  now = 1000n
  private last = 0n

  /** `amended` replaces entries of the initial state after `genesisState` made it, as only a binder who skips its checks can. */
  constructor(readonly name: string, readonly genesis: Omit<LedgerGenesis, 'logId' | 'domainId'>, binding: Partial<Binding> = {},
    readonly amended: Readonly<Record<string, string>> = {}) {
    this.binding = { ...BINDING, ...binding }
    this.state = this.start()
  }
  /** The initial state's entries, as the binder signs them. */
  entries(): Record<string, string> { return { ...genesisState({ ...LEDGER, ...this.genesis }).pending, ...this.amended } }
  start(): LedgerState { return new LedgerState(LEDGER.logId, LEDGER.domainId, { ...emptyState(), pending: this.entries() }) }
  /** The same ledger with the same past, to go another way from here. */
  branch(name: string): Scenario {
    const s = new Scenario(this.name + ', ' + name, this.genesis, this.binding, this.amended)
    s.steps.push(...this.steps)
    s.state = this.state
    s.now = this.now
    s.last = this.last
    return s
  }
  signed(plan: IntentPlan, o: StepOptions = {}): TransitionIntent {
    const body = buildIntent(LEDGER, plan)
    o.edit?.(body)
    const intent = signIntent(body, SIGNERS)
    return o.tamper ? o.tamper(intent) : intent
  }
  /** Add a transition and run it. Returns its outputs, none when it is refused. */
  run(name: string, plan: IntentPlan, expected: string | null = 'accepted', o: StepOptions = {}): VersionedObject[] {
    const statements = (o.statements ?? plan.statements ?? []).map(s => s instanceof Uint8Array ? s : encodeLedgerCbor(encodeSignedStatement(s)))
    return this.add(name, encodeLedgerCbor(encodeTransitionIntent(this.signed(plan, o))), statements, expected, o)
  }
  /** Add a transition from its bytes. */
  add(name: string, intent: Uint8Array, statements: readonly Uint8Array[], expected: string | null, o: StepOptions = {}): VersionedObject[] {
    const time = o.time ?? this.now
    const step: Step = { name, expected, intent, statements, imports: o.imports ?? [], evidence: o.evidence ?? [], time, factId: sha256(utf8(this.name + ' ' + this.steps.length)),
      keys: o.keys ?? SIGNERS.map(s => s.publicKey), binding: { ...this.binding, ...o.binding }, onLog: !o.binding && time > this.last }
    this.steps.push(step)
    if (bytesWork(bytesOf(step), step.evidence) > step.binding.maxFuel) return []
    let outcome: ReturnType<typeof kernelStep>['result']
    try { outcome = kernelStep(this.state, step).result } catch (error) {
      if ((expected === null || expected.endsWith('@0')) && isCodecError(error)) return []
      throw error
    }
    if (!outcome.ok) {
      // Later steps name what this one was to create
      if (expected === 'accepted') throw new Error(`${this.name}: ${name}: ${outcome.code}@${outcome.stage}`)
      return []
    }
    this.state = outcome.state
    this.last = time
    if (time >= this.now) this.now = time + 1n
    return outcome.outputs
  }
}
const isCodecError = (error: unknown) => error instanceof RangeError || error instanceof TypeError

// ---- Engines ----------------------------------------------------------------------------------

const rootOf = (s: LedgerState) => toHex(ledgerStateRoot(s))
/** Every step's outcome in the kernel, with the predicates on `evaluator`. */
export function kernelRows(s: Scenario, evaluator: 'reference' | 'wasm' = 'reference'): Row[] {
  let state = s.start()
  return s.steps.map((step): Row => {
    // What costs too much by its bytes alone is not decoded
    const bytes = bytesWork(bytesOf(step), step.evidence)
    if (bytes > step.binding.maxFuel) return { code: 'bounds:exceeded@0', root: rootOf(state), fuel: bytes, effects: [] }
    let result: ReturnType<typeof kernelStep>['result']
    try { result = kernelStep(state, step, evaluator).result } catch (error) {
      if (!isCodecError(error)) throw error
      return { code: 'codec:invalid_cbor@0', root: rootOf(state), fuel: bytes, effects: [] }
    }
    if (result.ok) state = result.state
    return { code: result.ok ? 'accepted' : result.code + '@' + result.stage, root: rootOf(state), fuel: result.fuelUsed,
      effects: result.ok ? result.effects : [] }
  })
}

export const programConfig = (b: Binding, predicates: LedgerProgramConfig['predicates']): LedgerProgramConfig => ({
  format: LEDGER_PROGRAM_FORMAT, crl: 'cas:sha256-' + CRL_INTERPRETER_SHA256, predicates, logId: toHex(LEDGER.logId), domainId: LEDGER.domainId,
  authorityCutMs: b.cut.toString(), maxFuel: b.maxFuel.toString(), revokedPrincipals: b.revoked.map(toHex),
  roles: [...new Set(b.caps.map(([, role]) => role))].sort(), programs: b.programs,
  sources: b.sources.map(s => ({ logId: toHex(s.logId), domainId: s.domainId, committee: toHex(s.committeeConfigHash) })) })
export const stepPayload = (step: Step): TransitionPayload =>
  ({ intent: toHex(step.intent), keys: step.keys.map(toHex), statements: step.statements.map(toHex), imports: step.imports.map(x => toHex(x.bytes)), evidence: step.evidence.map(toHex) })
/** What a reducer's refusal says: its detail names the stage, or the transition did not decode. */
export const refusal = (code: string, detail?: string) => code + '@' + (/^stage (\d)$/.exec(detail ?? '')?.[1] ?? '0')

/** Every step's outcome in the production reducer, in Node. The root covers the effects: they are entries of the tables. */
export function reducerRows(s: Scenario, predicates: LedgerProgramConfig['predicates']): Pick<Row, 'code' | 'root'>[] {
  const reducer = createLedgerReducer({ verifySignature: fixtureVerify, invokeJson: nodeInvokeJson })
  let state = s.start().toJson()
  return s.steps.map(step => {
    const r = reducer.reduce(state, { intent: 'transition', payload: stepPayload(step), factId: toHex(step.factId), authorTimestampMs: Number(step.time) },
      { config: programConfig(step.binding, predicates), effectId: effectIdOf,
        can: (role, actor) => step.binding.caps.some(([p, r]) => r === role && equalBytes(p, principalId(fromHex(actor)))) })
    if (r.ok) state = r.state
    return { code: r.ok ? 'accepted' : refusal(r.code, r.detail), root: state.tables.slice('cas:sha256-'.length) }
  })
}

export const ORACLE_BIN = fileURLToPath(new URL('../formal/lean/.lake/build/bin/crl-oracle', import.meta.url))
/**
 * Run the Lean oracle; every line it prints is JSON. `lines` go to its standard input. The rules in Rust get
 * the same lines wherever they answer the command, and must give the same text.
 */
export function oracle(args: readonly string[], lines: readonly Uint8Array[] = []): unknown[] {
  const lean = execFileSync(ORACLE_BIN, args, { encoding: 'utf8', maxBuffer: 256 << 20, input: lines.map(l => toHex(l) + '\n').join('') }).trimEnd().split('\n')
  const command = RUST_COMMANDS.find(c => c === args[0]), answers = lean.map(l => JSON.parse(l) as unknown)
  if (command) expect({ rust: native(command, lines).map(l => JSON.parse(l) as unknown) }).toEqual({ rust: answers })
  return answers
}
/** A scenario as the oracle reads it (formal/lean/Oracle/Main.lean `readRequest`). */
export function leanRequest(s: Scenario): Uint8Array {
  const keys = SIGNERS.map(x => x.publicKey), shared = keys.map(toHex).join()
  const sources = (all: readonly ImportSource[]) => all.map(x => [x.logId, x.domainId, x.committeeConfigHash])
  return encode([LEDGER.logId, LEDGER.domainId, keys, sources(s.binding.sources), Object.entries(s.entries()).map(([k, v]) => [k, fromHex(v)]),
    s.steps.map(x => [x.intent, x.time, x.factId, x.binding.cut, x.keys.map(toHex).join() === shared ? null : x.keys, x.binding.revoked,
      x.binding.caps.map(([p, role]) => [p, utf8(role)]), x.binding.programs === 'open', x.binding.maxFuel, x.statements,
      x.binding.sources === s.binding.sources ? null : sources(x.binding.sources), x.imports.map(i => i.bytes), x.evidence])])
}
/** What Lean's `genesisState` makes of each genesis: the root it starts from, or the refusal. */
export function leanGenesis(all: readonly Scenario['genesis'][]) {
  return oracle(['genesis'], all.map(g => encode([LEDGER.logId, LEDGER.domainId, (g.programs ?? []).map(encodeProgram),
    (g.resources ?? []).map(d => encodeLedgerCbor(encodeResourceDescriptor(d))),
    (g.accounts ?? []).map(a => ({ ...a, amount: u256ToBytes(a.amount) })), (g.objects ?? []).map(o => encodeLedgerCbor(encodeVersionedObject(o)))]))) as { code: string; root?: string }[]
}
/** The same of the kernel's. */
export function kernelGenesis(g: Scenario['genesis']): { code: string; root?: string } {
  try {
    return { code: 'accepted', root: rootOf(new LedgerState(LEDGER.logId, LEDGER.domainId, genesisState({ ...LEDGER, ...g }))) }
  } catch (error) {
    if (error instanceof Error && error.name === 'Rejection') return { code: error.message }
    throw error
  }
}
interface LeanRow { code: string; stage: number; fuel: number; root: string; effects: { id: string; slot: string; topic: string; payload: string }[] }
/** Every step's outcome in Lean, for each scenario. Effect payloads are their canonical bytes in hex. */
export const leanRows = (scenarios: readonly Scenario[]) => rowsOf(oracle(['run'], scenarios.map(leanRequest)))
/** The same of the rules in Rust alone, for what the model in Lean cannot tell. */
export const rustRows = (scenarios: readonly Scenario[]) => rowsOf(native('run', scenarios.map(leanRequest)).map(l => JSON.parse(l) as unknown))
const rowsOf = (answers: readonly unknown[]) => (answers as LeanRow[][]).map(rows => rows.map(r => ({
  code: r.code === 'accepted' ? r.code : r.code + '@' + r.stage, root: r.root, fuel: BigInt(r.fuel),
  effects: r.effects.map(({ id, topic, payload }) => ({ id, topic, payload })) })))
/** A kernel row in the form `leanRows` gives. */
export const asLean = (r: Row) => ({ ...r, effects: r.effects.map(e => ({ id: e.id, topic: e.topic, payload: toHex(encode(e.payload)) })) })
/** Rows under their steps' names, so a difference says where it is. */
export const named = <T>(s: Scenario, rows: readonly T[]) => rows.map((row, i) => ({ step: `${s.name}: ${i} ${s.steps[i]?.name}`, ...row }))
