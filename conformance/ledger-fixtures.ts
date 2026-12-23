import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { expect } from 'vitest'
import {
  decodeAccountRecord, decodeTransitionIntent, decodeVersionedObject, encodeAccountRecord, encodeGrantRecord, encodeLedgerCbor, encodeResourceDescriptor, encodeSignedStatement,
  encodeSupplyRecord, encodeTransitionIntent, encodeVersionedObject, equalBytes, fromHex, isUnits, principalId, resourceId, sha256, toCbor, toHex, utf8,
  type ImportSource, type IntentBody, type ResourceDescriptor, type SignedStatement, type SignatureVerifier, type TransitionIntent, type VersionedObject, type Withdrawal,
} from '@chronolog-ledger/core'
import { encodeProgram, programRef, type Program } from '@chronolog-ledger/crl-ref'
import { buildIntent, NO_DATUM, signIntent, type IntentPlan, type LedgerRef, type Signer } from '@chronolog-ledger/kit'
import { inModule, Ledger, native, RUST_COMMANDS } from './rust-oracle.js'
import type { Carried } from './source-ledger.js'

/**
 * What the Lean parity suites share. A `Scenario` is what a ledger starts from and the facts that run on it, one after
 * another; a refused one leaves the state as it was. The model in Lean and the rules in Rust get the same bytes
 * (`leanRows`), and `rust-parity.test.ts` sends them to the program a replica runs.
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
export const fixtureVerify: SignatureVerifier = (pk, msg, sig) =>
  pk.length === 1952 && sig.length === 3309 && equalBytes(fixtureSign(pk, msg), sig)

export const fixtureSigner = (n: number): Signer => ({ publicKey: key(n), principalId: principalId(key(n)), sign: d => fixtureSign(key(n), d) })
export const [alice, bob, carol, dave] = [1, 2, 3, 4].map(fixtureSigner) as [Signer, Signer, Signer, Signer]
export const SIGNERS: readonly Signer[] = [alice, bob, carol, dave]
export const LEDGER: LedgerRef = { logId: fixed(1), domainId: 'escrow', authorityCutMs: 0n }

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

/** What a ledger starts from. */
export interface Start {
  programs?: readonly Program[]
  resources?: readonly ResourceDescriptor[]
  objects?: readonly VersionedObject[]
  accounts?: readonly Withdrawal[]
}
export type TableRow = readonly [table: string, key: Uint8Array, value: Uint8Array]
const cbor = encodeLedgerCbor
/** A row's key of two ids: an account's owner and resource, a resource and its unit, who used an import up and the import. */
export const pair = (a: Uint8Array, b: Uint8Array) => cat(a, b)
/** Its rows, as the rules would write them. Whether anybody may start a ledger so is another matter (`genesis.test.ts`). */
export function startRows({ programs = [], resources = [], objects = [], accounts = [] }: Start): TableRow[] {
  const supply = new Map(resources.map(d => [toHex(d.resourceId), 0n])), add = (id: Uint8Array, n: bigint) => { supply.set(toHex(id), (supply.get(toHex(id)) ?? 0n) + n) }
  const issuer = (id: Uint8Array) => resources.find(d => equalBytes(d.resourceId, id))!.issuerPrincipalId
  for (const a of accounts) add(a.resourceId, a.amount)
  for (const o of objects) for (const r of o.resources) add(r.resourceId, isUnits(r) ? BigInt(r.units.length) : r.amount)
  return [
    ...programs.map((p): TableRow => ['programs', programRef(p)[1], encodeProgram(p)]),
    ...resources.map((d): TableRow => ['definitions', d.resourceId, cbor(encodeResourceDescriptor(d))]),
    ...resources.map(({ resourceId }): TableRow => { const n = supply.get(toHex(resourceId))!; return ['supply', resourceId, cbor(encodeSupplyRecord({ resourceId, totalMinted: n, totalBurned: 0n, circulating: n }))] }),
    ...accounts.map((a): TableRow => ['accounts', pair(a.principalId, a.resourceId), cbor(encodeAccountRecord({ balance: a.amount }))]),
    ...objects.map((o): TableRow => ['objects', o.objectId, cbor(encodeVersionedObject(o))]),
    ...objects.flatMap((o): TableRow[] => {
      if (!o.capability) return []
      const { spec, limits } = o.capability, revoker = 'grantor' in spec ? spec.grantor : issuer(spec.resourceIds[0]!)
      return [['grants', o.objectId, cbor(encodeGrantRecord({ limits, lineage: [], revoker, revoked: false, used: 0n, period: 0n, usedInPeriod: 0n }))]]
    }),
    ...objects.flatMap(o => o.resources.flatMap(r => isUnits(r) ? r.units.map((u): TableRow => ['units', pair(r.resourceId, u), encode({ mintTxId: o.provenance.createdTxId })]) : [])),
  ]
}

/** What a ledger's rules say beside its state, and what its log's authority says, as far as a transition can tell. */
export interface Binding {
  cut: bigint
  revoked: readonly Uint8Array[]
  caps: readonly (readonly [Uint8Array, string])[]
  programs: 'open' | 'genesis'
  maxFuel: bigint
  sources: readonly ImportSource[]
}
const BINDING: Binding = { cut: 0n, revoked: [], caps: [], programs: 'genesis', maxFuel: 4_000_000n, sources: [] }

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
  /** The transition's canonical bytes. */
  intent: Uint8Array
  /** All that the fact brings but evidence. */
  transaction: Uint8Array
  evidence: readonly Uint8Array[]
  time: bigint
  factId: Uint8Array
  /** Chronolog's name of the request, from which come those of its effects. */
  request: Uint8Array
  binding: Binding
}
export interface Row { code: string; root: string; fuel: bigint; effects: readonly { id: string; slot: string; topic: string; payload: string }[] }

/** What a step brings beside evidence. */
export const bytesOf = (step: Step) => step.transaction.length

const cat = (...parts: readonly Uint8Array[]) => { const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0)); parts.reduce((at, p) => { out.set(p, at); return at + p.length }, 0); return out }
const list = (items: readonly Uint8Array[]) => cat(items.length < 24 ? Uint8Array.of(0x80 | items.length) : Uint8Array.of(0x99, items.length >> 8, items.length & 255), ...items)
/** A transaction of parts that need be none: what is written is what its author made of it. */
export const transactionOf = (intent: Uint8Array, keys: readonly Uint8Array[], statements: readonly Uint8Array[], imports: readonly Uint8Array[]) =>
  cat(Uint8Array.of(0xa4), encode('keys'), list(keys.map(k => encode(k))), encode('intent'), intent, encode('imports'), list(imports), encode('statements'), list(statements))

const sources = (all: readonly ImportSource[]) => all.map(x => [x.logId, x.domainId, x.committeeConfigHash])
const stepOf = ({ evidence, transaction, time, factId, request, binding: b }: Step) => [encode({ evidence, transaction }), time, factId, request, b.cut, b.revoked, b.caps.map(([p, role]) => [p, utf8(role)]),
  b.programs === 'open', b.maxFuel, sources(b.sources)]

export class Scenario {
  readonly steps: Step[] = []
  readonly binding: Binding
  /** What came of the last step. */
  last: Row | undefined
  now = 1000n
  private ledger: Ledger | undefined
  private readonly touched = new Map<string, Withdrawal>()

  /** `amended` replaces rows of what `genesis` makes, as no ledger of its own rules has them. */
  constructor(readonly name: string, readonly genesis: Start, binding: Partial<Binding> = {}, readonly amended: readonly TableRow[] = []) {
    this.binding = { ...BINDING, ...binding }
    for (const a of genesis.accounts ?? []) this.touch(a)
  }
  private touch(a: Withdrawal) { this.touched.set(toHex(a.principalId) + toHex(a.resourceId), a) }
  rows(): TableRow[] {
    const is = ([t, k]: TableRow, [u, l]: TableRow) => t === u && equalBytes(k, l)
    return [...startRows(this.genesis).filter(x => !this.amended.some(y => is(x, y))), ...this.amended]
  }
  /** The ledger with the steps so far; without them, what it starts from. */
  request(steps: readonly Step[] = this.steps): Uint8Array { return encode([LEDGER.logId, LEDGER.domainId, false, this.rows(), steps.map(stepOf)]) }
  /** The ledger after the steps so far. */
  private state(): Ledger {
    if (!this.ledger) {
      this.ledger = new Ledger(this.request([]))
      for (const step of this.steps) this.ledger.step(encode(stepOf(step)))
    }
    return this.ledger
  }
  row(table: string, key: Uint8Array): Uint8Array | null { return this.state().row(table, key) }
  /** Whether the state has just this version of the object. */
  has(o: VersionedObject): boolean {
    const row = this.row('objects', o.objectId)
    return !!row && decodeVersionedObject(row).version === o.version
  }
  /** Every account that is not empty, by its key. */
  accounts(): Withdrawal[] {
    return [...this.touched].sort(([a], [b]) => a < b ? -1 : 1).flatMap(([, a]) => {
      const row = this.row('accounts', pair(a.principalId, a.resourceId))
      return row ? [{ ...a, amount: decodeAccountRecord(row).balance }] : []
    })
  }
  /** The same ledger with the same past, to go another way from here. */
  branch(name: string): Scenario {
    const s = new Scenario(this.name + ', ' + name, this.genesis, this.binding, this.amended)
    s.steps.push(...this.steps)
    s.now = this.now
    for (const a of this.touched.values()) s.touch(a)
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
    const statements = (o.statements ?? plan.statements ?? []).map(s => s instanceof Uint8Array ? s : cbor(encodeSignedStatement(s)))
    return this.add(name, cbor(encodeTransitionIntent(this.signed(plan, o))), statements, expected, o)
  }
  /** Add a transition from its bytes. */
  add(name: string, intent: Uint8Array, statements: readonly Uint8Array[], expected: string | null, o: StepOptions = {}): VersionedObject[] {
    const time = o.time ?? this.now, id = this.name + ' ' + this.steps.length
    const step: Step = { name, expected, intent, evidence: o.evidence ?? [], time, factId: sha256(utf8(id)), request: sha256(utf8('request ' + id)), binding: { ...this.binding, ...o.binding },
      transaction: transactionOf(intent, o.keys ?? SIGNERS.map(s => s.publicKey), statements, (o.imports ?? []).map(x => x.bytes)) }
    const said = this.state().step(encode(stepOf(step))) as RustRow & { outputs: string[] }
    this.steps.push(step)
    this.last = rowOf(said)
    if (this.last.code !== 'accepted') {
      // Later steps name what this one was to create
      if (expected === 'accepted') throw new Error(`${this.name}: ${name}: ${this.last.code}`)
      return []
    }
    if (time >= this.now) this.now = time + 1n
    for (const p of decodeTransitionIntent(intent).body.proposedOutputs) if (p.identity.kind === 'account' && p.ownership.kind === 'ownedByPrincipal')
      for (const r of p.resources) if (!isUnits(r)) this.touch({ principalId: p.ownership.principalId, resourceId: r.resourceId, amount: r.amount })
    return said.outputs.map(o => decodeVersionedObject(fromHex(o)))
  }
}

// ---- Engines ----------------------------------------------------------------------------------

interface RustRow { code: string; stage: number; fuel: number; root: string; effects: { id: string; slot: string; topic: string; payload: string }[] }
const rowOf = ({ code, stage, fuel, root, effects }: RustRow): Row => ({ code: code === 'accepted' ? code : code + '@' + stage, root, fuel: BigInt(fuel), effects: effects.map(({ id, slot, topic, payload }) => ({ id, slot, topic, payload })) })
const rowsOf = (answers: readonly unknown[]) => (answers as RustRow[][]).map(rows => rows.map(rowOf))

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
/** Every step's outcome in Lean, for each scenario, which is also what the rules in Rust say. Effect payloads are their canonical bytes in hex. */
export const leanRows = (scenarios: readonly Scenario[]) => rowsOf(oracle(['run'], scenarios.map(s => s.request())))
/** The same of the rules in Rust alone, for what the model in Lean cannot tell. */
export const rustRows = (scenarios: readonly Scenario[]) => rowsOf(native('run', scenarios.map(s => s.request())).map(l => JSON.parse(l) as unknown))
/** A state with these rows: its root, and what shows each of these places in it. */
export function shown(rows: readonly TableRow[], keys: readonly (readonly [table: string, key: Uint8Array])[]): { root: Uint8Array; proofs: Uint8Array[] } {
  const { root, proofs } = inModule('prove', encode([rows, keys])) as { root: string; proofs: string[] }
  return { root: fromHex(root), proofs: proofs.map(fromHex) }
}
/** Rows under their steps' names, so a difference says where it is. */
export const named = <T>(s: Scenario, rows: readonly T[]) => rows.map((row, i) => ({ step: `${s.name}: ${i} ${s.steps[i]?.name}`, ...row }))
