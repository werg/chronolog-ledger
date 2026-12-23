import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { expect } from 'vitest'
import {
  decodeBalance, decodeLaidRow, decodeTransitionIntent, decodeVersionedObject, described, encodeLedgerCbor, encodeSignedStatement, encodeTransitionIntent, equalBytes, fromHex, heldRef, onceId, principalId, rowId, sha256, suppliedAsset, toCbor, toHex, txId,
  unitAsset, utf8, type ImportSource, type IntentBody, type LaidRow, type ResourceDescriptor, type SignedStatement, type SignatureVerifier, type TransitionIntent, type VersionedObject,
} from '@chronolog-ledger/core'
import { accountOf, buildIntent, DAY_MS, NO_DATUM, signIntent, type IntentPlan, type LedgerRef, type RowTo, type Signer, type Sum, type Taking } from '@chronolog-ledger/kit'
import { startRows, type Start } from '@chronolog-ledger/kit/testing'
import { balanceKey, objectKey, rowKey, type Row as StateRow, type RowKey } from '@chronolog-ledger/ledger-program/world'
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
  return described({ kind: 'fungible', originLogId: LEDGER.logId,
    originDomainId: LEDGER.domainId, issuerPrincipalId: issuer.principalId, salt: sha256(utf8(name)), displayDecimals: 0, mintedBy: 'issuer',
    program: null, maxSupply: null, metadataDigest: sha256(utf8(name)), ...more })
}
export const genesisObject = (name: string, more: Partial<VersionedObject> & Pick<VersionedObject, 'ownership'>): VersionedObject => ({
  objectId: sha256(utf8('object ' + name)), version: 0n, datum: NO_DATUM, capability: null, ...more })

export type { Start }
const cbor = encodeLedgerCbor

// ---- What goes from whom to whom --------------------------------------------------------------
/** Something of which there is an amount: an asset, or a unit of a collection. */
export type Asset = Pick<Sum, 'resourceId'>
type Somebody = Pick<Signer, 'principalId'>
const placed = (to: Somebody | RowTo): RowTo => 'principalId' in to ? to.principalId : to
export const by = (...signers: Somebody[]) => ({ signers: signers.map(s => s.principalId).sort(bySort) })
export const give = (from: Somebody | Uint8Array, of: Asset, amount: bigint, to: Somebody | RowTo, more: Partial<Taking> = {}): Taking =>
  ({ from: { owner: 'principalId' in from ? from.principalId : from, resourceId: of.resourceId }, amount, to: placed(to), ...more })
export const make = (of: Asset, amount: bigint, to: Somebody | RowTo, more: Partial<Taking> = {}): Taking => ({ from: { supply: of.resourceId }, amount, to: placed(to), ...more })
export const destroy = (from: Somebody | Uint8Array, of: Asset, amount: bigint, more: Partial<Taking> = {}): Taking => give(from, of, amount, { supply: of.resourceId }, more)
export const unitId = (n: number) => sha256(utf8('unit ' + n))
export const unit = (of: Asset, n: number): Asset => ({ resourceId: unitAsset(of.resourceId, unitId(n)) })
const supplied = (of: Asset, n: number) => ({ supply: of.resourceId, unit: unitId(n) })
export const makeUnit = (of: Asset, n: number, to: Somebody | RowTo, more: Partial<Taking> = {}): Taking => ({ from: supplied(of, n), amount: 1n, to: placed(to), ...more })
export const destroyUnit = (from: Somebody | Uint8Array, of: Asset, n: number, more: Partial<Taking> = {}): Taking => give(from, unit(of, n), 1n, supplied(of, n), more)
/** What somebody has to start with. */
export const has = (who: Somebody | Uint8Array, of: Asset, amount: bigint) => ({ owner: 'principalId' in who ? who.principalId : who, resourceId: of.resourceId, amount })
export type Holding = ReturnType<typeof has>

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
  /** The key that signed the entry; nobody's that counts when absent. */
  author?: Uint8Array
  /** Statements the fact carries in place of those the plan names. */
  statements?: readonly (SignedStatement | Uint8Array)[]
  /** The imports the fact carries. */
  imports?: readonly Carried[]
  /** What is to show the findings among the statements. */
  evidence?: readonly Uint8Array[]
  /** Do not read here what it makes: Chronolog's codec for TypeScript refuses a text that begins with a byte order mark until 0.4.0. */
  unread?: boolean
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
  author: Uint8Array | null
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
const stepOf = ({ evidence, transaction, time, factId, request, author, binding: b }: Step) => [encode({ evidence, transaction }), time, factId, request, author, b.cut, b.revoked, b.caps.map(([p, role]) => [p, utf8(role)]),
  b.programs === 'open', b.maxFuel, sources(b.sources)]

export class Scenario {
  readonly steps: Step[] = []
  readonly binding: Binding
  /** What came of the last step, and the objects that the last one that was accepted made. */
  last: Row | undefined
  outputs: VersionedObject[] = []
  now = 1000n
  private ledger: Ledger | undefined
  private readonly touched = new Map<string, Holding>()
  /** Of what each row is that was laid. */
  private readonly rowsOf = new Map<string, Uint8Array>()

  /** `amended` replaces rows of what `genesis` makes, as no ledger of its own rules has them. */
  constructor(readonly name: string, readonly genesis: Start, binding: Partial<Binding> = {}, readonly amended: readonly StateRow[] = []) {
    this.binding = { ...BINDING, ...binding }
    for (const { owner, resourceId, unit = null } of genesis.accounts ?? []) this.touch(owner, suppliedAsset({ resourceId, unit }))
  }
  private touch(owner: Uint8Array, resourceId: Uint8Array) { this.touched.set(toHex(owner) + toHex(resourceId), { owner, resourceId, amount: 0n }) }
  rows(): StateRow[] {
    const is = ([t, n, k]: StateRow, [u, m, l]: StateRow) => t === u && n === m && equalBytes(k, l)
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
  row(at: RowKey): Uint8Array | null { return this.state().row(...at) }
  /** Whether the state has just this version of the object. */
  has(o: VersionedObject): boolean {
    const row = this.row(objectKey(heldRef(o)))
    return !!row && decodeVersionedObject(row).version === o.version
  }
  /** Every account that is not empty, by its key. */
  accounts(): Holding[] {
    return [...this.touched].sort(([a], [b]) => a < b ? -1 : 1).flatMap(([, a]) => {
      const row = this.row(balanceKey(a.owner, a.resourceId))
      return row ? [{ ...a, amount: decodeBalance(row) }] : []
    })
  }
  /** The same ledger with the same past, to go another way from here. */
  branch(name: string): this {
    const s = new (this.constructor as new (...of: ConstructorParameters<typeof Scenario>) => this)(this.name + ', ' + name, this.genesis, this.binding, this.amended)
    s.steps.push(...this.steps)
    s.now = this.now
    for (const a of this.touched.values()) s.touch(a.owner, a.resourceId)
    for (const [id, of] of this.rowsOf) s.rowsOf.set(id, of)
    return s
  }
  signed(plan: IntentPlan, o: StepOptions = {}): TransitionIntent {
    // Each is one of its own, unless the plan says of which it is another try. Where nobody signs, a contract that is consumed answers for it
    const id = onceId(null, sha256(utf8('once ' + this.name + ' ' + this.steps.length)).slice(4)), first = plan.inputs?.[0]?.object
    const at = plan.signers[0] ?? (first ? accountOf(first) : fixed(1))
    const body = buildIntent(LEDGER, { ...plan, once: { id, at, ...plan.once } })
    o.edit?.(body)
    const intent = signIntent(body, SIGNERS, o.author && principalId(o.author))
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
    const step: Step = { name, expected, intent, evidence: o.evidence ?? [], time, factId: sha256(utf8(id)), request: sha256(utf8('request ' + id)), author: o.author ?? null, binding: { ...this.binding, ...o.binding },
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
    if (o.unread) return []
    const { body } = decodeTransitionIntent(intent), outputs = said.outputs.map(o => decodeVersionedObject(fromHex(o)))
    for (const [i, t] of body.takes.entries()) {
      const from = body.rows[t.row]!, what = from.kind === 'supply' ? suppliedAsset(from) : from.kind === 'row' ? this.rowsOf.get(toHex(from.rowId))! : from.resourceId
      if (t.laid) this.rowsOf.set(toHex(rowId(txId(body), i)), what)
      else if (t.to.kind !== 'supply') this.touch(t.to.kind === 'one' ? t.to.principalId : accountOf(outputs[t.to.index]!), what)
    }
    return this.outputs = outputs
  }
  /** Runs it, and gives the ids of the rows that its takes lay, by the take's place. */
  lay(name: string, plan: IntentPlan, expected: string | null = 'accepted', edit?: (body: IntentBody) => void): Uint8Array[] {
    let body: IntentBody | undefined
    this.run(name, plan, expected, { edit: b => { edit?.(b); body = b } })
    return this.last!.code === 'accepted' ? body!.takes.map((_, i) => rowId(txId(body!), i)) : []
  }
  lying(id: Uint8Array): LaidRow | null {
    const row = this.row(rowKey(id))
    return row && decodeLaidRow(row)
  }
  /** Goes on at the start of a day. */
  on(day: number): this { this.now = BigInt(day) * DAY_MS; return this }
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
export function shown(rows: readonly StateRow[], keys: readonly RowKey[]): { root: Uint8Array; proofs: Uint8Array[] } {
  const { root, proofs } = inModule('prove', encode([rows, keys])) as { root: string; proofs: string[] }
  return { root: fromHex(root), proofs: proofs.map(fromHex) }
}
/** Rows under their steps' names, so a difference says where it is. */
export const named = <T>(s: Scenario, rows: readonly T[]) => rows.map((row, i) => ({ step: `${s.name}: ${i} ${s.steps[i]?.name}`, ...row }))
