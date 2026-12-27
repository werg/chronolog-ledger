import { deepStrictEqual } from 'node:assert'
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import {
  AdmissionPolicy, codec, decodeBalance, encodeLedgerCbor, equalBytes, fromHex, IntentBody, laidPlace, LaidRow, onceId, Payload, principalId, ProgramAnswer, rowId, sha256, SignedStatement, suppliedAsset, thingId, toCbor, toHex, toPathSteps, TransitionIntent, txId,
  unitAsset, utf8, u256ToBytes, type EntryPays, type Fees, type Once, type ShownEntryRow, type ShownPart, type SignatureVerifier,
} from '@chronolog-ledger/core'
import { asset, buildIntent, DAY_MS, signIntent, type Asking, type AssetTerms, type IntentPlan, type LedgerId, type Party, type RowTo, type Signer, type Taking } from '@chronolog-ledger/kit'
import { program, startRows, type Start } from '@chronolog-ledger/kit/testing'
import { balanceKey, rowKey, stateKey, type Row as StateRow, type RowKey } from '@chronolog-ledger/ledger-program/world'
import { inModule, Ledger, native, RUST_COMMANDS } from './rust-oracle.js'

/**
 * What the Lean parity suites share. A `Scenario` is what a ledger starts from and the facts that run on it, one after
 * another; a refused one leaves the state as it was, but for what it paid. The model in Lean and the rules in Rust get the same bytes
 * (`leanRows`), and `rust-parity.test.ts` sends them to the program a replica runs.
 */
export const repeated = (n: number, b: number) => new Uint8Array(n).fill(b)
export const fixed = (b: number) => repeated(32, b)
export const key = (b: number) => repeated(1952, b)

// TEST DOUBLE, not a signature. The Lean oracle has no ML-DSA-65, so both sides use this SHA-256
// relation to produce identical signed bytes. Use it only against the oracle; every other ledger
// test signs with real keys (`@chronolog-ledger/kit/testing` `testSigner`).
export function fixtureSign(by: Uint8Array, msg: Uint8Array): Uint8Array {
  const sig = new Uint8Array(3309)
  sig.set(sha256(Uint8Array.from([...by, ...msg])), 0)
  return sig
}
export const fixtureVerify: SignatureVerifier = (by, msg, sig) => sig.length === 3309 && equalBytes(fixtureSign(by, msg), sig)

export const fixtureSigner = (n: number): Signer => { const by = principalId(key(n)); return { publicKey: key(n), principalId: by, sign: d => fixtureSign(by, d) } }
export const [alice, bob, carol, dave] = [1, 2, 3, 4].map(fixtureSigner) as [Signer, Signer, Signer, Signer]
export const SIGNERS: readonly Signer[] = [alice, bob, carol, dave]
export const LEDGER: LedgerId = { logId: fixed(1), domainId: 'market' }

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
export const times = <T>(n: number, f: (i: number) => T): T[] => Array.from({ length: n }, (_, i) => f(i))
export type { Start }

// ---- What goes from whom to whom --------------------------------------------------------------
/** Something of which there is an amount: an asset, or a unit of a collection. */
export interface Of { readonly resourceId: Uint8Array }
/** An asset with whose word makes more of it. */
export interface Coin extends Of { readonly issuer: Uint8Array }
type Somebody = Uint8Array | Pick<Signer, 'principalId'>
const idOf = (who: Somebody): Uint8Array => who instanceof Uint8Array ? who : who.principalId
const placed = (to: Somebody | RowTo): RowTo => 'principalId' in to ? to.principalId : to
/** Whose word it is, and whose account: a signer, or a thing that is asked. */
const partyOf = (who: Somebody | Asking): Party => 'program' in who ? who : idOf(who)
const accountOf = (who: Somebody | Asking): Uint8Array => 'program' in who ? who.thing! : idOf(who)

export const coin = (issuer: Somebody, name: string, more: Partial<AssetTerms> = {}) => {
  const { definition, resourceId } = asset(LEDGER, idOf(issuer), { name, ...more })
  return { definition, resourceId, issuer: idOf(issuer) }
}
export const by = (...signers: Somebody[]) => ({ signers: signers.map(idOf) })
export const give = (from: Somebody | Asking, of: Of, amount: bigint, to: Somebody | RowTo, more: Partial<Taking> = {}): Taking =>
  ({ from: { owner: accountOf(from), resourceId: of.resourceId }, amount, to: placed(to), by: partyOf(from), ...more })
export const make = (of: Coin, amount: bigint, to: Somebody | RowTo, more: Partial<Taking> = {}): Taking =>
  ({ from: { supply: of.resourceId }, amount, to: placed(to), by: of.issuer, ...more })
export const destroy = (from: Somebody | Asking, of: Of, amount: bigint, more: Partial<Taking> = {}): Taking => give(from, of, amount, { supply: of.resourceId }, more)
export const unitId = (n: number) => sha256(utf8('unit ' + n))
export const unit = (of: Of, n: number): Of => ({ resourceId: unitAsset(of.resourceId, unitId(n)) })
const supplied = (of: Of, n: number) => ({ supply: of.resourceId, unit: unitId(n) })
export const makeUnit = (of: Coin, n: number, to: Somebody | RowTo, more: Partial<Taking> = {}): Taking => ({ from: supplied(of, n), amount: 1n, to: placed(to), by: of.issuer, ...more })
export const destroyUnit = (from: Somebody | Asking, of: Of, n: number, more: Partial<Taking> = {}): Taking => give(from, unit(of, n), 1n, supplied(of, n), more)
/** What somebody has to start with. */
export const has = (who: Somebody, of: Of, amount: bigint) => ({ owner: idOf(who), resourceId: of.resourceId, amount })
export type Holding = ReturnType<typeof has>

// ---- Things -----------------------------------------------------------------------------------
/** The program that answers whatever its input is (`crates/obedient`), so that a scenario writes the answers itself. */
export const obedient = program('obedient')
export type Yes = codec.Of<typeof ProgramAnswer> & { kind: 'yes' }
export const YES: Yes = { kind: 'yes', once: false, over: false, state: [], takes: [], wants: [], becomes: null, laws: null }
export const answer = (a: Partial<Yes> | { readonly no: number }): Uint8Array => ProgramAnswer.encode('no' in a ? { kind: 'no', number: a.no } : { ...YES, ...a })
/** Asks a thing that obeys: it lets go what the plan says on its word, and answers `yes` beside that. */
export const tell = (thing: Uint8Array | null, yes: Partial<Yes> = {}, more: Partial<Asking> = {}): Asking =>
  ({ thing, program: obedient.id, input: deal => answer({ takes: deal.gives, wants: deal.wants, ...yes }), ...more })

/** Rows of another log, as Chronolog gives them to the program once it has checked them: `n` of them with `size` bytes each. */
export const shownRows = (n: number, size: number, from = 0): ShownPart => ({
  of: { kind: 'source', name: 'home' }, root: fixed(7), throughMs: 1_000n,
  rows: times(n, i => ({ path: toPathSteps(['tree', 'account/' + toHex(fixed(8)), Uint8Array.from([4, i, from])]), value: new Uint8Array(size).fill(i), taken: null })),
})

// ---- Scenarios --------------------------------------------------------------------------------
/** What a ledger's rules say beside its state, as far as a transition can tell. */
export interface Binding { readonly programs: 'open' | 'genesis'; readonly maxFuel: bigint; readonly admission?: AdmissionPolicy | null; readonly fees?: Fees | null }
const BINDING: Binding = { programs: 'genesis', maxFuel: 4_000_000n, admission: null }

type Mutable<T> = T extends Uint8Array ? T : T extends readonly (infer X)[] ? Mutable<X>[] : T extends object ? { -readonly [K in keyof T]: Mutable<T[K]> } : T
/** A body that a test may change before it is signed. */
export type Draft = Mutable<IntentBody>
/** What this carries out at most once; by default something new for each step. */
export type Plan = Omit<IntentPlan, 'once'> & { readonly once?: Partial<Once> }

export interface StepOptions {
  /** The fact's author time; `Scenario.now` when absent. */
  time?: bigint
  /** The ledger rebound for this transition only. */
  binding?: Partial<Binding>
  /** Who signed the entry; nobody that counts when absent. */
  author?: Uint8Array
  /** Statements the fact carries in place of those the plan names. */
  statements?: readonly (SignedStatement | Uint8Array)[]
  /** Checked rows of other logs Chronolog passes to this fact. */
  shown?: readonly ShownPart[]
  /** What is to show the findings among the statements. */
  evidence?: readonly Uint8Array[]
  /** How the entry pays, which can have a signature on just this transaction, and what the log's own list of members says beside it. */
  pays?: EntryPays | ((body: IntentBody) => EntryPays)
  right?: Right
  /** Change the body before it is signed. */
  edit?: (body: Draft) => void
  /** Change the signed transition. */
  tamper?: (intent: TransitionIntent) => TransitionIntent
}
/** Rows of the log's list of members, as Chronolog gives them to the program once it has checked them, and until when they are known to be so. */
export type Right = readonly [throughMs: bigint, rows: readonly ShownEntryRow[]]
export interface Step {
  name: string
  /** `accepted`, or `<code>@<stage>`; stage 0 is a transition that does not decode. Null in a generated scenario. */
  expected: string | null
  /** The transition's canonical bytes. */
  intent: Uint8Array
  /** All that the fact brings but evidence. */
  transaction: Uint8Array
  evidence: readonly Uint8Array[]
  shown: readonly ShownPart[]
  pays: EntryPays | null
  right: Right | null
  time: bigint
  factId: Uint8Array
  author: Uint8Array | null
  binding: Binding
}
export interface Row { code: string; root: string; fuel: bigint }

/** What a step brings beside evidence. */
export const bytesOf = (step: Step) => step.transaction.length

const cat = (...parts: readonly Uint8Array[]) => { const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0)); parts.reduce((at, p) => { out.set(p, at); return at + p.length }, 0); return out }
const listOf = (items: readonly Uint8Array[]) => cat(items.length < 24 ? Uint8Array.of(0x80 | items.length) : Uint8Array.of(0x99, items.length >> 8, items.length & 255), ...items)
/** A transaction of parts that need be none: what is written is what its author made of it. */
export const transactionOf = (intent: Uint8Array, statements: readonly Uint8Array[]) =>
  cat(Uint8Array.of(0xa2), encode('intent'), intent, encode('statements'), listOf(statements))
const written = <T extends object>(all: readonly (T | Uint8Array)[], of: codec.Codec<T>) => all.map(x => x instanceof Uint8Array ? x : of.encode(x))

const stepOf = ({ evidence, transaction, time, factId, author, binding: b, shown, pays, right }: Step) => [
  Payload.encode({ pays, evidence, transaction }), time, factId, author, b.programs === 'open', b.maxFuel, shown,
  ...(b.fees || pays || right ? [b.admission ?? null, b.fees ? { ...b.fees, price: u256ToBytes(b.fees.price) } : null, right] : b.admission ? [b.admission] : []),
]
/** What came of a plan: the things that began, by the places of the asks, and the row of each of the plan's takes that lays one. */
export interface Done { readonly things: readonly Uint8Array[]; readonly rows: readonly Uint8Array[] }

export class Scenario {
  readonly steps: Step[] = []
  readonly binding: Binding
  /** What came of the last step. */
  last: Row | undefined
  now = 1000n
  private ledger: Ledger | undefined
  private readonly touched = new Map<string, Holding>()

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
  /** The ledger with the steps so far; without them, what it starts from. `checkable`: whether others check its steps. */
  request(steps: readonly Step[] = this.steps, checkable = false): Uint8Array { return encode([LEDGER.logId, LEDGER.domainId, checkable, this.rows(), steps.map(stepOf)]) }
  /** The ledger after the steps so far. */
  private state(): Ledger {
    if (!this.ledger) {
      this.ledger = new Ledger(this.request([]))
      for (const step of this.steps) this.ledger.step(encode(stepOf(step)))
    }
    return this.ledger
  }
  row(at: RowKey): Uint8Array | null { return this.state().row(...at) }
  /** What stands in a thing's state; under no key, which program it has. */
  said(thing: Uint8Array, key: Uint8Array = new Uint8Array()): Uint8Array | null { return this.row(stateKey(thing, key)) }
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
    return s
  }
  /** The body of a plan. Each is one of its own, unless the plan says of which it is another try. */
  body(plan: Plan, edit?: StepOptions['edit']): IntentBody {
    const body = buildIntent(LEDGER, { ...plan, once: { id: onceId(null, sha256(utf8('once ' + this.name + ' ' + this.steps.length)).slice(4)), ...plan.once } }, alice.principalId)
    edit?.(body as Draft)
    return body
  }
  signed(plan: Plan, o: StepOptions = {}): TransitionIntent {
    const intent = signIntent(this.body(plan, o.edit), SIGNERS, o.author)
    return o.tamper ? o.tamper(intent) : intent
  }
  /** Add a transition and run it. Nothing began and nothing was laid when it is refused. */
  run(name: string, plan: Plan, expected: string | null = 'accepted', o: StepOptions = {}): Done {
    const intent = this.signed(plan, o)
    this.add(name, TransitionIntent.encode(intent), expected, { statements: plan.statements ?? [], shown: plan.shown ?? [], ...o, ...(typeof o.pays === 'function' && { pays: o.pays(intent.body) }) })
    if (this.last!.code !== 'accepted') return { things: [], rows: [] }
    const { body } = intent, tx = txId(body), things = body.asks.flatMap((a, i) => a.thing ? [] : [thingId(tx, i)]), counts = new Map<number, number>()
    let signed = 0
    // Signers' takes keep their order, and each thing's rows are counted by themselves
    const rows = (plan.takes ?? []).map(t => {
      if (t.by instanceof Uint8Array) return rowId(tx, signed++)
      const { thing } = t.by, i = body.asks.findIndex(a => a.thing && thing ? equalBytes(a.thing, thing) : a.thing === thing), j = counts.get(i) ?? 0
      if (t.laid) counts.set(i, j + 1)
      return rowId(tx, laidPlace(i, j))
    })
    for (const t of plan.takes ?? []) {
      if (t.laid || !(t.to instanceof Uint8Array) && 'supply' in t.to) continue
      const what = 'supply' in t.from ? suppliedAsset({ resourceId: t.from.supply, unit: t.from.unit ?? null }) : t.from.resourceId
      for (const to of t.to instanceof Uint8Array ? [t.to] : things) this.touch(to, what)
    }
    return { things, rows }
  }
  /** Add a transition from its bytes. */
  add(name: string, intent: Uint8Array, expected: string | null, o: StepOptions = {}): void {
    if (typeof o.pays === 'function') throw new Error('these bytes have no body to sign for')
    const time = o.time ?? this.now, id = this.name + ' ' + this.steps.length
    const step: Step = { name, expected, intent, evidence: o.evidence ?? [], shown: o.shown ?? [], pays: o.pays ?? null, right: o.right ?? null, time, factId: sha256(utf8(id)), author: o.author ?? null, binding: { ...this.binding, ...o.binding },
      transaction: transactionOf(intent, written(o.statements ?? [], SignedStatement)) }
    this.last = rowOf(this.state().step(encode(stepOf(step))) as RustRow)
    this.steps.push(step)
    if (this.last.code === 'accepted') { if (time >= this.now) this.now = time + 1n; return }
    // Later steps name what this one was to create
    if (expected === 'accepted') throw new Error(`${this.name}: ${name}: ${this.last.code}`)
  }
  lying(id: Uint8Array): LaidRow | null {
    const row = this.row(rowKey(id))
    return row && LaidRow.decode(row)
  }
  /** Goes on at the start of a day. */
  on(day: number): this { this.now = BigInt(day) * DAY_MS; return this }
}

// ---- Engines ----------------------------------------------------------------------------------

interface RustRow { code: string; stage: number; fuel: number; root: string }
const rowOf = ({ code, stage, fuel, root }: RustRow): Row => ({ code: code === 'accepted' ? code : code + '@' + stage, root, fuel: BigInt(fuel) })
export const rowsOf = (answers: readonly unknown[]) => (answers as RustRow[][]).map(rows => rows.map(rowOf))

export const ORACLE_BIN = fileURLToPath(new URL('../formal/lean/.lake/build/bin/ledger-oracle', import.meta.url))
/**
 * Run the Lean oracle; every line it prints is JSON. `lines` go to its standard input. The rules in Rust get
 * the same lines wherever they answer the command, and must give the same text. Lean gets what programs said and which findings hold from Rust, and
 * must ask for just the same.
 */
export function oracle(args: readonly string[], lines: readonly Uint8Array[] = []): unknown[] {
  const lean = execFileSync(ORACLE_BIN, args, { encoding: 'utf8', maxBuffer: 256 << 20, input: (args[0] === 'run' ? native('given', lines) : lines.map(toHex)).map(l => l + '\n').join('') }).trimEnd().split('\n')
  const command = RUST_COMMANDS.find(c => c === args[0]), answers = lean.map(l => JSON.parse(l) as unknown)
  if (command) deepStrictEqual(native(command, lines).map(l => JSON.parse(l) as unknown), answers, 'Rust and Lean differ')
  return answers
}
/** Every step's outcome in Lean, for each scenario, which is also what the rules in Rust say. */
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
