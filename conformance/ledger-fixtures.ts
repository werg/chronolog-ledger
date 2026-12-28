import { deepStrictEqual } from 'node:assert'
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import {
  bookConfig, BookConfig, codec, decodeBalance, encodeLedgerCbor, equalBytes, fromHex, laidPlace, LaidRow, onceId, Payload, principalId, rowId, rulesConfig, sha256, SignedStatement, suppliedAsset, toCbor, toHex, toPathSteps, unitAsset, utf8, Word,
  type Deal, type Once, type Own, type RulesConfig, type ShownPart,
} from '@chronolog-ledger/core'
import {
  asset, begun, belowOf, bookAsked, contentOf, DAY_MS, drawUp, entryPayload, idOf, newContract, signDrawn,
  type AskBelow, type Asking, type AssetTerms, type Drawn, type IntentPlan, type LedgerId, type LedgerTerms, type Needs, type Party, type RowTo, type SignedEntry, type Signer, type Taking,
} from '@chronolog-ledger/kit'
import { program, startRows, testSigner, type Start } from '@chronolog-ledger/kit/testing'
import { balanceKey, BOOK_MODULE, bookRow, host, MODULE, needsOf, ProgramRow, rowKey, stateKey, topic, type Row as StateRow, type RowKey } from '@chronolog-ledger/ledger-program/world'
import { given, LEAN_COMMANDS, Ledger, rust } from './rust-oracle.js'

/**
 * What the Lean parity suites share. A `Scenario` is what a ledger starts from and the facts that run on it, one after
 * another; a refused one leaves the state as it was. The model in Lean and the rules in Rust get the same bytes
 * (`leanRows`), and `rust-parity.test.ts` sends them to the program a replica runs.
 */
export const repeated = (n: number, b: number) => new Uint8Array(n).fill(b)
export const fixed = (b: number) => repeated(32, b)
export const [alice, bob, carol, dave] = ['1', '2', '3', '4'].map(testSigner) as [Signer, Signer, Signer, Signer]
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
const personOf = (who: Somebody): Uint8Array => who instanceof Uint8Array ? who : who.principalId
const placed = (to: Somebody | RowTo): RowTo => 'principalId' in to ? to.principalId : to
/** Whose word it is, and whose account: a signer, or an account that is asked. */
const partyOf = (who: Somebody | Asking): Party => 'program' in who ? who : personOf(who)
const accountOf = (who: Somebody | Asking): Uint8Array => 'program' in who ? who.at : personOf(who)

export const coin = (issuer: Somebody, name: string, more: Partial<AssetTerms> = {}) => {
  const { definition, resourceId } = asset(LEDGER, personOf(issuer), { name, ...more })
  return { definition, resourceId, issuer: personOf(issuer) }
}
export const by = (...signers: Somebody[]) => ({ signers: signers.map(personOf) })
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
export const has = (who: Somebody, of: Of, amount: bigint) => ({ owner: personOf(who), resourceId: of.resourceId, amount })
export type Holding = ReturnType<typeof has>

// ---- Accounts with a program ------------------------------------------------------------------
/** The contract that says whatever its input is (`crates/obedient`), so that a scenario writes the answers itself. */
export const obedient = program('obedient')
export const YES: Word = { gives: [], keeps: [], wants: [], agrees: { kind: 'no' }, relies: [] }
/** Everything about its account has been decided, and it agrees to the whole deal. */
export const DECIDES = { agrees: { kind: 'deal' } } as const
/** What it writes in its own state, or drops. */
export type Keeps = readonly (readonly [key: Uint8Array, value: Uint8Array | null])[]
/** Its input: what it says, a no with its number, or nothing however long one waits (null); and what it keeps. */
export const answer = (a: Partial<Word> | { readonly no: number } | null, keeps: Keeps = []): Uint8Array =>
  encodeLedgerCbor({ tag: 'array', items: [a === null ? toCbor(null) : 'no' in a ? toCbor(a.no) : Word.write({ ...YES, ...a }), toCbor(keeps.map(([key, value]) => ({ key, value })))] })
let born = 0
/** An account of `program` that begins here, and says yes at its beginning. Each call gives another one. */
export const fresh = (program: Uint8Array = obedient.id) => newContract(program, answer({}), sha256(utf8('born ' + ++born)))
/** Asks an account that obeys: it lets go what the plan says on its word, and answers `yes` beside that. `null`: one that begins here. */
export const tell = (at: Uint8Array | null, yes: Partial<Word> = {}, { keeps = [], program = obedient.id, ...more }: Partial<Asking> & { readonly keeps?: Keeps } = {}): Asking =>
  ({ ...(at ? { at, program } : fresh(program)), input: deal => answer({ gives: deal.gives, wants: deal.wants, ...yes }, keeps), ...more })

/** Rows of another log, as Chronolog gives them to the program once it has checked them: `n` of them with `size` bytes each. */
export const shownRows = (n: number, size: number, from = 0): ShownPart => ({
  of: { kind: 'source', name: 'home' }, root: fixed(7), throughMs: 1_000n,
  rows: times(n, i => ({ path: toPathSteps(['tree', 'account/' + toHex(fixed(8)), 'state', Uint8Array.from([i, from])]), value: new Uint8Array(size).fill(i), taken: null })),
})

// ---- Scenarios --------------------------------------------------------------------------------
/** What a ledger's rules say beside its state, as far as an entry can tell. `bookMaxFuel` is the book's, and so one for the whole ledger. */
export interface Binding { readonly maxFuel: bigint; readonly bookMaxFuel: bigint; readonly bookFrom: bigint | null }
const BINDING: Binding = { maxFuel: 800_000n, bookMaxFuel: 800_000n, bookFrom: null }
/** Home of a ledger that others check, as the oracles have it. */
export const HOME = { logId: new Uint8Array(32), domainId: LEDGER.domainId, source: null }
export const configOf = (b: Binding, checkable = false): RulesConfig => rulesConfig({ book: BOOK_MODULE, ...b, home: checkable ? HOME : null })

type Mutable<T> = T extends Uint8Array ? T : T extends readonly (infer X)[] ? Mutable<X>[] : T extends object ? { -readonly [K in keyof T]: Mutable<T[K]> } : T
/** A deal that a test may change before it is signed. */
export type Draft = Mutable<Deal>
/** What this carries out at most once; by default something new for each step. */
export type Plan = Omit<IntentPlan, 'once'> & { readonly once?: Partial<Once> }

export interface StepOptions {
  /** The entry's author time; `Scenario.now` when absent. */
  time?: bigint
  /** The ledger's rules rebound for this entry only. */
  binding?: Partial<Omit<Binding, 'bookMaxFuel'>>
  /** Who wrote the entry; nobody that counts when absent. */
  author?: Uint8Array
  /** Statements the entry carries in place of those the plan names, also some that are none. */
  statements?: readonly (SignedStatement | Uint8Array)[]
  /** Checked rows of other logs Chronolog passes to this entry. */
  shown?: readonly ShownPart[]
  /** Change the deal, and the rules' part, before they are signed. */
  edit?: (deal: Draft, own: Mutable<Own>) => void
  /** Change what was signed. */
  tamper?: (entry: SignedEntry) => SignedEntry
  /** Change the payload. */
  wraps?: (payload: Payload) => Payload
  /** The entry says which money book it means and what that needs, as while another one is announced. */
  says?: boolean
}
export interface Step {
  name: string
  /** `accepted`, or `<code>@<stage>`. Null in a generated scenario. */
  expected: string | null
  payload: Uint8Array
  /** The programs that the entry declares. */
  content: readonly Uint8Array[]
  shown: readonly ShownPart[]
  time: bigint
  factId: Uint8Array
  author: Uint8Array | null
  binding: Binding
}
export interface Row { code: string; root: string; fuel: bigint }

const stepOf = ({ payload, author, time, factId, binding: { maxFuel, bookFrom }, shown }: Step) => [payload, author, time, factId, maxFuel, bookFrom, shown]
/** `input` with these statements in place of none, whatever they are. */
function carrying(input: Uint8Array, statements: readonly Uint8Array[]): Uint8Array {
  const hex = toHex(input), none = toHex(encode('statements')) + '80', at = hex.lastIndexOf(none)
  if (at < 0 || statements.length > 23) throw new TypeError('fixture: no place for statements')
  return fromHex(hex.slice(0, at + none.length - 2) + (0x80 | statements.length).toString(16) + statements.map(toHex).join('') + hex.slice(at + none.length))
}
/** What came of a plan: the accounts that began, in the order of the asks, and the row of each of the plan's takes that lays one. */
export interface Done { readonly begun: readonly Uint8Array[]; readonly rows: readonly Uint8Array[] }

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
  /** All that stands in it at first, also which program its book is and each of its accounts has. */
  rows(checkable = false): StateRow[] {
    const is = ([t, n, k]: StateRow, [u, m, l]: StateRow) => t === u && n === m && equalBytes(k, l)
    return [bookRow(configOf(this.binding, checkable)), ...startRows(this.genesis).filter(x => !this.amended.some(y => is(x, y))), ...this.amended]
  }
  /** The ledger with the steps so far; without them, what it starts from. `checkable`: whether others check its steps. */
  request(steps: readonly Step[] = this.steps, checkable = false): Uint8Array { return encode([LEDGER.logId, LEDGER.domainId, MODULE, checkable, this.rows(checkable), steps.map(stepOf)]) }
  /** The ledger after the steps so far. */
  private state(): Ledger {
    if (!this.ledger) {
      this.ledger = new Ledger(this.request([]))
      for (const step of this.steps) this.ledger.step(encode(stepOf(step)))
    }
    return this.ledger
  }
  row(at: RowKey): Uint8Array | null { return this.state().row(...at) }
  /** What stands in an account's state. */
  said(at: Uint8Array, key: Uint8Array): Uint8Array | null { return this.row(stateKey(at, key)) }
  /** Which program it has. */
  programOf(at: Uint8Array): Uint8Array | null { const row = this.row([topic('state', at), 'program', new Uint8Array()]); return row && ProgramRow.decode(row).program }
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
  private terms(author: Uint8Array | null = null): LedgerTerms {
    const { maxFuel, bookMaxFuel } = this.binding
    return { ...LEDGER, maxFuel, author, book: { program: BOOK_MODULE, config: BookConfig.encode(bookConfig({ maxFuel: bookMaxFuel })) } }
  }
  /** What a program says that it needs. For one that is none here, what most do. */
  private needs(below: AskBelow): Needs { return host.program!(toHex(below.program)) ? needsOf(LEDGER, below) : { fuel: 1_500, uses: [{ how: 'write', name: '' }], signers: [] } }
  /** The deal of a plan. Each is one of its own, unless the plan says of which it is another try. */
  drawn(plan: Plan, edit?: StepOptions['edit']): Drawn {
    const once = { id: onceId(null, sha256(utf8('once ' + this.name + ' ' + this.steps.length)).slice(4)), ...plan.once }
    const drawn = drawUp(this.terms(), { ...plan, once }, below => this.needs(below), alice.principalId)
    if (!edit) return drawn
    edit(drawn.deal as Draft, drawn.own as Mutable<Own>)
    // What contracts need follows from the deal as it is then, but how much they may take is what it says
    const needs = drawn.deal.asks.map(a => this.needs(belowOf(a)))
    return { ...drawn, needs: needs.map(({ uses, signers }) => ({ uses: [...uses], signers: [...signers] })) }
  }
  signed(plan: Plan, o: StepOptions = {}): SignedEntry {
    const entry = signDrawn(this.terms(o.author), this.drawn(plan, o.edit), SIGNERS)
    return o.tamper ? o.tamper(entry) : entry
  }
  payloadOf(entry: SignedEntry, { statements, wraps, says = false }: StepOptions = {}): Uint8Array {
    const asked = bookAsked(this.terms(), statements ? { ...entry, statements: [] } : entry)
    const book = statements ? { ...asked, input: carrying(asked.input, statements.map(x => x instanceof Uint8Array ? x : SignedStatement.encode(x))) } : asked
    const payload = entryPayload({ changing: says }, entry, book, this.needs(book))
    return wraps ? Payload.encode(wraps(Payload.decode(payload))) : payload
  }
  /** Add an entry and run it. Nothing began and nothing was laid when it is refused. */
  run(name: string, plan: Plan, expected: string | null = 'accepted', o: StepOptions = {}): Done {
    const entry = this.signed(plan, o)
    this.add(name, this.payloadOf(entry, o), expected, { shown: plan.shown ?? [], ...o }, contentOf(this.terms(), entry))
    if (this.last!.code !== 'accepted') return { begun: [], rows: [] }
    const { asks } = entry.deal, tx = idOf(entry), counts = new Map<number, number>()
    let signed = 0
    // Signers' takes keep their order, and each account's rows are counted by themselves
    const rows = (plan.takes ?? []).map(t => {
      if (t.by instanceof Uint8Array) return rowId(tx, signed++)
      const { at } = t.by, i = asks.findIndex(a => equalBytes(a.at, at)), j = counts.get(i) ?? 0
      if (t.laid) counts.set(i, j + 1)
      return rowId(tx, laidPlace(i, j))
    })
    for (const t of plan.takes ?? []) {
      if (t.laid || !(t.to instanceof Uint8Array) && 'supply' in t.to) continue
      const what = 'supply' in t.from ? suppliedAsset({ resourceId: t.from.supply, unit: t.from.unit ?? null }) : t.from.resourceId
      this.touch(accountOf(t.to), what)
    }
    return { begun: begun(entry), rows }
  }
  /** Add an entry from its bytes. */
  add(name: string, payload: Uint8Array, expected: string | null, o: StepOptions = {}, content: readonly Uint8Array[] = [BOOK_MODULE]): void {
    const time = o.time ?? this.now, factId = sha256(utf8(this.name + ' ' + this.steps.length))
    const step: Step = { name, expected, payload, content, shown: o.shown ?? [], time, factId, author: o.author ?? null, binding: { ...this.binding, ...o.binding } }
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
 * Run the Lean oracle; every line it prints is JSON. `requests` go to its standard input, a line for each. The ledger in Rust gets the same and must give the same
 * answer, but for a review, which is TypeScript's here. Lean gets whose signatures hold and what contracts said and wrote from Rust, and must ask for just the same.
 */
export function oracle(command: typeof LEAN_COMMANDS[number] | 'review', requests: readonly Uint8Array[]): unknown[] {
  const lean = execFileSync(ORACLE_BIN, [command], { encoding: 'utf8', maxBuffer: 256 << 20, input: requests.map(r => toHex(command === 'run' ? given(r) : r) + '\n').join('') }).trimEnd().split('\n')
  const answers = lean.map(l => JSON.parse(l) as unknown)
  if (command !== 'review') deepStrictEqual(requests.map(r => rust(command, r)), answers, 'Rust and Lean differ')
  return answers
}
/** Every step's outcome in Lean, for each scenario, which is also what the rules in Rust say. */
export const leanRows = (scenarios: readonly Scenario[]) => rowsOf(oracle('run', scenarios.map(s => s.request())))
/** The same of the rules in Rust alone. */
export const rustRows = (scenarios: readonly Scenario[]) => rowsOf(scenarios.map(s => rust('run', s.request())))
/** Rows under their steps' names, so a difference says where it is. */
export const named = <T>(s: Scenario, rows: readonly T[]) => rows.map((row, i) => ({ step: `${s.name}: ${i} ${s.steps[i]?.name}`, ...row }))
