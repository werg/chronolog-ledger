import { readFileSync } from 'node:fs'
import {
  asRecord, balanceKey, decodeBalance, decodeLedgerCbor, encodeLedgerCbor, encodeQuestions, decodeAnswers, equalBytes, expectTag, fromHex, LaidRow, LedgerConfig, LedgerRules, markKey, MAX_CBOR_BYTES, Payload, rowKey, rulesHash, ShownEntry, ShownPart, StepInput,
  stateKey, stepInputHash, stepPath, stepsRoot, SupplyRecord, toCbor, toHex, topic, Transaction, transactionHash, Keys,
  type Above, type Bytes32, type CborVal, type Claim, type Evidence, type Finding, type Question, type RowKey, type SignatureVerifier, type StepLeaf,
} from '@chronolog-ledger/core'
import { buildModule } from './rust.js'
import { put, taken, type Exports } from './wasm.js'

/**
 * Ledgers in memory for suites and demos: the program that replicas run, called as they call it (`crates/ledger/oracle/src/world.rs`).
 * Its states never change, so a test can go back to one, or try several things from it. Node only.
 */
const instance: { exports?: Exports } = {}
/** Whose signatures ledgers here can check, as a log has the keys of its people. */
export const known = new Keys()
let verify: SignatureVerifier = known.verify
/** How signatures are checked from now on: for tests that take one for good without its key. */
export const verifyBy = (how: SignatureVerifier): void => { verify = how }
/** Whether this is somebody's signature, as ledgers here check it now. */
export const verifies: SignatureVerifier = (by, message, signature) => verify(by, message, signature)
/** The same while `f` runs. */
export function verifying<T>(how: SignatureVerifier, f: () => T): T {
  const before = verify
  verify = how
  try { return f() } finally { verify = before }
}
function open(): Exports {
  if (instance.exports) return instance.exports
  const path = buildModule('rules', 'ledger-worlds')
  const at = (from: number, n: number) => new Uint8Array(e.memory.buffer, from >>> 0, n).slice()
  const e = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(path)), { host: {
    failed: (why: number, n: number) => { throw new Error('ledger-oracle: ' + new TextDecoder().decode(at(why, n))) },
    verify: (by: number, n: number, message: number, k: number, signature: number, m: number) => Number(verify(at(by, n), at(message, k), at(signature, m))) } }).exports as unknown as Exports
  e.world!()
  return instance.exports = e
}
/** The one module that suites ask, for every ledger they have. */
export const oracle = open
type Fields = Record<string, CborVal>
function ask(kind: string, state: number, more: object = {}): Fields {
  const e = open()
  put(e, encodeLedgerCbor(toCbor({ kind, state, ...more })))
  const answer = taken(e, e.ask!(0))
  if (!answer.length) throw new TypeError('world: ' + kind)
  return asRecord(decodeLedgerCbor(answer, MAX_CBOR_BYTES))
}
const raw = (v: CborVal | undefined) => expectTag(v!, 'bytes').value, text = (v: CborVal | undefined) => expectTag(v!, 'text').value

/** The program by the hash that rules name it with here. Any other is one nobody has. */
export const MODULE = new Uint8Array(32).fill(7)
export { balanceKey, markKey, rowKey, stateKey, topic }
export type { RowKey }
export type Row = readonly [...RowKey, row: Uint8Array]

/** A person in a log, as its list `seats` has them, and what one of their devices shows of it: that it is theirs, and that they are in a cohort until some minute. */
export interface Person { readonly seat: number; readonly devices: readonly Uint8Array[]; readonly cohort: number; readonly until: number; readonly device: Uint8Array }
export function seatOf(person: Person): { readonly record: Uint8Array; readonly slots: Uint8Array } {
  const { record, slots } = ask('seat', 0, { fact: MODULE, ...person })
  return { record: raw(record), slots: raw(slots) }
}

/** One state of a ledger. */
export class LedgerState {
  private constructor(private readonly at: number, readonly root: Bytes32) {}
  private static of({ state, root }: Fields): LedgerState { return new LedgerState(Number(expectTag(state!, 'uint').value), raw(root)) }
  /** The state with these rows, whether or not any transaction leads there. */
  static from(rows: readonly Row[]): LedgerState { return LedgerState.changed(0, rows) }
  private static changed(at: number, rows: readonly (readonly [...RowKey, Uint8Array | null])[]): LedgerState {
    return LedgerState.of(ask('set', at, { rows: rows.map(([topic, table, key, row]) => [[topic, table, key], row]) }))
  }
  /** Another one with rows as somebody says, null for one that is gone. */
  with(...rows: (readonly [...RowKey, Uint8Array | null])[]): LedgerState { return LedgerState.changed(this.at, rows) }
  private all: readonly Row[] | undefined
  /** Every row but the marks that go after their time. */
  get rows(): readonly Row[] {
    return this.all ??= expectTag(ask('rows', this.at).rows!, 'array').items.map(asRecord).map((r): Row => [text(r.topic), text(r.table), raw(r.key), raw(r.row)])
  }
  row([topic, table, key]: RowKey): Uint8Array | null {
    const { row } = ask('row', this.at, { key: [topic, table, key] })
    return row ? raw(row) : null
  }
  private table<T>(name: string, key: (topic: string, key: Uint8Array) => string, read: (row: Uint8Array) => T): ReadonlyMap<string, T> {
    return new Map(this.rows.filter(([, table]) => table === name).map(([topic, , k, row]) => [key(topic.slice(topic.indexOf('/') + 1), k), read(row)]))
  }
  /** By owner and asset, in hex. */
  get balances(): ReadonlyMap<string, bigint> { return this.held ??= this.table('balances', (who, asset) => who + toHex(asset), decodeBalance) }
  private held: ReadonlyMap<string, bigint> | undefined
  get supply(): ReadonlyMap<string, SupplyRecord> { return this.table('supply', asset => asset, row => SupplyRecord.decode(row)) }
  get programs(): ReadonlyMap<string, Uint8Array> { return this.table('programs', id => id, bytes => bytes) }
  /** What stands in a thing's state. */
  said(thing: Uint8Array, key: Uint8Array): Uint8Array | null { return this.row(stateKey(thing, key)) }
  balance(who: Uint8Array, asset: Uint8Array): bigint {
    const row = this.row(balanceKey(who, asset))
    return row ? decodeBalance(row) : 0n
  }
  /** What was laid under terms and lies there still. */
  lying(id: Uint8Array): LaidRow | null {
    const row = this.row(rowKey(id))
    return row && LaidRow.decode(row)
  }
  /** What the program answers about it (`questions.ts`), asked anew for each topic it says is lacking, as any replica does. */
  ask<const Q extends readonly Question[]>(rules: LedgerRules, questions: Q) {
    return decodeAnswers(questions, raw(ask('ask', this.at, { log: rules.logId, domain: rules.domainId, config: rules.config, questions: encodeQuestions(questions) }).answers))
  }
  /** What shows a row to those who know only the root, or that nothing is there. */
  prove([topic, table, key]: RowKey): Uint8Array { return raw(ask('prove', this.at, { key: [topic, table, key] }).proof) }
  /** Lets it go, for whoever tries things by the thousand. No other state may have been made from it. */
  drop(): void { ask('drop', this.at) }

  /** One transaction more. `shows`: with what a member keeps of it for others. */
  run(rules: LedgerRules, { transaction, author, shown, ...fact }: Entered, evidence: readonly Uint8Array[] = [], shows = false): Outcome {
    const payload = Payload.encode({ pays: null, transaction, evidence })
    const r = ask('run', this.at, { log: rules.logId, domain: rules.domainId, config: rules.config, ...fact, payload, shows, ...author && { author }, ...shown?.length && { shown: shown.map(s => ShownPart.encode(s)) } })
    const code = text(r.code), ok = code === 'accepted', state = ok ? LedgerState.of(asRecord(r.after!)) : this
    return { ok, code, stage: text(r.stage), fuel: expectTag(r.fuel!, 'uint').value, state, shown: shows ? { above: readAbove(r.above!), witness: raw(r.witness) } : null }
  }
}
/** A transaction with what its program is told of the entry: its id, who signed it, if somebody did, what Chronolog showed it, and the time that counts. */
export interface Entered { readonly transaction: Uint8Array; readonly id: Bytes32; readonly atMs: bigint; readonly author?: Uint8Array | undefined; readonly shown?: readonly ShownPart[] | undefined }
/** An entry in which `author` brings a transaction without evidence and agrees to it, as a step shows it. */
export function enter(ledger: { logId: Bytes32; domainId: string }, transaction: Uint8Array, author: { readonly principalId: Uint8Array; sign(message: Uint8Array): Uint8Array }, atMs: bigint): ShownEntry {
  // A log takes it only under a topic that it touches
  const about = topic('account', Transaction.decode(transaction).intent.body.once.at)
  const r = ask('entry', 0, { log: ledger.logId, domain: ledger.domainId, by: author.principalId, atMs, topic: about, payload: Payload.encode({ pays: null, transaction, evidence: [] }) }), entry = ShownEntry.read(r.entry!)
  return { ...entry, seal: { ...entry.seal, signature: author.sign(raw(r.message)) } }
}
/** The id of an entry shown with its input, in canonical CBOR, and what its author signed; null if there is none. That the signature holds is for `verify`. `others`: the leaves of its other commands, of which a ledger's entry has none. */
export function entered(ledger: { logId: Bytes32; domainId: string }, entry: ShownEntry, input: Uint8Array, others: readonly Bytes32[] = []): { id: Bytes32; message: Uint8Array } | null {
  const r = ask('entered', 0, { log: ledger.logId, domain: ledger.domainId, input, others, entry: ShownEntry.encode(entry) })
  return r.id ? { id: raw(r.id), message: raw(r.message) } : null
}
/** What the program is told of a step's entry, or null if its author never signed that. */
export function stepEntered(rules: LedgerRules, { transaction, atMs, entry, shown }: StepInput): Entered | null {
  const is = entered(rules, entry, encodeLedgerCbor(toCbor(Payload.encode({ pays: null, transaction, evidence: [] }))))
  return is && verify(entry.by, is.message, entry.seal.signature) ? { transaction, atMs, id: is.id, author: entry.by, shown } : null
}
const readAbove = (v: CborVal): Above => {
  const r = asRecord(v)
  return { keys: null, witness: raw(r.witness), topics: expectTag(r.topics!, 'array').items.map(asRecord).map(t => ({ name: text(t.name), root: t.root!.tag === 'null' ? null : raw(t.root) })) }
}
export interface Outcome {
  readonly ok: boolean
  /** `accepted`, or why not. */
  readonly code: string
  readonly stage: string
  readonly fuel: bigint
  readonly state: LedgerState
  readonly shown: { readonly above: Above; readonly witness: Uint8Array } | null
}
/** What the program tells of a payload before anything is looked up: the most it can count, and whose signatures it holds beside its author's, so whose keys a log needs to take it in. */
/** `room`: the most memory it takes, in bytes. */
export function boundOf(rules: LedgerRules, payload: Uint8Array): { readonly fuel: bigint; readonly room: bigint; readonly signers: readonly Bytes32[] } {
  const r = ask('bound', 0, { log: rules.logId, domain: rules.domainId, config: rules.config, payload })
  return { fuel: expectTag(r.fuel!, 'uint').value, room: expectTag(r.room!, 'uint').value, signers: expectTag(r.signers!, 'array').items.map(raw) }
}
export const rulesOf = (ledger: { logId: Bytes32; domainId: string }, config: LedgerConfig, module = MODULE): LedgerRules => ({ logId: ledger.logId, domainId: ledger.domainId, config: LedgerConfig.encode(config), module })

/**
 * Whether what another ledger's step was shown of `home` is so in `here`. A member of both asks that before a step, as `here` will
 * when it is shown the step; the other ledger cannot. Only rows of state are shown there, and each has to stand as it was shown.
 */
export function isSo(here: LedgerState, home: { logId: Bytes32; domainId: string; source: string | null }, part: ShownPart): boolean {
  const ofHome = part.of.kind === 'log' ? equalBytes(part.of.logId, home.logId) && part.of.domainId === home.domainId
    : part.of.kind === 'source' ? home.source !== null && part.of.name === home.source : false
  if (!ofHome) return true
  return part.rows.every(row => {
    if (row.value === null || row.path.length !== 3) return false
    const [top, topicStep, slotStep] = row.path
    if (top?.kind !== 'text' || top.value !== 'tree' || topicStep?.kind !== 'text' || !topicStep.value.startsWith('account/') || slotStep?.kind !== 'bytes' || slotStep.value[0] !== 9) return false
    const thing = fromHex(topicStep.value.slice('account/'.length)), key = slotStep.value.slice(1)
    const now = here.said(thing, key)
    return !!now && equalBytes(now, row.value)
  })
}

/** A step as those who hold a ledger's history have it, and as `Data` shows it. */
export interface HeldStep { readonly input: Uint8Array; readonly after: Bytes32; readonly clockMs: bigint; readonly keysHash: Bytes32 | null }
/** A finding with what shows it. */
export interface ShownFinding { readonly finding: Finding; readonly evidence: Evidence }
export const stepLeaf = (s: HeldStep): StepLeaf => ({ ...s, input: stepInputHash(s.input) })

/**
 * The history of a checkable ledger (Spec 07) from a state somebody trusts, such as a vault's tip: what a member keeps to post states of it, to
 * answer questions about them, and to see through a false one. `here`: the state now of the ledger with the vault, which looks after its own objects.
 */
export class History {
  /** The state after each step; the first is the one before any. */
  readonly states: LedgerState[]
  readonly steps: HeldStep[] = []
  private readonly shown: NonNullable<Outcome['shown']>[] = []
  constructor(readonly rules: LedgerRules, start: LedgerState, readonly startMs: bigint, private readonly here: () => LedgerState) { this.states = [start] }
  /** The time of the last of the first `n` steps. */
  clock(n = this.steps.length): bigint { return n === 0 ? this.startMs : this.steps[n - 1]!.clockMs }
  get state(): LedgerState { return this.states.at(-1)! }
  /** Run one more transaction; it is a step if the rules accept it. */
  add(t: Transaction, fact: Omit<StepInput, 'transaction'>, evidence: readonly Uint8Array[] = []): Outcome {
    const input: StepInput = { ...fact, transaction: Transaction.encode(t) }, home = LedgerConfig.decode(this.rules.config).checkable?.home, own = stepEntered(this.rules, input)
    if (!own) throw new TypeError('history: its author did not sign that')
    const r = this.state.run(this.rules, own, evidence, true)
    if (r.ok && home && !fact.shown.every(x => isSo(this.here(), home, x))) return { ...r, ok: false, code: 'import:not_so', state: this.state, shown: null }
    if (!r.ok) return r
    this.steps.push({ input: StepInput.encode(input), after: r.state.root, clockMs: input.atMs, keysHash: null })
    this.shown.push(r.shown!)
    this.states.push(r.state)
    return r
  }
  /** That the steps from number `first` up to `end` lead where they do. */
  claim(first: number, end: number, throughMs: bigint): Claim {
    return { rules: rulesHash(this.rules), from: this.states[first]!.root, fromMs: this.clock(first), to: this.states[end]!.root, toMs: this.clock(end), throughMs, count: BigInt(end - first),
      steps: stepsRoot(this.steps.slice(first, end).map(stepLeaf)) }
  }
  /** The place of the state a claim starts from. */
  private base(claim: Claim): number {
    const first = this.states.findIndex(s => equalBytes(s.root, claim.from))
    if (first < 0 || first + Number(claim.count) >= this.states.length) throw new TypeError('history: not from a state it holds')
    return first
  }
  private of(claim: Claim) { const first = this.base(claim); return this.steps.slice(first, first + Number(claim.count)) }
  /** Answer a question about step `index`. */
  showStep(claim: Claim, index: number): ShownFinding {
    const steps = this.of(claim), leaves = steps.map(stepLeaf), { input, after, clockMs } = steps[index]!, { above, witness } = this.shown[this.base(claim) + index]!
    return { finding: { kind: 'step', claim, index: BigInt(index) }, evidence: { kind: 'step', rules: LedgerRules.encode(this.rules), input, after, clockMs, path: stepPath(leaves, index),
      before: index === 0 ? null : { ...leaves[index - 1]!, path: stepPath(leaves, index - 1) }, above, witness, editKeys: null, committed: null } }
  }
  showData(claim: Claim): ShownFinding { return { finding: { kind: 'data', claim }, evidence: { kind: 'data', steps: this.of(claim) } } }
  /** That the state a claim leads to refuses a transaction, since it was carried out or never could be. */
  showRefused(claim: Claim, t: Transaction): ShownFinding {
    const transaction = Transaction.encode(t), input = transactionHash(transaction), at = this.states[this.base(claim) + Number(claim.count)]!
    const { above, witness } = at.run(this.rules, { transaction, atMs: claim.throughMs, id: input }, [], true).shown!
    return { finding: { kind: 'refused', rules: claim.rules, root: claim.to, clockMs: claim.throughMs, input }, evidence: { kind: 'refused', rules: LedgerRules.encode(this.rules), above, transaction, witness } }
  }
}

/**
 * What is wrong with a claim that starts from `start`, given the steps it was shown with: the number of the first that does not follow the rules, which
 * nobody can show, or null when all do.
 */
export function firstFalseStep(rules: LedgerRules, start: LedgerState, claim: Claim, steps: readonly HeldStep[], here: LedgerState): number | null {
  const { home } = LedgerConfig.decode(rules.config).checkable!
  let state = start, clockMs = claim.fromMs
  for (const [i, { input, after, clockMs: next }] of steps.entries()) {
    let s: StepInput
    try {
      s = StepInput.decode(input)
      Transaction.decode(s.transaction)
    } catch { return i }
    if (!s.shown.every(x => isSo(here, home, x)) || s.atMs < clockMs || s.atMs > claim.throughMs || next !== s.atMs) return i
    const own = stepEntered(rules, s), r = own && state.run(rules, own)
    if (!r?.ok || !equalBytes(r.state.root, after) || i === steps.length - 1 && (!equalBytes(after, claim.to) || next !== claim.toMs)) return i
    state = r.state
    clockMs = next
  }
  return null
}
