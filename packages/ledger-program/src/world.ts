import { readFileSync } from 'node:fs'
import {
  asRecord, concatBytes, decodeGrantRecord, decodeLaidRow, decodeLedgerCbor, decodeSupplyRecord, decodeVersionedObject, encodeLedgerCbor, encodeLedgerConfig, encodeLedgerRules, encodePayload, encodeStepInput, encodeTransaction, equalBytes, MAX_CBOR_BYTES,
  decodeAnswers, decodeBalance, decodeMarked, encodeQuestions, decodeLedgerConfig, decodeStepInput, encodeVersionedObject, decodeTransaction, expectTag, freshObjectId, heldRef, holderOf, markPlace, rulesHash, sha256, stepInputHash, stepPath, stepsRoot, toCbor, toHex, transactionHash, txId, verifyMLDSA65Sync,
  type Above, type Bytes32, type CborVal, type Claim, type CommitteeConfig, type Evidence, type ExecutionSignable, type Finding, type GrantRecord, type HeldRef, type ImportedRow, type LaidRow, type LedgerConfig,
  type LedgerImport, type LedgerRules, type Question, type SettlementQC, type SignatureVerifier, type StepInput, type StepLeaf, type SupplyRecord, type Transaction, type Mark, type VersionedObject,
} from '@chronolog-ledger/core'
import { buildModules, put, taken, type Exports } from './rust.js'

/**
 * Ledgers in memory for suites and demos: the program that replicas run, called as they call it (`crates/ledger/oracle/src/world.rs`).
 * Its states never change, so a test can go back to one, or try several things from it. Node only.
 */
const instance: { exports?: Exports } = {}
let verify: SignatureVerifier = verifyMLDSA65Sync
/** How signatures are checked while `f` runs: for tests that take one for good without its key. */
export function verifying<T>(how: SignatureVerifier, f: () => T): T {
  const before = verify
  verify = how
  try { return f() } finally { verify = before }
}
function open(): Exports {
  if (instance.exports) return instance.exports
  const [path] = buildModules('ledger-oracle')
  const at = (from: number, n: number) => new Uint8Array(e.memory.buffer, from >>> 0, n).slice()
  const e = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(path)), { host: {
    failed: (why: number, n: number) => { throw new Error('ledger-oracle: ' + new TextDecoder().decode(at(why, n))) },
    verify: (key: number, n: number, message: number, signature: number, m: number) => Number(verify(at(key, n), at(message, 32), at(signature, m))) } }).exports as unknown as Exports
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

/** Texts, lists and maps of them, as JSON has them. */
const plain = (v: CborVal): unknown => v.tag === 'map' ? Object.fromEntries(Object.entries(asRecord(v)).map(([k, x]) => [k, plain(x)])) : v.tag === 'array' ? v.items.map(plain) : v.tag === 'null' ? null : v.value

/** The program by the hash that rules name it with here. Any other is one nobody has. */
export const MODULE = new Uint8Array(32).fill(7)
export type RowKey = readonly [topic: string, table: string, key: Uint8Array]
export type Row = readonly [...RowKey, row: Uint8Array]
export const topic = (kind: 'account' | 'asset' | 'object' | 'program' | 'row' | 'supply', id: Uint8Array) => kind + '/' + toHex(id)
/** The place of an object. */
export const objectKey = (r: HeldRef): RowKey => [r.holder ? topic('account', r.holder) : topic('object', r.objectId), 'objects', r.objectId]
/** The place of a mark. */
export function markKey(topic: string, mark: Mark): RowKey {
  const { table, key } = markPlace(mark)
  return [topic, table, key]
}
/** The place of the one that says it was used up. */
export const usedKey = (r: HeldRef): RowKey => markKey(objectKey(r)[0], { kind: 'used', objectId: r.objectId, version: r.version })
/** The place of a row that was laid. */
export const rowKey = (id: Uint8Array): RowKey => [topic('row', id), 'rows', new Uint8Array()]
export const balanceKey = (who: Uint8Array, asset: Uint8Array): RowKey => [topic('account', who), 'balances', asset]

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
  private made: { objects?: ReadonlyMap<string, VersionedObject>; balances?: ReadonlyMap<string, bigint> } = {}
  /** By id, in hex. */
  get objects(): ReadonlyMap<string, VersionedObject> { return this.made.objects ??= this.table('objects', (_, id) => toHex(id), decodeVersionedObject) }
  /** By owner and asset, in hex. */
  get balances(): ReadonlyMap<string, bigint> { return this.made.balances ??= this.table('balances', (who, asset) => who + toHex(asset), decodeBalance) }
  get supply(): ReadonlyMap<string, SupplyRecord> { return this.table('supply', asset => asset, decodeSupplyRecord) }
  get grants(): ReadonlyMap<string, GrantRecord> { return this.table('grants', (_, id) => toHex(id), decodeGrantRecord) }
  get programs(): ReadonlyMap<string, Uint8Array> { return this.table('programs', id => id, bytes => bytes) }
  /** The effects that settled objects wrote, by Chronolog's id. */
  get intentions(): ReadonlyMap<string, unknown> { return this.table('intentions', (_, id) => toHex(id), row => plain(decodeLedgerCbor(row))) }
  object(r: HeldRef): VersionedObject | null {
    const row = this.row(objectKey(r))
    return row && decodeVersionedObject(row)
  }
  balance(who: Uint8Array, asset: Uint8Array): bigint {
    const row = this.row(balanceKey(who, asset))
    return row ? decodeBalance(row) : 0n
  }
  /** What was laid under terms and lies there still. */
  lying(id: Uint8Array): LaidRow | null {
    const row = this.row(rowKey(id))
    return row && decodeLaidRow(row)
  }
  /** What the program answers about it (`questions.ts`), asked anew for each topic it says is lacking, as any replica does. */
  ask<const Q extends readonly Question[]>(rules: LedgerRules, questions: Q) {
    return decodeAnswers(questions, raw(ask('ask', this.at, { log: rules.logId, domain: rules.domainId, config: rules.config, questions: encodeQuestions(questions) }).answers))
  }
  /** What shows a row to those who know only the root, or that nothing is there. */
  prove([topic, table, key]: RowKey): Uint8Array { return raw(ask('prove', this.at, { key: [topic, table, key] }).proof) }
  /** Lets it go, for whoever tries things by the thousand. No other state may have been made from it. */
  drop(): void { ask('drop', this.at) }

  /** One transaction more, in an entry that `author` signed. `shows`: with what a member keeps of it for others. */
  run(rules: LedgerRules, { author, ...s }: StepInput & { readonly author?: Uint8Array | undefined }, evidence: readonly Uint8Array[] = [], shows = false): Outcome {
    const payload = encodePayload(s.transaction, evidence)
    const r = ask('run', this.at, { log: rules.logId, domain: rules.domainId, config: rules.config, id: s.factId, request: s.request, atMs: s.atMs, payload, shows, ...author && { author } })
    const code = text(r.code), ok = code === 'accepted', state = ok ? LedgerState.of(asRecord(r.after!)) : this
    return { ok, code, stage: text(r.stage), fuel: expectTag(r.fuel!, 'uint').value, state, shown: shows ? { above: readAbove(r.above!), witness: raw(r.witness) } : null }
  }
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
/** The most a transaction with this payload can count, as the program tells before anything is looked up. */
export const boundOf = (rules: LedgerRules, payload: Uint8Array): bigint =>
  expectTag(ask('bound', 0, { log: rules.logId, domain: rules.domainId, config: rules.config, payload }).fuel!, 'uint').value
/** The objects a transaction made, in the order of its outputs, from the state it led to. */
export function outputsOf(t: Transaction, state: LedgerState): VersionedObject[] {
  const { body } = t.intent, tx = txId(body)
  return body.proposedOutputs.flatMap((o, i) => {
    const from = o.identity.kind === 'successor' ? body.consumedInputs[o.identity.inputIndex]!.object : null, objectId = from?.objectId ?? freshObjectId(tx, i)
    return [state.object({ holder: holderOf(o.ownership, objectId), objectId, version: from ? from.version + 1n : 0n })!]
  })
}

/** A state of a ledger and its committee's signatures over it: what every import from that state shares. */
export interface CertifiedState { readonly attestation: ExecutionSignable; readonly certificate: SettlementQC; readonly committee: CommitteeConfig }
/** A row of a certified state, or that it is missing there, ready to use on another ledger. */
export function proveRow(state: LedgerState, certified: CertifiedState, row: ImportedRow): LedgerImport {
  const key = row.kind === 'object' ? objectKey(heldRef(row.object)) : row.kind === 'account' ? balanceKey(row.principalId, row.resourceId) : markKey(topic('supply', row.actor), { kind: 'import', actor: row.actor, importId: row.importId })
  if ((state.row(key) !== null) === (row.kind === 'unused')) throw new Error(row.kind === 'unused' ? 'ROW_IN_STATE' : 'ROW_NOT_IN_STATE')
  return { ...certified, row, proof: state.prove(key) }
}

export const rulesOf = (ledger: { logId: Bytes32; domainId: string }, config: LedgerConfig, module = MODULE): LedgerRules => ({ logId: ledger.logId, domainId: ledger.domainId, config: encodeLedgerConfig(config), module })

/**
 * Whether what another ledger's transaction shows of the ledger with the state `here` is so. A member of both asks that before a step, as `here` will
 * when it is shown the step; the other ledger cannot. Of an object that was used up the mark still tells what it said.
 */
export function isSo(here: LedgerState, home: { logId: Bytes32; domainId: string }, { attestation: a, row }: LedgerImport): boolean {
  if (!equalBytes(a.logId, home.logId) || a.domainId !== home.domainId) return true
  if (row.kind !== 'object') return false
  const held = heldRef(row.object), said = encodeLedgerCbor(encodeVersionedObject(row.object)), now = here.row(objectKey(held))
  if (now && decodeVersionedObject(now).version === row.object.version) return equalBytes(now, said)
  const used = here.row(usedKey(held)), marked = used && decodeMarked(decodeLedgerCbor(used)).said
  return !!marked && equalBytes(marked, sha256(said))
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
    const input: StepInput = { ...fact, transaction: encodeTransaction(t) }, home = decodeLedgerConfig(this.rules.config).checkable?.home, r = this.state.run(this.rules, input, evidence, true)
    if (r.ok && home && !t.imports.every(x => isSo(this.here(), home, x))) return { ...r, ok: false, code: 'import:not_so', state: this.state, shown: null }
    if (!r.ok) return r
    this.steps.push({ input: encodeStepInput(input), after: r.state.root, clockMs: input.atMs, keysHash: null })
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
    return { finding: { kind: 'step', claim, index: BigInt(index) }, evidence: { kind: 'step', rules: encodeLedgerRules(this.rules), input, after, clockMs, path: stepPath(leaves, index),
      before: index === 0 ? null : { leaf: leaves[index - 1]!, path: stepPath(leaves, index - 1) }, above, witness, editKeys: null, committed: null } }
  }
  showData(claim: Claim): ShownFinding { return { finding: { kind: 'data', claim }, evidence: { kind: 'data', steps: this.of(claim) } } }
  /** That the state a claim leads to refuses a transaction, since it was carried out or never could be. */
  showRefused(claim: Claim, t: Transaction): ShownFinding {
    const transaction = encodeTransaction(t), input = transactionHash(transaction), at = this.states[this.base(claim) + Number(claim.count)]!
    const { above, witness } = at.run(this.rules, { transaction, atMs: claim.throughMs, factId: input, request: input }, [], true).shown!
    return { finding: { kind: 'refused', rules: claim.rules, root: claim.to, atMs: claim.throughMs, input }, evidence: { kind: 'refused', rules: encodeLedgerRules(this.rules), above, transaction, witness } }
  }
}

/**
 * What is wrong with a claim that starts from `start`, given the steps it was shown with: the number of the first that does not follow the rules, which
 * nobody can show, or null when all do.
 */
export function firstFalseStep(rules: LedgerRules, start: LedgerState, claim: Claim, steps: readonly HeldStep[], here: LedgerState): number | null {
  const { home } = decodeLedgerConfig(rules.config).checkable!
  let state = start, clockMs = claim.fromMs
  for (const [i, { input, after, clockMs: next }] of steps.entries()) {
    let s: StepInput, t: Transaction
    try {
      s = decodeStepInput(input)
      t = decodeTransaction(s.transaction)
    } catch { return i }
    if (!t.imports.every(x => isSo(here, home, x)) || s.atMs < clockMs || s.atMs > claim.throughMs || next !== s.atMs) return i
    const r = state.run(rules, s)
    if (!r.ok || !equalBytes(r.state.root, after) || i === steps.length - 1 && (!equalBytes(after, claim.to) || next !== claim.toMs)) return i
    state = r.state
    clockMs = next
  }
  return null
}
