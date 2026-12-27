import { readFileSync } from 'node:fs'
import { BATCH_LIMITS, type BatchChanges } from '@chronolog/peer-session'
import type { Path } from '@chronolog/peer-session/canonical'
import {
  loadBatchProgram, Tree,
  type BatchFact, type BatchHost, type BatchNode, type BatchOutcome, type BatchProgram, type BatchRun, type BatchTopicState,
} from '@chronolog/peer-session/testing'
import {
  array, asRecord, balanceKey, bytes, contentRef, decodeAnswers, decodeBalance, decodeLedgerCbor, encodeLedgerCbor, encodeQuestions, equalBytes, expectTag, fromHex, fromPathSteps, Keys, LaidRow, ledgerConfig, LedgerConfig, LedgerRules, markKey, MAX_CBOR_BYTES, modulesAsked, nameBelow,
  Payload, rowKey, rulesHash, ShownEntry, stateKey, StepInput, stepInputHash, stepPath, stepsRoot, SupplyRecord, stateRowPath, text, toCbor, toHex, topic, topicIn, topicsAsked, toPathSteps, Transaction, transactionHash,
  type Above, type Bytes32, type CborVal, type Claim, type Evidence, type Finding, type Question, type RowKey, type ShownPart, type StepLeaf,
} from '@chronolog-ledger/core'
import { buildModule } from './rust.js'
import { put, taken, type Exports } from './wasm.js'

/**
 * Ledgers in memory for suites and demos: the module that a log runs, in Chronolog's own runner, on states that never change. So a test can go back to one, or try
 * several things from it. Node only.
 */
/** The keys of all whose signatures ledgers here can check, as a log has those of its people. */
export const known = new Keys()

const load = async (name: string): Promise<BatchProgram> => {
  const wasm = new Uint8Array(readFileSync(buildModule('rules', name)))
  return loadBatchProgram(toHex(contentRef(wasm)), wasm, BATCH_LIMITS)
}
/** The ledger, and what puts rows into a state without a rule (`crates/ledger/writer`). */
const [ledger, writer] = await Promise.all([load('ledger-module'), load('ledger-writer')])
/** The ledger's program by its hash, as rules name it. */
export const MODULE = fromHex(ledger.module)

/** All nodes of the states here, by their hashes. */
const nodes = new Map<string, BatchNode>()
const host: BatchHost = {
  key: by => known.of(by),
  node: part => nodes.get(part.hash) ?? null,
  program: module => module === ledger.module ? ledger : null,
}
const NOTHING = new Uint8Array(), NOBODY = new Uint8Array(32)
const contextOf = ({ logId, domainId, config }: Pick<LedgerRules, 'logId' | 'domainId' | 'config'>) => ({ config, place: { log: logId, domain: domainId, creator: NOBODY } })
/** Where rows are written without a ledger. */
const NOWHERE = { config: NOTHING, place: { log: NOBODY, domain: 'suite', creator: NOBODY } }

/** The rules on plain rows, for what no runner tells: which entry a step shows (`crates/ledger/oracle`). */
let instance: Exports | null = null
export function oracle(): Exports {
  if (instance) return instance
  const at = (from: number, n: number) => new Uint8Array(e.memory.buffer, from >>> 0, n).slice()
  let said: Uint8Array = NOTHING
  const e = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(buildModule('rules', 'ledger-worlds'))), { host: {
    failed: (why: number, n: number) => { throw new Error('ledger-oracle: ' + new TextDecoder().decode(at(why, n))) },
    verify: (by: number, message: number, n: number, signature: number, m: number) => Number(known.verify(at(by, 32), at(message, n), at(signature, m))),
    verdict: (module: number, message: number, n: number) => {
      const answer = verdictOf(at(module, 32), at(message, n))
      if (answer) said = answer
      return answer ? answer.length : -1
    },
    answer: (to: number) => { new Uint8Array(e.memory.buffer, to >>> 0, said.length).set(said) },
  } }).exports as unknown as Exports
  e.begin!()
  return instance = e
}
/** What the program with this hash says of a step that it is asked about, as Chronolog's runner has it answer: null for one that nobody has. */
function verdictOf(module: Bytes32, message: Uint8Array): Uint8Array | null {
  return toHex(module) === ledger.module ? ledger.verdict(message, host) : null
}
/** The answer to a request (`ledger_oracle::answer`), or null for what is none. */
export function askOracle(command: string, request: Uint8Array): Uint8Array | null {
  const e = oracle(), name = new TextEncoder().encode(command + ' '), all = new Uint8Array(name.length + request.length)
  all.set(name)
  all.set(request, name.length)
  put(e, all)
  const answer = taken(e, e.answer!())
  return answer.length ? answer : null
}
function ask(command: string, request: object): Record<string, CborVal> {
  const answer = askOracle(command, encodeLedgerCbor(toCbor(request)))
  if (!answer) throw new TypeError('world: ' + command)
  return asRecord(decodeLedgerCbor(answer, MAX_CBOR_BYTES))
}
const raw = (v: CborVal | undefined) => expectTag(v!, 'bytes').value

export { balanceKey, markKey, rowKey, stateKey, topic }
export type { RowKey }
export type Row = readonly [...RowKey, row: Uint8Array]
type Written = readonly [...RowKey, Uint8Array | null]

/** What Chronolog shows a program of a part that a ledger is shown: the same in its words. Who signed it, and when, are Chronolog's own matter. */
const given = ({ of, root, throughMs, rows }: ShownPart): NonNullable<BatchFact['shown']>[number] => ({
  of: of.kind === 'none' ? null : of.kind === 'source' ? of.name : [of.logId, of.domainId], root,
  by: throughMs === null ? null : { throughMs: Number(throughMs), authorityMs: Number(throughMs), step: { number: 0, hash: toHex(NOBODY) }, weight: 1 },
  rows: rows.map(({ path, value, taken }) => ({
    // An amount is a number there, and all else that a ledger shows is bytes
    path: fromPathSteps(path), found: value === null ? false : path.at(-1)?.kind === 'amount' ? 'value' : 'bytes', value: value && path.at(-1)?.kind === 'amount' ? decodeBalance(value) : value, taken: taken && fromPathSteps(taken),
  })),
})

const factOf = ({ transaction, id, atMs, author, shown }: Entered, evidence: readonly Uint8Array[]): BatchFact => {
  const payload = Payload.encode({ transaction, evidence })
  return { id, atMs: Number(atMs), payload, seal: NOTHING, content: modulesAsked(payload), ...author && { author }, ...shown?.length && { shown: shown.map(given) } }
}

/** The tree of all topics, each under its whole name, of which only the roots are there. */
function names<T>(domain: string, roots: ReadonlyMap<string, Bytes32>, use: (tree: Tree) => T): T {
  const empty = Tree.of({})
  try {
    const tree = roots.size ? empty.with([...roots].map(([name, root]) => ({ path: [topicIn(domain, name)], known: root, private: false }))) : empty
    if (!(tree instanceof Tree)) throw new Error('world: a tree with nothing missing')
    try { return use(tree) } finally { if (tree !== empty) tree.release() }
  } finally { empty.release() }
}
const rootOf = (domain: string, roots: ReadonlyMap<string, Bytes32>): Bytes32 => names(domain, roots, tree => tree.root)

/** One state of a ledger. */
export class LedgerState {
  private constructor(readonly domain: string, private readonly topics: ReadonlyMap<string, BatchTopicState>) {}
  /** The state with these rows of a ledger that stands at `domain`, whether or not any transaction leads there. */
  static from(domain: string, rows: readonly Row[]): LedgerState { return new LedgerState(domain, new Map()).with(...rows) }
  /** What a ledger starts from by its genesis, or why it doesn't. */
  static start({ logId, domainId }: Pick<LedgerRules, 'logId' | 'domainId'>, creator: Bytes32, genesis: Uint8Array): LedgerState | string {
    const config = LedgerConfig.encode(ledgerConfig({ maxFuel: 1n, programs: 'open', checkable: null })), began = ledger.start({ config, place: { log: logId, domain: domainId, creator } }, genesis, host)
    if ('refused' in began) return began.refused
    for (const node of began.nodes) nodes.set(node.prepared.hash, node)
    return new LedgerState(domainId, new Map(began.topics.map(({ name, state }) => [name, state!])))
  }
  /** Another one with rows as somebody says, null for one that is gone. */
  with(...rows: readonly Written[]): LedgerState {
    let all: LedgerState = this
    // The writer runs under the limits of any entry
    for (let i = 0; i < rows.length; i += 200) {
      const payload = encodeLedgerCbor(array(rows.slice(i, i + 200).map(([topic, table, key, row]) => array([text(topic), text(table), bytes(key), row ? bytes(row) : { tag: 'null' }]))))
      const { outcome, state } = all.step(writer, NOWHERE, { id: NOBODY, atMs: 0, payload, seal: NOTHING })
      if (outcome.code !== 'accepted') throw new Error('world: ' + outcome.code)
      all = state
    }
    return all
  }
  private step(program: BatchProgram, context: Parameters<BatchProgram['run']>[0], fact: BatchFact, trace?: BatchRun['trace']): { outcome: BatchOutcome; state: LedgerState; used: readonly string[]; witness: Uint8Array | undefined } {
    const bounds = program.bound(context, [fact]), used = bounds[0]?.uses.map(u => u.name) ?? []
    const done = program.run(context, { topics: used.map(name => ({ name, state: this.topics.get(name) ?? null })), sinceMs: 0, facts: [fact], bounds, ...trace && { trace } }, host)
    for (const node of done.nodes) nodes.set(node.prepared.hash, node)
    const topics = new Map(this.topics)
    let same = true
    done.states.forEach((state, i) => {
      const name = used[i]!
      if (state === 'unseen') throw new Error('world: ' + name)
      if (toHex(state?.root ?? NOTHING) === toHex(this.topics.get(name)?.root ?? NOTHING)) return
      same = false
      if (state) topics.set(name, state); else topics.delete(name)
    })
    return { outcome: done.outcomes[0]!, state: same ? this : new LedgerState(this.domain, topics), used, witness: done.traces?.[0]?.witness }
  }

  private top: Bytes32 | undefined
  get root(): Bytes32 { return this.top ??= rootOf(this.domain, this.roots) }
  private get roots(): ReadonlyMap<string, Bytes32> { return new Map([...this.topics].map(([name, { root }]) => [name, root])) }
  /** Where these topics stand, for whoever sees that some of them have other roots in `after`. */
  private above(used: readonly string[], after: LedgerState): Above {
    const paths = used.map((name): Path => [topicIn(this.domain, name)]), rootIn = (state: LedgerState, name: string) => state.topics.get(name)?.root ?? null
    const edits = used.flatMap((name, i) => {
      const [was, is] = [rootIn(this, name), rootIn(after, name)]
      return toHex(was ?? NOTHING) === toHex(is ?? NOTHING) ? [] : [is ? { path: paths[i]!, known: is, private: false } : { path: paths[i]!, gone: true as const }]
    })
    const witness = names(this.domain, this.roots, tree => tree.record(tree => {
      for (const path of paths) tree.get(path)
      const next = edits.length ? tree.with(edits) : null
      if (next instanceof Tree) next.release()
    }, { neighbours: true }))
    return { keys: null, witness, topics: used.map((name, i) => ({ name: paths[i]![0] as string, root: rootIn(this, name) })) }
  }

  private all: readonly Row[] | undefined
  /** Every row there is. */
  get rows(): readonly Row[] {
    return this.all ??= [...this.topics].flatMap(([name, state]) => expectTag(decodeLedgerCbor(writer.query(NOWHERE, [{ name, state }], 'ledger/writer/1', encodeLedgerCbor(text(name)), host), MAX_CBOR_BYTES), 'array').items.map((row): Row => {
      const [table, key, value] = expectTag(row, 'array').items
      return [name, expectTag(table, 'text').value, raw(key), raw(value)]
    }))
  }
  private found: ReadonlyMap<string, Uint8Array> | undefined
  row([topic, table, key]: RowKey): Uint8Array | null {
    const place = (topic: string, table: string, key: Uint8Array) => [topic, table, toHex(key)].join(' ')
    this.found ??= new Map(this.rows.map(([topic, table, key, row]) => [place(topic, table, key), row]))
    return this.found.get(place(topic, table, key)) ?? null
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
  /** What the program answers about it (`questions.ts`). */
  ask<const Q extends readonly Question[]>(rules: LedgerRules, questions: Q) {
    const topics = topicsAsked(questions).map(name => ({ name, state: this.topics.get(name) ?? null }))
    return decodeAnswers(questions, ledger.query(contextOf(rules), topics, 'ledger/read/1', encodeQuestions(questions), host))
  }
  /** What shows a row to those who know only the root, or that nothing is there. */
  prove(key: RowKey): Uint8Array { return proofs(this.domain, this.rows, [key]).proofs[0]! }

  /** What whoever is shown a step, and has nothing else, finds that it comes to: the roots of the topics it uses, one after another, or null where the evidence shows no step. */
  judge(rules: LedgerRules, entry: Entered, evidence: readonly Uint8Array[], witness: Uint8Array): { readonly code: string; readonly stage: string; readonly fuel: bigint; readonly root: Bytes32 } | null {
    const fact = factOf(entry, evidence), context = contextOf(rules), used = ledger.bound(context, [fact])[0]?.uses.map(u => u.name) ?? []
    const verdict = ledger.judge(context, { topics: used.map(name => { const root = this.topics.get(name)?.root; return root ? { name, root } : { name } }), fact, evidence: witness }, host)
    if (verdict.says !== 'outcome') return null
    const topics = new Map(this.roots)
    verdict.roots.forEach((root, i) => { if (root) topics.set(used[i]!, root); else topics.delete(used[i]!) })
    return { code: verdict.code, stage: verdict.stage, fuel: BigInt(verdict.fuel), root: rootOf(this.domain, topics) }
  }
  /** What a device is told that follows the ledger from `from`, or that has nothing yet (`LogSession.changes`). */
  changes(rules: LedgerRules, from: LedgerState | null, name: string, take: (topic: string, part: BatchChanges) => void): void {
    for (const topic of new Set([...from?.topics.keys() ?? [], ...this.topics.keys()])) {
      const [was, state] = [from?.topics.get(topic) ?? null, this.topics.get(topic) ?? null]
      if (toHex(was?.root ?? NOTHING) !== toHex(state?.root ?? NOTHING)) ledger.changes(contextOf(rules), was, { name: topic, state }, name, host, part => { take(topic, part) })
    }
  }

  /** One transaction more. `shows`: with what a member keeps of it for others. */
  run(rules: LedgerRules, entry: Entered, evidence: readonly Uint8Array[] = [], shows = false): Outcome {
    const { outcome: { code, stage, fuel, lasts = false }, state, used, witness } = this.step(ledger, contextOf(rules), factOf(entry, evidence), shows ? 'evidence' : undefined)
    return { ok: code === 'accepted', code, stage, lasts, fuel: BigInt(fuel), state, shown: shows ? { above: this.above(used, state), witness: witness ?? NOTHING } : null }
  }
}
/** The root of a state with these rows, and what shows each of these places in it, or that nothing is there: from the rows alone, without a runner. */
export function proofs(domain: string, rows: readonly Row[], keys: readonly RowKey[]): { readonly root: Bytes32; readonly proofs: readonly Uint8Array[] } {
  const answer = askOracle('prove', encodeLedgerCbor(toCbor([domain, rows, keys])))
  if (!answer) throw new TypeError('world: prove')
  const { root, proofs } = JSON.parse(new TextDecoder().decode(answer)) as { root: string; proofs: string[] }
  return { root: fromHex(root), proofs: proofs.map(fromHex) }
}
/** A transaction with what its program is told of the entry: its id, who signed it, if somebody did, what Chronolog showed it, and the time that counts. */
export interface Entered { readonly transaction: Uint8Array; readonly id: Bytes32; readonly atMs: bigint; readonly author?: Uint8Array | undefined; readonly shown?: readonly ShownPart[] | undefined }
/** An entry in which `author` brings a transaction without evidence and agrees to it, as a step shows it. */
export function enter(ledger: { logId: Bytes32; domainId: string }, transaction: Uint8Array, author: { readonly principalId: Uint8Array; sign(message: Uint8Array): Uint8Array }, atMs: bigint): ShownEntry {
  // A log takes it only under a topic that it touches
  const about = topicIn(ledger.domainId, topic('account', Transaction.decode(transaction).intent.body.once.at))
  const r = ask('entry', { log: ledger.logId, domain: ledger.domainId, by: author.principalId, atMs, topic: about, payload: Payload.encode({ transaction, evidence: [] }) }), entry = ShownEntry.read(r.entry!)
  return { ...entry, seal: { ...entry.seal, signature: author.sign(raw(r.message)) } }
}
/** The id of an entry shown with its input, in canonical CBOR, and what its author signed; null if there is none. That the signature holds is for `verify`. `others`: the leaves of its other commands, of which a ledger's entry has none. */
export function entered(ledger: { logId: Bytes32; domainId: string }, entry: ShownEntry, input: Uint8Array, others: readonly Bytes32[] = []): { id: Bytes32; message: Uint8Array } | null {
  const r = ask('entered', { log: ledger.logId, domain: ledger.domainId, input, others, entry: ShownEntry.encode(entry) })
  return r.id ? { id: raw(r.id), message: raw(r.message) } : null
}
/** What the program is told of a step's entry, or null if its author never signed that. */
export function stepEntered(rules: LedgerRules, { transaction, atMs, entry, shown }: StepInput): Entered | null {
  const is = entered(rules, entry, encodeLedgerCbor(toCbor(Payload.encode({ transaction, evidence: [] }))))
  return is && known.verify(entry.by, is.message, entry.seal.signature) ? { transaction, atMs, id: is.id, author: entry.by, shown } : null
}
export interface Outcome {
  readonly ok: boolean
  /** `accepted`, or why not. */
  readonly code: string
  readonly stage: string
  /** It is refused for good, whatever comes after. */
  readonly lasts: boolean
  /** What it took. What it can take at most is `boundOf`. */
  readonly fuel: bigint
  readonly state: LedgerState
  readonly shown: { readonly above: Above; readonly witness: Uint8Array } | null
}
/** What the program tells of a payload before anything is looked up: the most it can count, and whose signatures it holds beside its author's, so whose keys a log needs to take it in. */
export function boundOf(rules: LedgerRules, payload: Uint8Array): { readonly fuel: bigint; readonly uses: NonNullable<BatchRun['bounds'][number]>['uses']; readonly signers: readonly Bytes32[] } {
  const [bound] = ledger.bound(contextOf(rules), [{ payload, seal: NOTHING }])
  if (!bound) throw new Error('world: bound')
  return { fuel: BigInt(bound.fuel), uses: bound.uses, signers: bound.signers }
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
  return part.rows.every(({ path, value }) => {
    const [, name, , key] = path, own = name?.kind === 'text' ? nameBelow(home.domainId, name.value) : null
    if (value === null || key?.kind !== 'bytes' || !own?.startsWith('account/')) return false
    const thing = fromHex(own.slice('account/'.length)), now = here.said(thing, key.value)
    return !!now && equalBytes(now, value) && toHex(encodeLedgerCbor(toCbor(path))) === toHex(encodeLedgerCbor(toCbor(toPathSteps(stateRowPath(home.domainId, thing, key.value)))))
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
