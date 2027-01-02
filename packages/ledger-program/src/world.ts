import { readFileSync } from 'node:fs'
import { BATCH_LIMITS, preloadStateTree, type BatchChanges } from '@chronolog/peer-session'
import type { Path } from '@chronolog/peer-session/canonical'
import {
  loadBatchProgram, Tree,
  type BatchFact, type BatchHost, type BatchNode, type BatchOutcome, type BatchProgram, type BatchRun, type BatchTopicState,
} from '@chronolog/peer-session/testing'
import {
  array, balanceKey, BOOK_QUESTIONS, bookOfDigest, bookTopicsAsked, bytes, Carried, carriedHash, CHECKABLE_FUEL, codec, contentRef, decodeBalance, decodeBookAnswers, decodeLedgerCbor, decodeRulesAnswers,
  encodeBookQuestions, encodeGenesis, encodeLedgerCbor, encodeRulesQuestions, equalBytes, expectTag, fromHex, fromPathSteps, Keys, markKey, MAX_CBOR_BYTES, Payload, RULES_QUESTIONS,
  RulesConfig, rulesTopicsAsked, RulesToBook, stateKey, StepInput, stepInputHash, stepPath, stepsRoot, SupplyRecord, text, toCbor, toHex, topic, topicIn, toPathSteps, treeRowPath, TopicUse,
  type Above, type BookOf, type BookQuestion, type Bytes32, type Claim, type Evidence, type LedgerRules, type NeedsBelow, type RowKey, type RulesQuestion, type ShownPart, type StepLeaf, topicUse,
} from '@chronolog-ledger/core'
import { buildModule, contract, contracts } from './rust.js'

/**
 * Ledgers in memory, for suites, for demos and for whoever checks a history: the very modules, run by Chronolog's runner. Node only.
 */

/** The keys of all whose signatures ledgers here can check, as a log has those of its people. */
export const known = new Keys()

const load = async (wasm: Uint8Array): Promise<BatchProgram> => loadBatchProgram(toHex(contentRef(wasm)), wasm, BATCH_LIMITS)
const moduleOf = (name: string) => load(new Uint8Array(readFileSync(buildModule('rules', name))))
/** `writer` stands where the rules stand and does what it is told (`crates/rules/writer`). */
await preloadStateTree()
const [stock, theBook, writer, ...theirs] = await Promise.all([moduleOf('rules-module'), moduleOf('book-module'), moduleOf('rules-writer'), ...contracts().map(name => load(contract(name)))])
/** The stock rules, and the money book that they ask. */
export const MODULE: Bytes32 = fromHex(stock.module), BOOK_MODULE: Bytes32 = fromHex(theBook.module)

const programs = new Map([stock, theBook, ...theirs].map(p => [p.module, p]))
/** Another module that ledgers here can run. */
export async function declareProgram(wasm: Uint8Array): Promise<Bytes32> {
  const id = contentRef(wasm)
  if (!programs.has(toHex(id))) programs.set(toHex(id), await load(wasm))
  return id
}
const programOf = (module: Bytes32): BatchProgram => {
  const program = programs.get(toHex(module))
  if (!program) throw new Error('world: no such module here')
  return program
}

/** The parts of all states, by their hashes: a state here is only what leads to them. */
const nodes = new Map<string, BatchNode>()
const keep = (made: readonly BatchNode[]) => { for (const node of made) nodes.set(node.prepared.hash, node) }
export const host: BatchHost = { key: by => known.of(by), node: part => nodes.get(part.hash) ?? null, program: module => programs.get(module) ?? null }

const NOTHING: Uint8Array = new Uint8Array(), NOBODY: Bytes32 = new Uint8Array(32), BOOK = 'book'
type Place = Pick<LedgerRules, 'logId' | 'domainId'>
const contextOf = ({ logId, domainId, config = NOTHING }: Place & { readonly config?: Uint8Array }, creator = NOBODY) => ({ config, place: { log: logId, domain: domainId, creator } })
export const bookOfRules = ({ logId, domainId, config }: LedgerRules): BookOf => {
  const { book, bookConfig } = RulesConfig.decode(config)
  return { logId, domainId, program: book, config: bookConfig }
}
export const rulesOf = ({ logId, domainId }: Place, config: RulesConfig, module: Bytes32 = MODULE): LedgerRules => ({ logId, domainId, config: RulesConfig.encode(config), module })

/** What a program says that it needs to be asked this (`LogSession.boundBelow`). */
export function needsOf(place: Place, { program, config, input }: { readonly program: Bytes32; readonly config: Uint8Array; readonly input: Uint8Array }): { readonly fuel: number } & NeedsBelow {
  const needs = needsIfAny(place, { program, config, input })
  if (!needs) throw new RangeError('world: a program that comes to no end with this')
  return needs
}
function needsIfAny(place: Place, { program, config, input }: Parameters<typeof needsOf>[1]): ReturnType<typeof needsOf> | null {
  const needs = programOf(program).needs(contextOf({ ...place, config }), input)
  return needs && { fuel: needs.fuel, uses: needs.uses.map(topicUse), signers: [...needs.signers] }
}
type Bound = NonNullable<BatchRun['bounds'][number]>
/** What an entry's bytes tell of it. */
export function boundOf(rules: LedgerRules, payload: Uint8Array): Omit<Bound, 'fuel'> & { readonly fuel: bigint } {
  const [bound] = programOf(rules.module).bound(contextOf(rules), [{ payload, seal: NOTHING }])
  if (!bound) throw new RangeError('world: the rules come to no end with this')
  return { ...bound, fuel: BigInt(bound.fuel) }
}

export { balanceKey, markKey, stateKey, topic }
export type { RowKey }
export type Row = readonly [...RowKey, row: Uint8Array]
type Written = readonly [...RowKey, Uint8Array | null]
/** The writer's names for topics are these with `AT` in front. */
const ROWS = 'ledger/writer/1', AT = 'at/', NOWHERE = { logId: NOBODY, domainId: 'world' }, { id, raw, record, u64 } = codec
/** Which program an account has, in the table `program` and under no key: Chronolog's runner writes it, and no program can. */
export const ProgramRow = record({ program: id, config: raw, notice: u64 })
/** The row of the money book that stands from the ledger's beginning. */
export const bookRow = ({ book: program, bookConfig: config, noticeMs: notice }: RulesConfig): Row => [BOOK, 'program', NOTHING, ProgramRow.encode({ program, config, notice })]
export const programRow = (at: Bytes32, program: Bytes32, notice: bigint): Row => [topic('state', at), 'program', NOTHING, ProgramRow.encode({ program, config: NOTHING, notice })]
/** What the writer is told to ask the book, with all that Chronolog's runner has to know of it. */
const ToldBook = record({ book: record({ fuel: codec.u32, uses: codec.list(TopicUse), input: raw, program: id, signers: codec.list(id) }), given: raw })
/** The names of the rules' own topics are as the rules say them. All others are the book's, which stand below it. */
const inLedger = (name: string) => name === BOOK || name.startsWith('frozen/') ? name : name === '' ? BOOK : `${BOOK}/${name}`
const inBook = (name: string): string | null => name === BOOK ? '' : name.startsWith(BOOK + '/') ? name.slice(BOOK.length + 1) : null

/** An entry as a ledger here takes it. `content`: the programs that it declares, by their hashes. Only those can it ask, or have judge a step. */
export interface Entered {
  readonly payload: Uint8Array
  readonly id: Bytes32
  readonly atMs: bigint
  readonly content: readonly Bytes32[]
  readonly author?: Uint8Array | undefined
  readonly shown?: readonly ShownPart[] | undefined
}
const givenPart = ({ of, root, throughMs, rows, zk }: ShownPart): NonNullable<BatchFact['shown']>[number] => ({
  of: of.kind === 'none' ? null : of.kind === 'source' ? of.name : of.kind === 'self' ? ['self', of.domainId] : [of.logId, of.domainId],
  root,
  by: throughMs === null ? null : { throughMs: Number(throughMs), authorityMs: Number(throughMs), step: { number: 0, hash: toHex(NOBODY) }, weight: 1 },
  rows: rows.map(({ path, value, taken }) => {
    const isAmount = path.at(-1)?.kind === 'amount'
    return { path: fromPathSteps(path), found: value === null ? false : isAmount ? 'value' : 'bytes', value: value && isAmount ? decodeBalance(value) : value, taken: taken && fromPathSteps(taken) }
  }),
  ...(zk ? {
    zk: {
      verifier: zk.verifier,
      shape: zk.shape as NonNullable<NonNullable<BatchFact['shown']>[number]['zk']>['shape'],
      anchorPath: fromPathSteps(zk.anchorPath),
      depth: Number(zk.depth),
      listRoot: zk.listRoot,
      mark: zk.mark,
      scope: zk.scope,
      cohortsMask: zk.cohortsMask,
      validAtMinute: Number(zk.validAtMinute),
      secretBeforeMinute: Number(zk.secretBeforeMinute),
      memberSinceMaxMinute: Number(zk.memberSinceMaxMinute),
      least: zk.least,
      msgKind: Number(zk.msgKind),
      to: Number(zk.to),
      purpose: zk.purpose,
      taken: zk.taken ? fromPathSteps(zk.taken) : null,
    },
  } : {}),
})
const factOf = ({ payload, id, atMs, content, author, shown }: Entered): BatchFact => ({
  id, atMs: Number(atMs), payload, seal: NOTHING, content: content.map(toHex), ...(author ? { author } : {}), ...(shown?.length ? { shown: shown.map(givenPart) } : {}),
})

/* The tree of topics, as Chronolog has it (its `domain-tree.ts`): each topic hangs by its root under the parts of its name, and a map on the way is there as long as something lies below it. */

type Roots = ReadonlyMap<string, Bytes32>
type Edits = Parameters<Tree['with']>[0]
const partsOf = (name: string): string[] => [...name.split('/').filter(Boolean), '']
const waysTo = (path: Path): Path[] => path.slice(1).map((_, i) => path.slice(0, i + 1))
function edited(tree: Tree, edits: Edits): Tree {
  const next = tree.with(edits)
  if (!(next instanceof Tree)) throw new Error('world: a tree with something missing')
  return next
}
function treeOf<T>(topics: readonly (readonly [Path, Bytes32])[], use: (tree: Tree) => T): T {
  const maps = {}
  for (const [path] of topics) path.slice(0, -1).reduce<Record<string, object>>((at, part) => (at[String(part)] ??= {}) as Record<string, object>, maps)
  const empty = Tree.of(maps)
  try {
    const tree = edited(empty, topics.map(([path, known]) => ({ path, known, private: false })))
    try { return use(tree) } finally { tree.release() }
  } finally { empty.release() }
}
const branch = <T>(roots: Roots, use: (tree: Tree) => T): T => treeOf([...roots].map(([name, root]) => [partsOf(name), root]), use)

/** What shows that these topics have these roots in the book's branch, and what its root is once they have others: just what `Branch` of the watch looks at (`crates/contracts/watch/src/judge.rs`). */
function above(before: Roots, after: Roots, names: readonly string[]): Above {
  const topics = [...names].sort().map(name => ({ name, root: before.get(name) ?? null })), open: Tree[] = []
  const witness = branch(before, tree => tree.record(start => {
    let now = start
    const isThere = (path: Path) => { const at = now.get(path); return 'found' in at && at.found !== false }
    const edit = (...edits: Edits) => { open.push(now = edited(now, edits)) }
    for (const { name } of topics) if (waysTo(partsOf(name)).every(isThere)) isThere(partsOf(name))
    const changed = topics.filter(({ name, root }) => toHex(after.get(name) ?? NOTHING) !== toHex(root ?? NOTHING)).map(({ name }) => ({ path: partsOf(name), known: after.get(name) }))
    for (const { path, known } of changed) if (known) {
      for (const way of waysTo(path)) if (!isThere(way)) edit({ path: way, value: {} })
      edit({ path, known, private: false })
    }
    for (const { path, known } of changed) if (!known) {
      edit({ path, gone: true })
      for (const way of waysTo(path).reverse()) {
        const at = now.get(way)
        if (!('count' in at) || at.count > 0) break
        edit({ path: way, gone: true })
      }
    }
  }, { neighbours: true }))
  for (const tree of open) tree.release()
  return { topics, witness, keys: null }
}

/** What a step of the book needs for somebody else to run it again. */
export interface Shows { readonly above: Above; readonly witness: Uint8Array; readonly given: Uint8Array }
export interface Outcome {
  readonly ok: boolean
  readonly code: string
  readonly stage: string
  /** The topic whose program said no, if it wasn't the rules. */
  readonly at?: string | undefined
  readonly lasts: boolean
  readonly fuel: bigint
  readonly state: LedgerState
  /** Where it was asked for, and the book was asked. */
  readonly shows: Shows | null
}

/** One state of a ledger. */
export class LedgerState {
  private constructor(readonly domain: string, private readonly topics: ReadonlyMap<string, BatchTopicState>) {}

  /** What a ledger with these rules begins with, or why it doesn't. */
  static start(rules: LedgerRules, creator: Bytes32, genesis: Uint8Array): LedgerState | string {
    const began = programOf(rules.module).start(contextOf(rules, creator), genesis, host)
    if ('refused' in began) return began.refused
    keep(began.nodes)
    return new LedgerState(rules.domainId, new Map(began.topics.map(({ name, state }) => [name, state])))
  }
  static from(rules: LedgerRules, rows: readonly Row[] = []): LedgerState {
    const empty = LedgerState.start(rules, NOBODY, encodeGenesis({}))
    if (typeof empty === 'string') throw new Error('world: ' + empty)
    return empty.with(...rows)
  }
  /** The same with these rows put in or taken out, whatever they say. A contract begins with the row that says which program it has. */
  with(...rows: readonly Written[]): LedgerState {
    const begin = rows.filter(([name, table]) => table === 'program' && name !== BOOK), others = rows.filter(([, table]) => table !== 'program')
    let is: LedgerState = this
    if (begin.length) {
      const started = writer.start(contextOf(NOWHERE), encodeLedgerCbor(array(begin.map(([name, , , row]) => {
        const { program, config, notice } = ProgramRow.decode(row!)
        return array([text(name), bytes(program), bytes(config), toCbor(notice), bytes(NOTHING)])
      }))), host)
      if ('refused' in started) throw new Error('world: ' + started.refused)
      keep(started.nodes)
      is = new LedgerState(this.domain, new Map([...this.topics, ...started.topics.map(({ name, state }) => [inLedger(name), state] as const)]))
    }
    // The writer writes some hundred in one go
    for (let i = 0; i < others.length; i += 200) {
      const payload = encodeLedgerCbor(array(others.slice(i, i + 200).map(([name, table, key, row]) => array([text(AT + inLedger(name)), text(table), bytes(key), row ? bytes(row) : toCbor(null)]))))
      const { outcome, state } = is.named(name => AT + name).step(writer, contextOf(NOWHERE), { id: NOBODY, atMs: 0, payload, seal: NOTHING })
      if (outcome.code !== 'accepted') throw new Error('world: ' + outcome.code)
      is = state.named(name => name.slice(AT.length))
    }
    return is
  }

  private named(as: (name: string) => string): LedgerState { return new LedgerState(this.domain, new Map([...this.topics].map(([name, state]) => [as(name), state]))) }
  private step(program: BatchProgram, context: Parameters<BatchProgram['run']>[0], fact: BatchFact, shows = false): { readonly outcome: BatchOutcome; readonly state: LedgerState; readonly shows: Shows | null } {
    const bounds = program.bound(context, [fact]), names = bounds[0]?.uses.map(u => u.name) ?? []
    const done = program.run(context, {
      topics: names.map(name => ({ name, state: this.topics.get(name) ?? null })), sinceMs: 0, facts: [fact], bounds, ...(shows ? { trace: 'evidence', traceAt: BOOK, neighbours: true } : {}),
    }, host)
    keep(done.nodes)
    const topics = new Map(this.topics)
    done.states.forEach((is, i) => { if (is === 'unseen') throw new Error('world: a state that was given'); if (is) topics.set(names[i]!, is); else topics.delete(names[i]!) })
    const state = new LedgerState(this.domain, topics), trace = done.traces?.[0]
    return {
      outcome: done.outcomes[0]!, state,
      shows: trace?.topics && trace.witness ? { above: above(this.bookRoots, state.bookRoots, trace.topics), witness: trace.witness, given: trace.given?.each ?? NOTHING } : null,
    }
  }
  private outcome({ outcome: { code, stage, fuel, lasts, at }, state, shows }: ReturnType<LedgerState['step']>): Outcome {
    return { ok: code === 'accepted', code, stage, at, lasts: lasts === true, fuel: BigInt(fuel), state, shows }
  }
  /** One entry. `shows`: also what somebody else needs to run it again. */
  run(rules: LedgerRules, entry: Entered, shows = false): Outcome { return this.outcome(this.step(programOf(rules.module), contextOf(rules), factOf(entry), shows)) }
  /** What the book does with this, whatever rules there are: `given` is what those would hand down (`RulesToBook`). */
  runBook(book: BookOf, asked: Omit<Entered, 'payload'> & { readonly input: Uint8Array; readonly given: Uint8Array; readonly fuel?: number }, shows = false): Outcome {
    const { program, config } = book, { input, given } = asked
    // What asks for more than any step may take is refused for that, and whoever has to show so needs the book's own topic alone
    const needs = needsIfAny(book, { program, config, input }) ?? { fuel: Number(CHECKABLE_FUEL), uses: [], signers: [] }
    const payload = ToldBook.encode({ book: { program, input, ...needs, fuel: asked.fuel ?? needs.fuel }, given })
    return this.outcome(this.step(writer, contextOf({ logId: book.logId, domainId: book.domainId }), factOf({ ...asked, payload, content: [program, ...asked.content] }), shows))
  }

  /** What whoever is shown a step of the book, and has nothing else but the roots before it, finds that it comes to. Null: what is shown is no evidence for one. */
  judgeBook({ program, config, logId, domainId }: BookOf, { input, fuel, content, ...fact }: Omit<Entered, 'payload'> & { readonly input: Uint8Array; readonly fuel: number }, { above: { topics }, witness, given }: Shows): { readonly code: string; readonly stage: string; readonly root: Bytes32 } | null {
    const roots = new Map(this.bookRoots), verdict = programOf(program).judge(contextOf({ logId, domainId, config }), {
      topics: topics.map(({ name }) => { const root = roots.get(name); return root ? { name, root } : { name } }), fact: factOf({ ...fact, content, payload: input }), given: { each: given, fuel }, evidence: witness,
    }, host)
    if (verdict.says !== 'outcome') return null
    verdict.roots.forEach((root, i) => { if (root) roots.set(topics[i]!.name, root); else roots.delete(topics[i]!.name) })
    return { code: verdict.code, stage: verdict.stage, root: branch(roots, tree => tree.root) }
  }

  private get bookRoots(): Roots { return new Map([...this.topics].flatMap(([name, { root }]) => { const own = inBook(name); return own === null ? [] : [[own, root] as const] })) }
  private top: Bytes32 | undefined
  /** Of the ledger's whole domain, as its signers sign it. */
  get root(): Bytes32 { return this.top ??= treeOf([...this.topics].map(([name, { root }]) => [['tree', ...partsOf(topicIn(this.domain, name))], root]), tree => tree.root) }
  private bookTop: Bytes32 | undefined
  /** Of the book and everything below it, which is all that a vault goes by. */
  get bookRoot(): Bytes32 { return this.bookTop ??= branch(this.bookRoots, tree => tree.root) }

  private all: readonly Row[] | undefined
  /** All that stands in it, also which program a topic has. */
  get rows(): readonly Row[] {
    return this.all ??= [...this.topics].flatMap(([name, state]) => {
      const held = writer.held({ name: AT + name, state }, 0, host), own = inBook(name) || name
      const program: Row[] = held ? [[own, 'program', NOTHING, ProgramRow.encode({ program: fromHex(held.program), config: held.config, notice: BigInt(held.notice) })]] : []
      return [...program, ...expectTag(decodeLedgerCbor(writer.query(contextOf(NOWHERE), [{ name: AT + name, state }], ROWS, encodeLedgerCbor(text(AT + name)), host), MAX_CBOR_BYTES), 'array').items.map((row): Row => {
        const [table, key, value] = expectTag(row, 'array').items, blob = (v: typeof key) => expectTag(v!, 'bytes').value
        return [own, expectTag(table!, 'text').value, blob(key), blob(value)]
      })]
    })
  }
  private found: ReadonlyMap<string, Uint8Array> | undefined
  row([own, table, key]: RowKey): Uint8Array | null {
    const place = (name: string, of: string, at: Uint8Array) => [name, of, toHex(at)].join(' ')
    this.found ??= new Map(this.rows.map(([name, of, at, row]) => [place(name, of, at), row]))
    return this.found.get(place(own, table, key)) ?? null
  }
  private table<T>(name: string, key: (own: string, key: Uint8Array) => string, read: (row: Uint8Array) => T): ReadonlyMap<string, T> {
    return new Map(this.rows.filter(([, of]) => of === name).map(([own, , k, row]) => [key(own.slice(own.indexOf('/') + 1), k), read(row)]))
  }
  private held: ReadonlyMap<string, bigint> | undefined
  /** By owner and asset, in hex. */
  get balances(): ReadonlyMap<string, bigint> { return this.held ??= this.table('balances', (who, asset) => who + toHex(asset), decodeBalance) }
  get supply(): ReadonlyMap<string, SupplyRecord> { return this.table('supply', asset => asset, row => SupplyRecord.decode(row)) }
  balance(who: Uint8Array, asset: Uint8Array): bigint { return this.balances.get(toHex(who) + toHex(asset)) ?? 0n }
  /** What stands in the state of an account's program. */
  said(at: Uint8Array, key: Uint8Array): Uint8Array | null { return this.row(stateKey(at, key)) }
  /** Which program an account has. */
  programOf(at: Uint8Array): Uint8Array | null { const row = this.row([topic('state', at), 'program', NOTHING]); return row && ProgramRow.decode(row).program }

  /** As a session asks a ledger's programs (`LogSession.query`, `changes`). The book hears its own names for its topics. */
  askBook<const Q extends readonly BookQuestion[]>(rules: LedgerRules, questions: Q) {
    const topics = bookTopicsAsked(questions).map(name => ({ name, state: this.topics.get(inLedger(name)) ?? null })), book = bookOfRules(rules)
    return decodeBookAnswers(questions, programOf(book.program).query(contextOf(book), topics, BOOK_QUESTIONS, encodeBookQuestions(questions), host))
  }
  askRules<const Q extends readonly RulesQuestion[]>(rules: LedgerRules, questions: Q) {
    const topics = rulesTopicsAsked(questions).map(name => ({ name, state: this.topics.get(name) ?? null }))
    return decodeRulesAnswers(questions, programOf(rules.module).query(contextOf(rules), topics, RULES_QUESTIONS, encodeRulesQuestions(questions), host))
  }
  /** What is another than in `from`, in the words of `name`. An account's state only its program can tell of. */
  changes(rules: LedgerRules, from: LedgerState | null, name: string, take: (topic: string, part: BatchChanges) => void): void {
    const book = bookOfRules(rules)
    for (const full of new Set([...from?.topics.keys() ?? [], ...this.topics.keys()])) {
      const was = from?.topics.get(full) ?? null, state = this.topics.get(full) ?? null, own = inBook(full)
      if (toHex(was?.root ?? NOTHING) === toHex(state?.root ?? NOTHING) || own === '' || own?.startsWith('state/')) continue
      const [program, context] = own === null ? [programOf(rules.module), contextOf(rules)] : [programOf(book.program), contextOf(book)]
      program.changes(context, was, { name: own ?? full, state }, name, host, part => { take(own ?? full, part) })
    }
  }
}

/** Whether home can find out that what a step was shown is so, by its state `here` (`all_so_at_home` of the watch). Nothing of any other ledger is: home can't look it up. */
export function isSo(here: LedgerState, home: Place & { readonly source: string | null }, { of, rows, zk }: ShownPart): boolean {
  const ofHome = of.kind === 'log' ? equalBytes(of.logId, home.logId) && of.domainId === home.domainId : of.kind === 'source' && of.name === home.source
  // Only a contract's own rows: those are what the watch can be shown (`state_row_at`)
  const at = (row: ShownPart['rows'][number]) => here.rows.find(([own, table, key]) => table === 'state' && equalBytes(pathBytes(toPathSteps(treeRowPath(home.domainId, [own, table, key]))), pathBytes(row.path)))
  return ofHome && !zk && rows.length > 0 && rows.every(row => { const found = row.value && !row.taken && at(row); return !!found && equalBytes(found[3], row.value!) })
}
const pathBytes = (path: ShownPart['rows'][number]['path']) => encodeLedgerCbor(toCbor(path))

/** A step as whoever holds a ledger's history has it, and as `Evidence.Data` shows it. */
export interface HeldStep { readonly input: Uint8Array; readonly after: Bytes32; readonly clockMs: bigint; readonly keysHash: Bytes32 | null }
export const stepLeaf = (s: HeldStep): StepLeaf => ({ ...s, input: stepInputHash(s.input) })

/** What the money book of a ledger did that others check, step by step (Spec 07 §3.1), and what shows it to them. `here`: home as it stands. */
export class History {
  readonly book: BookOf
  /** The state after each step; the first is the one before any. */
  readonly states: LedgerState[]
  readonly steps: HeldStep[] = []
  private readonly shown: Shows[] = []
  constructor(readonly rules: LedgerRules, start: LedgerState, private readonly here: () => LedgerState) {
    this.book = bookOfRules(rules)
    this.states = [start]
  }
  get state(): LedgerState { return this.states.at(-1)! }

  /** One more entry, which is a step if it counts. */
  add(entry: Entered): Outcome {
    const { home } = RulesConfig.decode(this.rules.config), r = this.state.run(this.rules, entry, true), { atMs, shown = [] } = entry
    // Whoever knows home takes in nothing that isn't so there
    if (r.ok && home && !shown.every(part => isSo(this.here(), home, part))) return { ...r, ok: false, code: 'import:not_so', state: this.state, shows: null }
    if (!r.ok) return r
    const content = entry.content.filter(x => !equalBytes(x, this.book.program))
    const { fuel, input: asked } = Payload.decode(entry.payload).book, input = StepInput.encode({ atMs, fuel, given: r.shows!.given, input: asked, shown: [...shown], content: [...content] })
    this.steps.push({ input, after: r.state.bookRoot, clockMs: atMs, keysHash: null })
    this.shown.push(r.shows!)
    this.states.push(r.state)
    return r
  }

  /** `fromMs`: up to when the state after `first` steps was said to have everything (`Tip.throughMs`). */
  claim(first: number, end: number, fromMs: bigint, throughMs: bigint): Claim {
    return {
      book: bookOfDigest(this.book), from: this.states[first]!.bookRoot, fromMs, to: this.states[end]!.bookRoot, throughMs,
      count: BigInt(end - first), steps: stepsRoot(this.steps.slice(first, end).map(stepLeaf)),
    }
  }
  private base(claim: Claim): number {
    const first = this.states.findIndex(s => equalBytes(s.bookRoot, claim.from))
    if (first < 0 || first + Number(claim.count) >= this.states.length) throw new TypeError('history: not from a state it holds')
    return first
  }
  private of(claim: Claim) { const first = this.base(claim); return this.steps.slice(first, first + Number(claim.count)) }

  showData(claim: Claim): Evidence { return { kind: 'data', steps: this.of(claim) } }
  showStep(claim: Claim, index: number): Evidence {
    const steps = this.of(claim), leaves = steps.map(stepLeaf), { input, after, clockMs } = steps[index]!, { above, witness } = this.shown[this.base(claim) + index]!
    const before = index === 0 ? null : { ...leaves[index - 1]!, path: stepPath(leaves, index - 1) }
    return { kind: 'step', bookOf: this.book, input, after, clockMs, path: stepPath(leaves, index), before, above, witness, editKeys: null, committed: null }
  }
  /** That the book refuses at the claim's end what home was asked for. Null: it doesn't. */
  showRefused(claim: Claim, carried: Uint8Array): Evidence | null {
    const { input, signatures, content } = Carried.decode(carried), at = this.states[this.base(claim) + Number(claim.count)]!
    const r = at.runBook(this.book, { input, given: RulesToBook.encode({ changes: [], signatures, checkFreezes: [] }), id: carriedHash(carried), atMs: claim.throughMs, content }, true)
    return r.ok || !r.shows ? null : { kind: 'refused', bookOf: this.book, above: r.shows.above, carried, witness: r.shows.witness }
  }
}

/** The first step of a claim that isn't one, for whoever holds the state it begins from. Null: all of them hold. `here`: home, if the ledger is shown something of it. */
export function firstFalseStep(rules: LedgerRules, start: LedgerState, claim: Claim, steps: readonly HeldStep[], here: LedgerState): number | null {
  const { home } = RulesConfig.decode(rules.config), book = bookOfRules(rules)
  let state = start, clockMs = claim.fromMs
  for (const [i, { input, after, clockMs: next }] of steps.entries()) {
    let s: StepInput
    try { s = StepInput.decode(input) } catch { return i }
    if (home && !s.shown.every(part => isSo(here, home, part)) || s.atMs < clockMs || s.atMs > claim.throughMs || next !== s.atMs) return i
    const r = state.runBook(book, { input: s.input, fuel: s.fuel, given: s.given, id: stepInputHash(input), atMs: s.atMs, shown: s.shown, content: s.content })
    if (!r.ok || !equalBytes(r.state.bookRoot, after) || i === steps.length - 1 && !equalBytes(after, claim.to)) return i
    state = r.state
    clockMs = next
  }
  return null
}
