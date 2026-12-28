import {
  branchRowPath, contentRef, DEFAULT_NOTICE_MS, Definition, EMPTY_OWN, encodeBalance, Marked, mldsa65PublicKeyFromSeedSync, onceId, rulesConfig, sha256, suppliedAsset, SupplyRecord, toHex, toPathSteps, treeRowPath, utf8,
  type LedgerRules, type RowKey, type RulesConfig, type ShownFrom, type ShownPart,
} from '@chronolog-ledger/core'
import { contract } from '@chronolog-ledger/ledger-program/rust'
import {
  balanceKey, BOOK_MODULE, boundOf, History, known, LedgerState, markKey, MODULE, needsOf, programRow, rulesOf, stateKey, topic, type Entered, type Outcome, type Row,
} from '@chronolog-ledger/ledger-program/world'
import type { Sum } from './accounts.js'
import { asset, type Asset, type AssetTerms } from './assets.js'
import { belowOf,
  begun, bookAsked, contentOf, drawUp, entryPayload, keySigner, signDrawn,
  type Drawn, type IntentPlan, type LedgerId, type LedgerTerms, type NeedsOf, type SignedEntry, type Signer, type Contract,
} from './intent.js'

/** Somebody who is told of all that ledgers here run (`conformance/kit-parity.test.ts`). */
export const suite: { ran: ((ledger: TestLedger, fact: Entered, outcome: Outcome) => void) | null } = { ran: null }

/** A principal with a key from a fixed seed. For tests and examples only. */
export function testSigner(name: string): Signer {
  const seed = sha256(utf8('chronolog-ledger/test-signer/' + name))
  const publicKey = mldsa65PublicKeyFromSeedSync(seed)
  known.add(publicKey)
  return keySigner({ publicKey, signingSeed: seed })
}

/** A contract of `crates`, with the content hash that Chronolog names it by. */
export function program(name: string): { readonly id: Uint8Array; readonly bytes: Uint8Array } {
  const bytes = contract(name)
  return { id: contentRef(bytes), bytes }
}

/** What a ledger starts from. */
export interface Start {
  readonly assets?: readonly Asset[]
  /** Accounts that have their program already, with what it keeps. */
  readonly standing?: readonly (Contract & { readonly state?: readonly (readonly [key: Uint8Array, value: Uint8Array])[] })[]
  /** So much of an asset, or one `unit` of a collection. */
  readonly accounts?: readonly (Sum & { readonly owner: Uint8Array; readonly unit?: Uint8Array })[]
}

const NO_KEY = new Uint8Array()
export function startRows({ assets = [], accounts = [], standing = [] }: Start): Row[] {
  const supply = new Map(assets.map(a => [toHex(a.resourceId), 0n]))
  for (const { resourceId, amount } of accounts) supply.set(toHex(resourceId), (supply.get(toHex(resourceId)) ?? 0n) + amount)
  return [
    ...assets.map((a): Row => [topic('asset', a.resourceId), 'definitions', NO_KEY, Definition.encode(a.definition)]),
    ...assets.map(({ resourceId }): Row => {
      const n = supply.get(toHex(resourceId))!
      return [topic('supply', resourceId), 'supply', NO_KEY, SupplyRecord.encode({ totalMinted: n, totalBurned: 0n, circulating: n })]
    }),
    ...accounts.map((a): Row => [...balanceKey(a.owner, suppliedAsset({ resourceId: a.resourceId, unit: a.unit ?? null })), encodeBalance(a.amount)]),
    ...accounts.flatMap(({ resourceId, unit }): Row[] => unit ? [[...markKey(topic('supply', resourceId), { kind: 'unit', unit }), Marked.encode({ txId: new Uint8Array(32) })]] : []),
    ...standing.flatMap(({ at, program, state = [] }): Row[] => [programRow(at, program, DEFAULT_NOTICE_MS), ...state.map(([key, value]): Row => [...stateKey(at, key), value])]),
  ]
}

export interface TestResult extends Outcome {
  /** The accounts that began, in the order of their asks. */
  readonly begun: readonly Uint8Array[]
}
/** An entry as a ledger takes it, with all that it was made of. */
export interface TestEntry extends SignedEntry { readonly payload: Uint8Array; readonly shown: readonly ShownPart[] }

const PLACE: LedgerId = { logId: sha256(utf8('test-log')), domainId: 'ledger' }
/** What the rules of a ledger allow, and which book they ask, as `LedgerSession.terms` tells it. */
const termsOf = (place: LedgerId, config: RulesConfig): LedgerTerms => ({ logId: place.logId, domainId: place.domainId, maxFuel: config.maxFuel, book: { program: config.book, config: config.bookConfig } })
const configOf = (more: Partial<Parameters<typeof rulesConfig>[0]> = {}): RulesConfig => rulesConfig({ book: BOOK_MODULE, maxFuel: 800_000n, ...more })
export const TEST_LEDGER: LedgerTerms = termsOf(PLACE, configOf())

/** A ledger in memory. It takes entries in the order they come, one at a time. */
export class TestLedger {
  now = 1000n
  state: LedgerState
  readonly start: { readonly from: Start; readonly state: LedgerState }
  private config: RulesConfig
  private count = 0
  private author: Signer | undefined

  constructor(readonly signers: Signer[], start: Start = {}, private readonly place: LedgerId = PLACE, readonly module: Uint8Array = MODULE) {
    this.config = configOf()
    this.state = LedgerState.from(this.rules, startRows(start))
    this.start = { from: start, state: this.state }
  }
  /** `author` enters everything from now on. */
  entering(author: Signer): this { this.author = author; return this }
  get ref(): LedgerTerms { return { ...termsOf(this.place, this.config), author: this.author?.principalId ?? null } }
  get rules(): LedgerRules { return rulesOf(this.place, this.config, this.module) }
  readonly needs: NeedsOf = below => needsOf(this.place, below)

  asset(issuer: Signer | Uint8Array, name: string, more: Partial<AssetTerms> = {}): Asset {
    return asset(this.ref, issuer instanceof Uint8Array ? issuer : issuer.principalId, { name, ...more })
  }

  /** Its history, when others check it (`checkable`). */
  history: History | null = null
  /** From now on this ledger follows rules that others can check, and remembers its steps. `home` has the vault, and `source` is what it is called here (`Home`). */
  checkable(home: TestLedger, source: string | null = 'home'): LedgerRules {
    if (this.state !== this.start.state) throw new Error('testing: others check a ledger from its beginning')
    this.config = configOf({ home: { logId: home.place.logId, domainId: home.place.domainId, source } })
    this.state = LedgerState.from(this.rules, startRows(this.start.from))
    if (!this.author) this.entering(this.signers[0]!)
    this.history = new History(this.rules, this.state, this.now, () => home.state)
    return this.rules
  }

  /** The deal of a plan, with an `once` where it has none. */
  draw(plan: IntentPlan): Drawn {
    return drawUp(this.ref, { ...plan, once: { id: onceId(null, sha256(utf8('once ' + ++this.count)).slice(4)), ...plan.once } }, this.needs, (this.author ?? this.signers[0])?.principalId)
  }
  sign(plan: IntentPlan): TestEntry { return this.entry(signDrawn(this.ref, this.draw(plan), this.signers), plan.shown) }
  /** The entry that this makes, whoever signed it. */
  entry(signed: SignedEntry, shown: readonly ShownPart[] = []): TestEntry {
    const book = bookAsked(this.ref, signed)
    return { ...signed, payload: entryPayload(this.ref, signed, book, this.needs(book)), shown }
  }
  /** `step`: it is one of the ledger's history if it counts. */
  run(entry: TestEntry, step = false): TestResult {
    const { payload, shown } = entry
    const fact: Entered = { payload, shown, id: sha256(utf8('entry ' + ++this.count)), atMs: this.now, author: this.author?.principalId, content: contentOf(this.ref, entry) }
    const r = step && this.history ? this.history.add(fact) : this.state.run(this.rules, fact)
    suite.ran?.(this, fact, r)
    return { ...r, begun: r.ok ? begun(entry) : [] }
  }
  /** What a plan would do. Nothing of it stays. */
  try(plan: IntentPlan): TestResult { return this.run(this.sign(plan)) }
  /** Enter it for good. It throws the code of a refusal, and gives the accounts that began. */
  submit(entry: TestEntry): readonly Uint8Array[] {
    const r = this.run(entry, true)
    if (!r.ok) throw new Error(r.code)
    this.state = r.state
    return r.begun
  }
  apply(plan: IntentPlan): readonly Uint8Array[] { return this.submit(this.sign(plan)) }
  /** The code of a deal that somebody made by hand, signed by all it names. */
  enters(what: Pick<Drawn, 'deal'> & Partial<Drawn>, keeps = false): string {
    const needs = what.deal.asks.map(a => this.needs(belowOf(a)))
    const drawn: Drawn = { own: EMPTY_OWN, brings: [], statements: [], content: what.deal.asks.map(a => a.program), needs: needs.map(({ uses, signers }) => ({ uses: [...uses], signers: [...signers] })), ...what }
    const r = this.run(this.entry(signDrawn(this.ref, drawn, this.signers)), keeps)
    if (keeps && r.ok) this.state = r.state
    return r.code
  }

  bound(payload: Uint8Array): bigint { return boundOf(this.rules, payload).fuel }
  /** Whose signatures a plan brings, by hex. */
  signersOf(plan: IntentPlan): string[] { return boundOf(this.rules, this.sign(plan).payload).signers.map(toHex) }

  /** Rows of it as Chronolog shows them to another ledger: as one of its sources (`as`), or by this ledger's own name. Null: on nobody's word. With `book` out of the money book's own branch, whose root is all that a thing which checks steps vouches for. */
  show(rows: readonly RowKey[], { as, book = false, throughMs = this.now, state = this.state }: { readonly as?: string | null; readonly book?: boolean; readonly throughMs?: bigint; readonly state?: LedgerState } = {}): ShownPart {
    const { logId, domainId } = this.place, of: ShownFrom = as === null ? { kind: 'none' } : as === undefined ? { kind: 'log', logId, domainId } : { kind: 'source', name: as }
    return {
      of, root: book ? state.bookRoot : state.root, throughMs: as === null ? null : throughMs,
      rows: rows.map(key => ({ path: toPathSteps(book ? branchRowPath(key) : treeRowPath(domainId, key)), value: state.row(key), taken: null })),
    }
  }

  balance(who: Pick<Signer, 'principalId'> | Uint8Array, { resourceId }: Pick<Asset, 'resourceId'>): bigint {
    return this.state.balance(who instanceof Uint8Array ? who : who.principalId, resourceId)
  }

  /** The refusal code of a plan, or `accepted`. */
  outcome(plan: IntentPlan): string { return this.try(plan).code }
}
