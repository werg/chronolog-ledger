import { readFileSync } from 'node:fs'
import {
  CHECKABLE_FUEL, contentRef, Definition, encodeBalance, equalBytes, ledgerConfig, Marked, mldsa65PublicKeyFromSeedSync, onceId, Payload, sha256, suppliedAsset, SupplyRecord, thingId, toHex, toPathSteps, Transaction, treeRowPath, txId, utf8,
  type AdmissionPolicy, type IntentBody, type LedgerConfig, type LedgerRules, type RowKey, type ShownFrom, type ShownPart,
} from '@chronolog-ledger/core'
import { contract } from '@chronolog-ledger/ledger-program/rust'
import { balanceKey, boundOf, enter, History, known, LedgerState, markKey, rulesOf, stateKey, stepEntered, topic, type Entered, type Outcome, type Row } from '@chronolog-ledger/ledger-program/world'
import type { Sum } from './accounts.js'
import { asset, type Asset, type AssetTerms } from './assets.js'
import { readLawsSpec, readVerdict, type CheckerVerdict, type CheckerVerdictText, type LawsSpec, type LawsSpecText } from './laws.js'
import { buildIntent, keySigner, signTransition, type IntentPlan, type LedgerId, type LedgerTerms, type Signer, type Thing } from './intent.js'

/**
 * What a suite may put in place of the usual, before it loads the tests that are to run so (`conformance/kit-parity.test.ts`): signers whose signatures the model
 * in Lean can check, and somebody who is told of all that ledgers here run.
 */
export const suite: { signer: (name: string) => Signer; ran: ((ledger: TestLedger, fact: Entered, evidence: readonly Uint8Array[], outcome: Outcome) => void) | null } = { signer: realSigner, ran: null }
/** A principal with a key from a fixed seed. For tests and examples only. */
export const testSigner = (name: string): Signer => suite.signer(name)
function realSigner(name: string): Signer {
  const seed = sha256(utf8('chronolog-ledger/test-signer/' + name))
  const publicKey = mldsa65PublicKeyFromSeedSync(seed)
  known.add(publicKey)
  return keySigner({ publicKey, signingSeed: seed })
}
/** A contract of `crates/contracts` with the name that a ledger has for it. */
export function program(name: string): { readonly id: Uint8Array; readonly bytes: Uint8Array } {
  const bytes = contract(name)
  return { id: contentRef(bytes), bytes }
}
/** What `proved/build.sh` wrote down: the fund's law, the fund's own part, and what the law's checker said of each contract. */
interface Proved { readonly shell: string; readonly law: LawsSpecText; readonly verdicts: Readonly<Record<string, CheckerVerdictText>> }
const proved = (file: string): Uint8Array => new Uint8Array(readFileSync(new URL(`./proved/${file}`, import.meta.url)))
/** The fund (`crates/contracts/fund`) with a strategy that is proved to keep its law. Chronolog Rattle made it, so it lies in `proved` as it is, with its law and the verdict. */
export function provedFund(name: string): { readonly id: Uint8Array; readonly bytes: Uint8Array; readonly law: LawsSpec; readonly verdict: CheckerVerdict } {
  const { shell, law, verdicts } = JSON.parse(new TextDecoder().decode(proved('fund.json'))) as Proved, bytes = proved(`fund-${name}.wasm`), id = contentRef(bytes), verdict = readVerdict(verdicts[name]!)
  if (toHex(sha256(contract('fund'))) !== shell || !equalBytes(verdict.module, id)) throw new Error('packages/kit/src/proved is of another crates/contracts/fund: run its build.sh')
  return { id, bytes, law: readLawsSpec(law), verdict }
}

/** What a ledger starts from. */
export interface Start {
  readonly programs?: readonly Uint8Array[]
  readonly assets?: readonly Asset[]
  readonly things?: readonly (Thing & { readonly state?: readonly (readonly [key: Uint8Array, value: Uint8Array])[] })[]
  /** So much of an asset, or one `unit` of a collection. */
  readonly accounts?: readonly (Sum & { readonly owner: Uint8Array; readonly unit?: Uint8Array })[]
}
const NO_KEY = new Uint8Array()
/** Its rows, as the rules would write them. Whether anybody may start a ledger so is another matter (`conformance/genesis.test.ts`). */
export function startRows({ programs = [], assets = [], things = [], accounts = [] }: Start): Row[] {
  const supply = new Map(assets.map(a => [toHex(a.resourceId), 0n]))
  for (const { resourceId, amount } of accounts) supply.set(toHex(resourceId), (supply.get(toHex(resourceId)) ?? 0n) + amount)
  return [
    ...programs.map((p): Row => [topic('program', contentRef(p)), 'programs', NO_KEY, p]),
    ...assets.map((a): Row => [topic('asset', a.resourceId), 'definitions', NO_KEY, Definition.encode(a.definition)]),
    ...assets.map(({ resourceId }): Row => { const n = supply.get(toHex(resourceId))!; return [topic('supply', resourceId), 'supply', NO_KEY, SupplyRecord.encode({ totalMinted: n, totalBurned: 0n, circulating: n })] }),
    ...things.flatMap((t): Row[] => [[...stateKey(t.thing, NO_KEY), t.program], ...(t.state ?? []).map(([key, value]): Row => [...stateKey(t.thing, key), value])]),
    ...accounts.map((a): Row => [...balanceKey(a.owner, suppliedAsset({ resourceId: a.resourceId, unit: a.unit ?? null })), encodeBalance(a.amount)]),
    ...accounts.flatMap(({ resourceId, unit }): Row[] => unit ? [[...markKey(topic('supply', resourceId), { kind: 'unit', unit }), Marked.encode({ txId: new Uint8Array(32) })]] : []),
  ]
}

/** The ledger `TestLedger` is. */
export const TEST_LEDGER: LedgerTerms = { logId: sha256(utf8('test-log')), domainId: 'ledger', maxFuel: 10_000_000n }
export interface TestResult extends Outcome {
  /** The things that began, in the order of the asks. */
  readonly things: readonly Uint8Array[]
}

/** A ledger in memory that runs the program of a replica, one transaction at a time. */
export class TestLedger {
  ref: LedgerTerms
  now = 1000n
  state: LedgerState
  /** What it started from, and the state that is. */
  readonly start: { readonly from: Start; readonly state: LedgerState }
  programs: 'open' | 'genesis' = 'genesis'
  admission: AdmissionPolicy | null = null
  private count = 0
  /** Who enters what is run from now on, and so signs by that. */
  private author: Signer | undefined
  entering(author: Signer): this {
    this.author = author
    this.ref = { ...this.ref, author: author.principalId }
    return this
  }

  constructor(readonly signers: Signer[], start: Start = {}, ref: LedgerId & { readonly maxFuel?: bigint } = TEST_LEDGER) {
    this.ref = { maxFuel: TEST_LEDGER.maxFuel, ...ref }
    this.state = LedgerState.from(startRows(start))
    this.start = { from: start, state: this.state }
  }
  asset(issuer: Signer | Uint8Array, name: string, more: Partial<AssetTerms> = {}): Asset { return asset(this.ref, issuer instanceof Uint8Array ? issuer : issuer.principalId, { name, ...more }) }
  /** Its history, when others check it (`checkable`). */
  history: History | null = null
  private home: LedgerConfig['checkable'] = null
  private config(more: Partial<LedgerConfig> = {}): LedgerConfig { return ledgerConfig({ maxFuel: this.ref.maxFuel, programs: this.programs, checkable: this.home, admission: this.admission, ...more }) }
  get rules(): LedgerRules { return this.history?.rules ?? rulesOf(this.ref, this.config()) }
  /** From now on this ledger follows rules others can check, and remembers its steps. `home` has the vault. */
  checkable(home: TestLedger, homeSource: string | null = 'home', more: Partial<LedgerConfig> = {}): LedgerRules {
    this.home = { home: { logId: home.ref.logId, domainId: home.ref.domainId, source: homeSource } }
    if (this.ref.maxFuel > CHECKABLE_FUEL) this.ref = { ...this.ref, maxFuel: CHECKABLE_FUEL }
    const rules = rulesOf(this.ref, this.config(more))
    // Each of its steps shows who entered it
    if (!this.author) this.entering(this.signers[0]!)
    this.history = new History(rules, this.state, this.now, () => home.state)
    return rules
  }
  /** A plan that does not say what it carries out once is a new one each time. */
  private once(plan: IntentPlan): IntentPlan { return { ...plan, once: { id: onceId(null, sha256(utf8('once ' + ++this.count)).slice(4)), ...plan.once } } }
  private signed(ref: LedgerTerms, wanted: IntentPlan) {
    const plan = this.once(wanted)
    return signTransition(ref, plan, this.signers, buildIntent(ref, plan, (this.author ?? this.signers[0])?.principalId))
  }
  /** A plan as the transaction it makes, what shows its findings, and what Chronolog shows it. */
  sign(plan: IntentPlan): { readonly transaction: Transaction; readonly evidence: readonly Uint8Array[]; readonly shown: readonly ShownPart[] } {
    const { evidence, ...transaction } = this.signed(this.ref, plan)
    return { transaction, evidence, shown: plan.shown ?? [] }
  }
  transaction(plan: IntentPlan): Transaction { return this.sign(plan).transaction }
  /** A plan as somebody asks for it elsewhere: no entry of this ledger brings it, so all signatures are in it. */
  request(plan: IntentPlan): Transaction {
    const { evidence: _, ...transaction } = this.signed({ ...this.ref, author: null }, plan)
    return transaction
  }
  /** Run a transaction, by itself or as this ledger's next step, without keeping the state. */
  run(transaction: Transaction, evidence: readonly Uint8Array[] = [], step = false, shown: readonly ShownPart[] = []): TestResult {
    // Whoever signed it beside is not the one to enter it: somebody without a part in it is
    const { intent: { body, signatures } } = transaction, author = this.author, place = author ? body.signers.findIndex(who => equalBytes(who, author.principalId)) : -1
    const by = signatures[place] ? this.signers.find(s => !body.signers.some(who => equalBytes(who, s.principalId))) : author
    const atMs = this.now, bytes = Transaction.encode(transaction), id = sha256(utf8('entry ' + ++this.count)), tx = txId(body)
    const entry = step && this.history ? enter(this.ref, bytes, by!, atMs) : null
    const fact = entry ? stepEntered(this.rules, { transaction: bytes, atMs, entry, shown })! : { id, atMs, transaction: bytes, author: by?.principalId, shown }
    const r = entry ? this.history!.add(transaction, { atMs, entry, shown }, evidence) : this.state.run(this.rules, fact, evidence)
    suite.ran?.(this, fact, evidence, r)
    return { ...r, things: r.ok ? body.asks.flatMap((a, i) => a.thing ? [] : [thingId(tx, i)]) : [] }
  }
  /** Run a plan without keeping its result. */
  try(plan: IntentPlan): TestResult {
    const { transaction, evidence, shown } = this.sign(plan)
    return this.run(transaction, evidence, false, shown)
  }
  /** Run a transaction and keep its state; throws the refusal code. The things that began. */
  submit(transaction: Transaction, evidence: readonly Uint8Array[] = [], shown: readonly ShownPart[] = []): readonly Uint8Array[] {
    const r = this.run(transaction, evidence, true, shown)
    if (!r.ok) throw new Error(r.code)
    this.state = r.state
    return r.things
  }
  /** The same with a plan. */
  apply(plan: IntentPlan): readonly Uint8Array[] {
    const { transaction, evidence, shown } = this.sign(plan)
    return this.submit(transaction, evidence, shown)
  }
  bound(payload: Uint8Array): bigint { return boundOf(this.rules, payload).fuel }
  /** Whose signatures a plan brings beside that of who enters it, by names in hex. */
  signersOf(plan: IntentPlan): string[] {
    const { transaction, evidence } = this.sign(plan)
    return boundOf(this.rules, Payload.encode({ transaction: Transaction.encode(transaction), evidence })).signers.map(toHex)
  }
  /**
   * Build a `ShownPart` representing rows of this ledger's state, as Chronolog's checked `shown` passes them to a reading ledger.
   * `of`: a source name (`string`), `null` (nobody's word, e.g. a closed vault), or `undefined` (this ledger introducing itself).
   */
  show(rows: readonly RowKey[], options: { readonly as?: string | null; readonly throughMs?: bigint; readonly state?: LedgerState } = {}): ShownPart {
    const at = options.state ?? this.state
    const of: ShownFrom = options.as === null ? { kind: 'none' } : typeof options.as === 'string' ? { kind: 'source', name: options.as } : { kind: 'log', logId: this.ref.logId, domainId: this.ref.domainId }
    return {
      of,
      root: at.root,
      throughMs: of.kind === 'none' ? null : (options.throughMs ?? this.now),
      rows: rows.map(key => ({ path: toPathSteps(treeRowPath(key)), value: at.row(key), taken: null })),
    }
  }
  balance(who: Pick<Signer, 'principalId'> | Uint8Array, { resourceId }: Pick<Asset, 'resourceId'>): bigint { return this.state.balance(who instanceof Uint8Array ? who : who.principalId, resourceId) }
  /** The refusal code of a plan, or `accepted`. */
  outcome(plan: IntentPlan): string { return this.try(plan).code }
}

/** The body of a plan as a wallet would make it, with an `once` where the plan has none. */
export const draft = (ledger: LedgerId, plan: IntentPlan): IntentBody => buildIntent(ledger, { ...plan, once: { id: onceId(null, new Uint8Array(28)), ...plan.once } })
