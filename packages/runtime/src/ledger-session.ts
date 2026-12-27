/**
 * The ledger on a Chronolog page log: a thin layer over `LogSession`, whether this process holds the
 * replica itself (`openLedger`) or an app's page does (`LedgerSession.on`, its application session). Chronolog orders the
 * entries, authenticates authors, folds, decides finality and checkpoints the log. The ledger contributes one
 * program, a WebAssembly module that the log's binding names and that runs on every device
 * (docs/specs/11-BATCH-PROGRAMS.md). It holds the rules and reads its own tables; whoever wants to know something asks it.
 *
 * Any program that the log's authority binds is run, whoever wrote it. This layer speaks with it through the
 * interfaces it names (`ledger/read/1`, `ledger/rows/1`, `ledger/transaction/1`) and knows nothing of how its
 * state is laid out.
 *
 * Writes apply provisionally at once (`submit` returns the provisional outcome); finality is opt-in
 * (`status`, `readFinal`). Replicas sync peer to peer (`reconcilePeerSessions`).
 */
import {
  BATCH_LIMITS, batchConfig, proposalIdOf, putGenesis, sequenceBatchDigest,
  type AuthorityAssertion, type BindRegister, type DomainLogGenesis, type FinalCut, type LogApplicationSession, type LogSession, type LogSessionSnapshot, type SignerChange,
} from '@chronolog/peer-session'
import type { ShownWithKeys } from '@chronolog/peer-session/log-service'
import type { ContentAddressedStore } from '@chronolog/peer-session/kernel'
import { goesOnFrom, sourceValue, type SourceRule } from '@chronolog/peer-session/shown'
import { showsOf } from './shows.js'
import {
  CHECKABLE_FUEL, decodeAnswers, encodeGenesis, encodeQuestions, equalBytes, fromHex, LEDGER_QUESTIONS, ledgerConfig, LedgerConfig, MAX_PART_BYTES, Payload, principalId, modulesAsked, rulesHash, SignedStatement, toHex, topic,
  topicIn, topicsAsked, Transaction, TransitionIntent, txId,
  type Answer, type Definition, type GenesisForm, type IntentBody, type LaidRow, type LedgerLimits, type LedgerRules, type Question, type SupplyRecord,
} from '@chronolog-ledger/core'
import { LedgerTables, LEDGER_ROWS, type RowFilter, type ThingFilter } from './tables.js'
import { LEDGER_DOMAIN, ledgerTopics } from './topics.js'
import { foretell, TRANSITION, type Foretold } from './foretell.js'
import { rulesStand, type RulesStand, type WaitingChange } from './notice.js'
import { handToVoters } from './voters.js'

/** How long a proposal waits for the voters unless it says otherwise. */
const PROPOSAL_MS = 7 * 24 * 60 * 60 * 1000

export type { RowFilter, ThingFilter } from './tables.js'
export { TRANSITION, type Foretold } from './foretell.js'
export { NoticeWatch, type RulesStand, type ShortNotice, type WaitingChange } from './notice.js'
export { LEDGER_DOMAIN, LEDGER_FACT_FUEL, ledgerSettings, ledgerTopics } from './topics.js'

/** The ledger an intent is for, the most fuel it may count, and whose signature on the entry counts for what is in it (`LedgerSession.author`). */
export interface LedgerTerms { readonly logId: Uint8Array; readonly domainId: string; readonly maxFuel: bigint; readonly author: Uint8Array }

/** One signed ledger transition and what it brings with it. */
export interface LedgerTransition {
  readonly intent: TransitionIntent
  /** The signed statements the intent names, in its order. */
  readonly statements?: readonly SignedStatement[]
  /** What shows the findings among the statements (`Evidence`), in their order. */
  readonly evidence?: readonly Uint8Array[]
}

/** The bytes of the entry that a transition makes. A part larger than every replica takes is an error here, before anybody writes it. */
export function transitionPayload({ intent, statements = [], evidence = [] }: LedgerTransition): Uint8Array {
  const parts = [() => TransitionIntent.encode(intent), ...statements.map(x => () => SignedStatement.encode(x)), ...evidence.map(x => () => x)]
  for (const part of parts) if (sizeOf(part) > MAX_PART_BYTES) throw new RangeError(`LEDGER_PART_TOO_LARGE: more than ${MAX_PART_BYTES} bytes`)
  return Payload.encode({ transaction: Transaction.encode({ intent, statements }), evidence })
}
/** What a codec refuses for its size counts as larger than any. */
function sizeOf(part: () => Uint8Array): number {
  try { return part().length } catch (error) {
    if (error instanceof RangeError && error.message === 'CBOR byte cap') return Infinity
    throw error
  }
}

export interface SubmitResult {
  readonly factId: string
  /** `accepted` or the refusal code, provisionally: final once `status(factId)` is `final`. `pending` while this replica lacks something the entry needs. */
  readonly outcome: string
}

/** What was read, or why there is nothing final yet. */
export type FinalRead<T> = { readonly kind: 'final'; readonly cut: FinalCut; readonly answers: T } | { readonly kind: 'pending'; readonly reason: string }
type Answers<Q extends readonly Question[]> = { -readonly [I in keyof Q]: Answer<Q[I]> }

/**
 * Two histories of one ledger, each certified by its committee. It takes members with a third of the
 * weight or more who lie (on a crash-tolerant committee or with one orderer, a single one).
 */
export interface Dispute {
  /** False while nobody has said which history goes on. True once a step of the log's signers named who orders now, that one goes on from the other history, and what `facts` names has been final here for longer than the log's waiting time: then its person says whether this replica goes on with it (`session.followOrderer`). Before that it does so by itself. */
  readonly lost: boolean
  /** The first batch the histories differ in. */
  readonly fromHeight: number
  /** The members (keys, hex) who signed both; the two certificates that prove it are in `session.finality(domain).sequence.conflicts`. */
  readonly signers: readonly string[]
  /** What this replica had shown as final since then, and with which outcome. None of it is final now. */
  readonly facts: readonly { readonly factId: string; readonly outcome: string }[]
}

export interface Write {
  readonly commandId: string
  readonly authorTimeMs?: number
  /** The whole keys of those who signed what it holds. The session keeps the ones it lacks, and sends them along with the entry. */
  readonly keys?: readonly Uint8Array[]
  /** Checked rows of another log to attach to this entry (`docs/SHOWN.md`, e.g. from `session.showRows` or `app.show`). The transaction names how much that is (`showsOf`). */
  readonly shown?: ShownWithKeys
  /** The transaction (its id) that this device's person agreed to. One that names them as a signer needs it: to enter it is to sign it. A `Wallet` gives it after its review. */
  readonly approved?: Uint8Array
}
/** The replica a ledger runs on, and the only thing its kinds do differently. */
export interface LedgerHost {
  readonly session: LogSession
  readonly genesis: DomainLogGenesis
  readonly cas: ContentAddressedStore
  /** Author a transition in `topic` and return the entry's id once it is folded here, provisionally. The entry says that it was agreed to (`approved`): `submit` looked. For a `commandId` that this device wrote before it is that entry. */
  write(topic: string, input: Uint8Array, write: Omit<Write, 'approved' | 'keys'>): Promise<string>
}

/** An app's session: its outbox keeps the write on the device and syncs it with the page's log service and peers. */
const onPage = (app: LogApplicationSession): LedgerHost => ({
  session: app.session, genesis: app.genesis, cas: app.cas,
  async write(topic, input, { commandId, shown, ...at }) {
    const operation = await app.submit({ updates: [{ topic, command: TRANSITION, input }], operationId: commandId, content: modulesAsked(input), ...at, ...(shown ? { shown } : {}), approved: true })
    await operation.materialized()
    return operation.id
  },
})

/** Another ledger to go by: whose it is, and what differs from the usual rule. */
export type SourceOfLedger = Omit<Partial<SourceRule>, 'of'> & { readonly logId: string; readonly domain?: string }

/** A resource this ledger defines, and how much of it there is. */
export interface Asset { readonly definition: Definition; readonly supply: SupplyRecord }
export interface LedgerOptions { readonly domain?: string; readonly accountProgram?: Uint8Array }

export class LedgerSession {
  readonly session: LogSession
  readonly cas: ContentAddressedStore
  readonly genesis: DomainLogGenesis
  private readonly tables: LedgerTables<LogSessionSnapshot>
  /** The principal of this device's key. */
  private readonly me: Uint8Array
  /** All of a ledger's topics have one program: this one stands for it. */
  readonly #any: string
  private constructor(private readonly host: LedgerHost, readonly domain: string,
    /** The program of accounts about which several decide, as this app uses it (`Wallet`). Null: none, and a review can't read what such an account is asked. */
    readonly accountProgram: Uint8Array | null) {
    const { session } = host
    this.me = principalId(session.identity.publicKey)
    this.#any = ledgerTopics(domain)[0]!
    this.session = session
    this.genesis = host.genesis
    this.cas = host.cas
    this.tables = new LedgerTables({
      now: () => session.captureSnapshot(),
      changes: (from, to, take) => session.changes(this.#any, LEDGER_ROWS, from, to, (topic, part) => { take(topic, part) }),
      same: (a, b) => a.stateRoot === b.stateRoot,
    })
  }

  /** The ledger of an app's page, at the topic `options.domain`. The page's log has settings for it (`ledgerSettings`); an owner then binds the ledger once (`bind`). */
  static on(app: LogApplicationSession, options: LedgerOptions = {}): LedgerSession { return LedgerSession.over(onPage(app), options) }
  /** The ledger of any replica; `openLedger` makes the ones this process holds itself. */
  static over(host: LedgerHost, options: LedgerOptions = {}): LedgerSession { return new LedgerSession(host, options.domain ?? LEDGER_DOMAIN, options.accountProgram ?? null) }

  /** The binding in force, or null while nobody has made a ledger here (an authority act, which this replica may not hold yet). */
  get binding(): BindRegister | null {
    const bound = this.session.authority?.latest().registers.bindings.get(this.#any)
    return bound?.domain === this.domain && bound.interpreter === 'batch' ? bound : null
  }
  private get inForce(): BindRegister {
    const bound = this.binding
    if (!bound) throw Object.assign(new Error('LEDGER_UNBOUND'), { code: 'LEDGER_UNBOUND' })
    return bound
  }
  /** What the binding in force says to its program. Another program than ours may have a config of its own: then this throws. */
  get config(): LedgerConfig { return configOf(this.inForce) }
  /** All that decides what a transaction does here, but for the transaction and the state: by this another ledger knows this one. */
  get rules(): LedgerRules { return rulesOf(this.session.logId, this.domain, this.inForce) }
  /** What an intent for this ledger names, as the program in force says it, whoever wrote that. */
  async terms(): Promise<LedgerTerms> { return { logId: fromHex(this.session.logId), domainId: this.domain, maxFuel: (await this.limits()).maxFuel, author: this.author } }
  /** Whose signature on this device's entries counts for what is in them (Spec 03 §2.1): that of its key. */
  get author(): Uint8Array { return this.me }
  /** Why this device cannot use the ledger, or null: there is none yet, or its program does not offer what this code asks by. Roots and finality are right all the same. */
  async refusal(): Promise<'LEDGER_UNBOUND' | 'LEDGER_INTERFACE_UNKNOWN' | null> {
    if (!this.binding) return 'LEDGER_UNBOUND'
    try { await this.limits() } catch (error) {
      if ((error as { code?: unknown }).code === 'BATCH_INTERFACE_UNKNOWN') return 'LEDGER_INTERFACE_UNKNOWN'
      throw error
    }
    return null
  }

  /** An authority act. Where the log has a service, that must hold what the act names first. */
  private async act(what: string, assertions: readonly AuthorityAssertion[], content: readonly string[] = []): Promise<string> {
    if (this.session.host && content.length) await this.session.publishContent(content.map(ref => ref.slice('cas:sha256-'.length)))
    const result = await this.session.submitAuthority(assertions)
    if (!result.ok) throw Object.assign(new Error(`${what} refused: ${result.code}` + (result.reason ? `: ${result.reason}` : '')), { code: result.code })
    return result.factId
  }

  /** Put content that an authority act is to name into this replica's store, and return its ref. */
  async putContent(content: Uint8Array | string): Promise<string> { return putGenesis(this.cas, typeof content === 'string' ? new TextEncoder().encode(content) : content) }

  /**
   * With room for a transaction that shows a step of a checkable ledger (Spec 07 §7), which may take all that ledger allows, and for what the
   * evidence itself counts, as far as the log allows it for this domain. The log refuses what counts more, so rules that say more are none.
   */
  private rulesFrom(c: Partial<LedgerConfig>): LedgerConfig {
    const most = BigInt(this.session.factFuel(this.domain)), wanted = c.checkable ? CHECKABLE_FUEL : 800_000n
    if (c.maxFuel !== undefined && c.maxFuel > most) throw new RangeError(`LEDGER_FUEL_ABOVE_DOMAIN:${c.maxFuel}>${most}`)
    return ledgerConfig({ maxFuel: wanted < most ? wanted : most, programs: 'open', checkable: null, ...c })
  }

  /**
   * Make the ledger: bind `program`, a module's bytes (`loadLedgerProgram`), to the ledger's topics. The binding names the genesis and never a state: the module
   * makes the first state from it on every device, and refuses one that its rules do not allow. An authority act: the caller needs `bind` (owner or
   * admin). Where a group has the log (`governedBy`) the same act hands it to them, and it is the last the owner does alone. What they change later
   * holds `noticeMs` after they decided it: 14 days if nothing is said here, and 0 for at once.
   */
  async bind(program: Uint8Array, genesis: GenesisForm | Uint8Array = {}, config: Partial<LedgerConfig> = {}, { noticeMs }: { readonly noticeMs?: number } = {}): Promise<void> {
    const module = await this.putContent(program), initialState = await this.putContent(genesis instanceof Uint8Array ? genesis : encodeGenesis(genesis))
    await this.act('ledger bind', [
      { relation: 'bind', topics: ledgerTopics(this.domain), interpreter: 'batch', module, exportName: 'default', imports: {}, builtins: {}, initialState,
        config: batchConfig(LedgerConfig.encode(this.rulesFrom(config)), BATCH_LIMITS, ...this.domain === '/' ? [] : [this.domain]) },
      ...handToVoters(this.session.authority!.latest().registers, noticeMs),
    ], [module, initialState])
  }

  /**
   * The act that changes the ledger's program or its config, for `propose` or an owner's own `session.submitAuthority`. The state goes over
   * as it is: a program that cannot take it over does not come into force, and the one before it goes on.
   */
  async change(next: { readonly program?: Uint8Array; readonly config?: Partial<LedgerConfig> }): Promise<AuthorityAssertion> {
    const now = this.inForce, module = next.program ? await this.putContent(next.program) : now.module
    if (this.session.host && next.program) await this.session.publishContent([module.slice('cas:sha256-'.length)])
    const config = next.config ? { ...now.config as object, program: toHex(LedgerConfig.encode(this.rulesFrom({ ...this.config, ...next.config }))) } : now.config
    return { relation: 'rebind', topics: now.topics, interpreter: 'batch', module, exportName: 'default', imports: {}, builtins: {}, config, from: { programHash: now.programHash, revision: now.revision } }
  }

  /**
   * Propose acts that need the voters (`GATED`), as one of them: they apply together, once more than
   * two thirds agree. Returns what `endorse` takes. Acts that leave a vault only to close
   * (`strandsVault`) are refused unless the caller says it knows (`closesVault`).
   */
  async propose(assertions: readonly AuthorityAssertion[], options: { readonly forMs?: number; readonly closesVault?: true } = {}): Promise<string> {
    this.requireNoVaultCloses(assertions, options)
    const nonce = toHex(crypto.getRandomValues(new Uint8Array(16)))
    await this.act('proposal', [{ relation: 'propose', nonce, expiresAtMs: this.session.nowMs() + (options.forMs ?? PROPOSAL_MS), assertions }])
    return proposalIdOf(this.session.logId, nonce, assertions)
  }

  /** Who can change the rules, how long everybody sees it before, and what is decided and waits. */
  get rulesStand(): RulesStand { return rulesStand(this.session.authority!.latest().registers) }
  /**
   * What a change that waits makes of transactions that are still open here, each tried under the rules of now and under those. They come as they would be entered: with the
   * signatures of others, and null where this device's own key signs. `keys`: as for `submit`, those of signers whom the log may not know yet. It says what this device knows now, and is no promise: the state goes on until then.
   */
  async foretell(change: WaitingChange, open: readonly LedgerTransition[], keys: readonly Uint8Array[] = []): Promise<readonly Foretold[]> {
    this.session.passKeys(keys.map(key => ['ml-dsa-65', key]))
    const now = await this.change({}) as Extract<AuthorityAssertion, { relation: 'rebind' }>
    return foretell({ session: this.session, domain: this.domain, any: this.#any }, now, change, open.map(it => ({ body: it.intent.body, payload: transitionPayload(it) })), act => rulesOf(this.session.logId, this.domain, act))
  }
  /** Names the rules in force and who decides about them: another name, other rules (`NoticeWatch`). */
  get rulesName(): string {
    const { programHash, revision } = this.inForce
    return JSON.stringify([programHash, revision, this.session.authority!.latest().registers.quorum])
  }
  /** Put a change that waited out its notice into force: anybody who belongs to the log may. If what it changes is different by now, the voters are asked again. */
  async carryOut(id: string): Promise<void> { await this.act('change', [{ relation: 'carry_out', proposalId: id }]) }
  /**
   * Have a change withdrawn that is decided and waits, as one of the voters. It takes as many of them as the change did, and no notice. Returns what `endorse` takes;
   * null if it was only proposed: then whoever proposed it takes it back alone, at once.
   */
  async withdraw(id: string): Promise<string | null> {
    const act: AuthorityAssertion = { relation: 'withdraw_proposal', proposalId: id }
    if (this.rulesStand.waiting.some(c => c.id === id)) return this.propose([act])
    await this.act('withdrawal', [act])
    return null
  }

  /** Propose, as one of the voters, who votes and who orders from now on (`changeVoters`). Returns what `endorse` takes. A step that somebody else makes first ends it. */
  async proposeStep(changes: readonly SignerChange[]): Promise<string> {
    return this.act('step', [{ relation: 'signers_ask', changes, step: this.lastStep }])
  }
  private get lastStep() {
    const { number, hash } = this.session.authority!.latest().registers.signers.step
    return { number, hash }
  }

  /**
   * The ledger whose vaults check this one, when these acts change the rules they know it by; null when
   * they do not. No later state could stand there, so a vault only closes, by the last that did (Spec 07
   * §8). Whether there is a vault yet cannot be seen from here: that its config allows for one is enough.
   */
  strandsVault(acts: readonly AuthorityAssertion[]): { readonly logId: Uint8Array; readonly domainId: string } | null {
    const now = this.inForce, { checkable } = configOf(now), known = rulesHash(this.rules)
    if (!checkable) return null
    const same = (a: Extract<AuthorityAssertion, { relation: 'rebind' }>) => {
      try { return equalBytes(rulesHash(rulesOf(this.session.logId, this.domain, a)), known) } catch { return false }
    }
    return acts.some(a => a.relation === 'rebind' && a.topics.some(t => now.topics.includes(t)) && !same(a)) ? checkable.home : null
  }

  /**
   * Agree to a proposal or a step, as one of the voters. With the one that completes the number it holds, or begins to wait if it changes the rules (`rulesStand`).
   * Like `propose`, it refuses what leaves a vault only to close, unless the caller says it knows.
   */
  async endorse(proposalId: string, options: { readonly closesVault?: true } = {}): Promise<void> {
    const { proposals, signersAsks } = this.session.authority!.latest().registers
    this.requireNoVaultCloses(proposals.get(proposalId)?.assertions ?? [], options)
    await this.act('endorsement', [signersAsks.has(proposalId) ? { relation: 'signers_say', ask: proposalId, word: { yes: true }, step: this.lastStep } : { relation: 'voice', proposalId, says: 'yes' }])
  }
  private requireNoVaultCloses(acts: readonly AuthorityAssertion[], options: { readonly closesVault?: true }) {
    if (!options.closesVault && this.strandsVault(acts)) throw new Error('VAULT_WOULD_CLOSE: vaults know this ledger by the rules this changes, and could only close')
  }

  /**
   * The act that says which other log this ledger goes by under `name` (Chronolog's `docs/SHOWN.md` §4), for `propose` or an owner's `setSource`. Null: no longer.
   * It takes whoever decides about the program: a vault pays by what that log says. Unless `source` says otherwise, any row of that ledger can be shown, and the source stops where
   * somebody replaced its signers by force. One that stopped goes on from that step, which stands in the act for all who are asked.
   */
  sourceAct(name: string, source: SourceOfLedger | null): AuthorityAssertion {
    if (source === null) return { relation: 'source', name, domain: this.domain, rule: null }
    const { logId, domain = LEDGER_DOMAIN, ...more } = source, of = [logId, domain] as const
    const { name: _, ...rule } = sourceValue(name, {
      of, at: [['tree']], need: null, who: null, sample: null, old: null, age: null, stronger: 'stop', from: goesOnFrom(this.session.getEngine(this.domain).getTopicState(`source/${name}`), of), ...more,
    })
    return { relation: 'source', name, domain: this.domain, rule }
  }
  /** The same, done alone by whoever may. Where voters govern the ledger it is refused with `AUTHORITY_QUORUM_REQUIRED`. */
  async setSource(name: string, source: SourceOfLedger | null): Promise<void> { await this.act('source', [this.sourceAct(name, source)]) }

  /**
   * Write one transition. It applies provisionally at once. `commandId` makes the request retryable. The transition's
   * own `once` is what lets it happen a single time, however often and by whomever it is written.
   */
  async submit(transition: LedgerTransition, { approved, keys = [], ...options }: Write): Promise<SubmitResult> {
    void this.inForce
    const { body } = transition.intent
    if (body.signers.some(who => equalBytes(who, this.me)) && !(approved && equalBytes(approved, txId(body))))
      throw Object.assign(new Error('LEDGER_NOT_APPROVED: to enter this is to sign it, and nobody on this device agreed to it'), { code: 'LEDGER_NOT_APPROVED' })
    const shows = options.shown ? showsOf(options.shown) : 0
    if (shows > body.shows) throw new RangeError(`LEDGER_SHOWS_MORE:${shows}>${body.shows}`)
    this.session.passKeys(keys.map(key => ['ml-dsa-65', key]))
    // An entry stands in one of the topics it uses. The account with the mark of `once` always is one
    const factId = await this.host.write(topicIn(this.domain, topic('account', body.once.at)), transitionPayload(transition), options)
    return { factId, outcome: this.outcome(factId) ?? 'pending' }
  }

  /** The most a payload can count, as the program tells from its bytes alone. It throws for one that no replica would run to its end. */
  async bound(payload: Uint8Array): Promise<bigint> {
    void this.inForce
    const bound = await this.session.boundOf(this.#any, payload)
    if (!bound) throw new RangeError('LEDGER_WORK_TOO_LARGE')
    return BigInt(bound.fuel)
  }

  #ask(questions: readonly Question[]) { return { name: LEDGER_QUESTIONS, ask: encodeQuestions(questions), topics: topicsAsked(questions).map(own => topicIn(this.domain, own)) } }
  /**
   * What the program answers about the state as this replica has folded it (provisional). All answers are about one state.
   * Whatever part of it this replica lacks is loaded; it throws rather than answer wrongly.
   */
  async read<const Q extends readonly Question[]>(...questions: Q): Promise<Answers<Q>> {
    void this.inForce
    return decodeAnswers(questions, await this.session.query(this.#any, this.#ask(questions)) as Uint8Array)
  }
  /** The same at the domain's final cut. Nothing is final while the history is disputed (`dispute`). */
  async readFinal<const Q extends readonly Question[]>(...questions: Q): Promise<FinalRead<Answers<Q>>> {
    void this.inForce
    if (this.dispute()) return { kind: 'pending', reason: 'disputed' }
    const read = await this.session.queryFinal(this.#any, this.#ask(questions))
    return read.kind === 'final' ? { kind: 'final', cut: read.cut, answers: decodeAnswers(questions, read.value as Uint8Array) } : read
  }

  /** What a transaction must keep here, by the config and by the program. */
  async limits(): Promise<LedgerLimits> { return (await this.read({ kind: 'limits' }))[0] }
  /** What stands in a thing's state, or under an empty key which program it has; null: nothing. */
  async state(thing: Uint8Array, key: Uint8Array): Promise<Uint8Array | null> { return (await this.read({ kind: 'state', thing, rowKey: key }))[0] }
  /** The things that match `filter`, by their id (hex), each with its program (hex). */
  async things({ thing, program, named }: ThingFilter = {}): Promise<Map<string, string>> {
    void this.inForce
    const of = async (labels: Readonly<Record<string, Uint8Array | undefined>>) => await this.tables.find('state', labels)
    const begun = (await of({ thing, program })).filter(({ key }) => key.length === 1)
    // Whom its state names stands in its other rows
    const about = named && new Set((await of({ thing, named })).map(({ key }) => toHex(key[0]!)))
    return new Map(begun.map(({ key, row }) => [toHex(key[0]!), toHex(row)] as const).filter(([id]) => !about || about.has(id)))
  }
  /** All that stands in a thing's state, by its key (hex), as this replica has folded it (provisional). */
  async stateOf(thing: Uint8Array): Promise<Map<string, Uint8Array>> {
    void this.inForce
    return new Map((await this.tables.find('state', { thing })).flatMap(({ key, row }) => key.length === 2 ? [[toHex(key[1]!), row] as const] : []))
  }
  /** A row that was laid, by id (hex), as long as something is left in it. */
  async row(id: string): Promise<LaidRow | null> { return (await this.read({ kind: 'row', rowId: fromHex(id) }))[0] }
  /** The rows that somebody laid, or that their terms name them in, by id (hex). */
  async rows({ owner, named, asset }: RowFilter = {}): Promise<Map<string, LaidRow>> {
    void this.inForce
    return new Map((await this.tables.find('rows', { owner, named, asset })).map(({ key, row }) => [toHex(key[0]!), row]))
  }

  /** Every resource defined here, and how much of it there is (provisional). */
  async assets(): Promise<Asset[]> {
    void this.inForce
    const supply = new Map((await this.tables.find('supply')).map(({ key, row }) => [toHex(key[0]!), row]))
    return (await this.tables.find('definitions')).map(({ key, row }) => ({ definition: row, supply: supply.get(toHex(key[0]!)) ?? { totalMinted: 0n, totalBurned: 0n, circulating: 0n } }))
  }

  /** A principal's balances as this replica has folded them (provisional), by asset (hex). */
  async balances(owner: Uint8Array): Promise<Map<string, bigint>> {
    void this.inForce
    return new Map((await this.tables.find('balances', { owner })).map(({ key, row }) => [toHex(key[1]!), row]))
  }

  /** The entry that stands for `factId` now: what this device wrote and came too late, or fell away with the history it was in, it writes again by itself, and a payment counts once. */
  #standing(factId: string): string {
    // Somebody else's may carry the same request, as where two pay one invoice: ours doesn't stand for theirs
    const by = this.#written(factId)?.authorHex
    return by !== undefined && by !== this.session.identity.id ? factId : this.session.revisedWrite(factId) ?? factId
  }
  #written(factId: string) { return this.session.finalCommand(this.domain, factId) ?? this.session.provisionalCommands(this.domain).find(c => c.factId === factId) }

  /** An entry's standing, by the id this device first wrote it under also when it was written again; a disputed decision is only `provisional`. */
  status(factId: string): ReturnType<LogSession['factStatus']> {
    factId = this.#standing(factId)
    const status = this.session.factStatus(this.domain, factId)
    if (status !== 'final' && status !== 'accepted') return status
    return this.dispute()?.facts.some(f => f.factId === factId) ? 'provisional' : status
  }
  /**
   * Whether what an entry did here stays, so an app may say "paid". What is final does. Where the members settle each account by itself (the preset `members`) that mostly
   * comes about an exchange after it was written, long before it is final: once nothing earlier can come or go through that would take the same money (Spec 14 §6). In the hour in which its program was bound it takes the log's authority to be final past it, about a minute.
   */
  lasts(factId: string): boolean {
    factId = this.#standing(factId)
    return this.session.lasts(this.domain, factId) && !this.dispute()?.facts.some(f => f.factId === factId)
  }
  /**
   * What this replica stopped at, or null: a fault of this device, content or a key it lacks. Entries from there on stay `provisional` here, whatever the others settled, so an app
   * tells its person. It goes on by itself; after several faults it rests (`resting`), and `session.retryFold(domain)` tries at once.
   */
  get stopped() { return this.session.interruptedFolds.get(this.domain) ?? null }
  /**
   * Whether the committee certified another history than the one this replica settled, or null (as
   * always while members with less than a third of the weight lie). An app tells its person: what
   * `facts` names was shown as final and is not. While there is a dispute nothing new turns final here.
   */
  dispute(): Dispute | null {
    const { session, domain } = this, sequence = session.finality(domain).sequence, waiting = sequence?.waiting
    if (!sequence || (waiting?.kind !== 'conflict' && waiting?.kind !== 'back')) return null
    // A step of the log decided what came before it: only what stands against each other under the last one is open
    const lost = waiting.kind === 'back', last = Math.max(...sequence.conflicts.map(c => c.a.batch.step.number))
    const open = sequence.conflicts.filter(c => waiting.kind === 'back' ? c.height > waiting.height : c.a.batch.step.number === last)
    const from = waiting.kind === 'back' ? waiting.height + 1 : Math.min(...open.map(c => c.height))
    const held = new Map([...session.sequenceCertificates(domain), ...sequence.conflicts.flatMap(c => [c.a, c.b])]
      .map(c => [sequenceBatchDigest(session.logId, domain, c.batch), c.batch])), mine = []
    for (let b = held.get(sequence.head); b && b.height >= from; b = held.get(b.prev)) mine.unshift(b)
    return { lost, fromHeight: mine[0]?.height ?? from, signers: [...new Set(open.flatMap(c => c.signers))].sort(),
      facts: mine.flatMap(b => b.ids).map(factId => ({ factId, outcome: this.outcome(factId) ?? 'refused' })) }
  }
  /**
   * An entry's outcome on this replica now: `accepted` or the refusal code, final once
   * `status(factId)` is `final`. Until then an entry that arrives later and belongs before it can change it.
   */
  outcome(factId: string): string | undefined {
    const [part] = this.#written(this.#standing(factId))?.parts ?? []
    return part?.outcome === undefined ? undefined : part.outcome === 'accepted' ? 'accepted' : part.reason ?? 'refused'
  }
  /** Chronolog's checkpoint of the ledger domain. */
  async exportCheckpoint() { return this.dispute() ? null : await this.session.exportCheckpoint(this.domain) }
}

type Bound = { readonly module: string; readonly config?: unknown }
const configBytes = (b: Bound) => fromHex((b.config as { readonly program: string }).program)
const configOf = (b: Bound) => LedgerConfig.decode(configBytes(b))
const rulesOf = (logId: string, domainId: string, b: Bound): LedgerRules => ({ logId: fromHex(logId), domainId, config: configBytes(b), module: fromHex(b.module.slice('cas:sha256-'.length)) })
