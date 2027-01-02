/**
 * The ledger on a Chronolog page log: a thin layer over `LogSession`, whether this process holds the
 * replica itself (`openLedger`) or an app's page does (`LedgerSession.on`, its application session). Chronolog orders the
 * entries, authenticates authors, folds, decides finality and checkpoints the log. The ledger contributes
 * programs, WebAssembly modules that run on every device (docs/specs/11-BATCH-PROGRAMS.md): the rules, which the log's
 * binding names, the money book below them, and each contract in a topic of its own below that (Spec 11 §2). Each reads its own tables, and whoever wants to know something asks it.
 *
 * Any program that the log's authority binds is run, whoever wrote it. This layer speaks with them through the
 * interfaces they name (`ledger/rules/1`, `ledger/book/1`, `ledger/rows/1`) and knows nothing of how their
 * state is laid out.
 *
 * Writes apply provisionally at once (`submit` returns the provisional outcome); finality is opt-in
 * (`status`, `readFinal`). Replicas sync peer to peer (`reconcilePeerSessions`).
 */
import {
  BATCH_LIMITS, batchConfig, isLawShown, accountSubject, deviceSubjectOf, shownId, type BatchBindingConfig, proposalIdOf, putGenesis, readBlobDag, sequenceBatchDigest,
  type AuthorityAssertion, type BindRegister, type DomainLogGenesis, type FinalCut, type Law, type LawClaim, type LawPolicy, type LogApplicationSession, type LogSession, type LogSessionSnapshot, type PrincipalId, type ShownRecord, type SignerChange,
} from '@chronolog/peer-session'
import type { ShownWithKeys } from '@chronolog/peer-session/log-service'
import type { ContentAddressedStore } from '@chronolog/peer-session/kernel'
import { goesOnFrom, sourceValue, type SourceRule } from '@chronolog/peer-session/shown'
import { showsOf } from './shows.js'
import {
  accountId, BOOK_QUESTIONS, BOOK_ROWS, bookOfDigest, bookTopicsAsked, CHECKABLE_FUEL, BookConfig, decodeBookAnswers, decodeRulesAnswers, encodeBookQuestions, encodeGenesis, encodeRulesQuestions, equalBytes, fixedBytes, fromHex,
  MAX_PART_BYTES, principalId, RULES_QUESTIONS, rulesConfig, RulesConfig, rulesTopicsAsked, toHex, topicIn,
  type BookAnswer, type BookLimits, type BookOf, type BookQuestion, type Definition, type First, type Frozen, type GenesisForm, type LedgerRules, type RulesAnswer, type RulesLimits, type RulesQuestion, type SupplyRecord, topicUse,
} from '@chronolog-ledger/core'
import { bookAsked, contentOf, entryPayload, idOf, personOf, RULES_KEY, terms, type Asking, type AskBelow, type LedgerTerms, type Needs, type SignedEntry } from '@chronolog-ledger/kit'
import { LedgerTables, type ContractFilter } from './tables.js'
import { bookOf, LEDGER_DOMAIN, ledgerTopics } from './topics.js'
import { foretell, TRANSITION, type Foretold } from './foretell.js'
import { rulesAbove, rulesStand, type RulesStand, type WaitingChange } from './notice.js'
import { handToVoters } from './voters.js'

/** How long a proposal waits for the voters unless it says otherwise. */
const PROPOSAL_MS = 7 * 24 * 60 * 60 * 1000

export type { ContractFilter } from './tables.js'
export { TRANSITION, type Foretold } from './foretell.js'
export { NoticeWatch, type RulesStand, type ShortNotice, type WaitingChange } from './notice.js'
export { LEDGER_DOMAIN, LEDGER_FACT_FUEL, ledgerSettings, ledgerTopics } from './topics.js'

/** The entry of the log that a deal comes in: its bytes, and the programs that it declares, by their hashes. */
export interface LedgerEntry { readonly payload: Uint8Array; readonly content: readonly string[] }
/** What the rules allow, for a ledger that is made or changed. What isn't said stays, or is as usual. `bookMaxFuel`: what of `maxFuel` the money book and all below it may count. */
export type RulesForm = Omit<Partial<Parameters<typeof rulesConfig>[0]>, 'book'>
/** The modules of a ledger (`loadLedgerPrograms`). `contracts`: those that this device is to hold. */
export interface LedgerPrograms { readonly rules: Uint8Array; readonly book: Uint8Array; readonly contracts?: readonly Uint8Array[] }

export interface SubmitResult {
  readonly factId: string
  /** `accepted` or the refusal code, provisionally: final once `status(factId)` is `final`. `pending` while this replica lacks something the entry needs. */
  readonly outcome: string
}

/** What was read, or why there is nothing final yet. */
export type FinalRead<T> = { readonly kind: 'final'; readonly cut: FinalCut; readonly answers: T } | { readonly kind: 'pending'; readonly reason: string }
type Answers<Q extends readonly BookQuestion[]> = { -readonly [I in keyof Q]: BookAnswer<Q[I]> }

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
  /** Checked rows of another log to attach to this entry (`docs/SHOWN.md`, e.g. from `session.showRows` or `app.show`). The deal names how much that is (`showsOf`). */
  readonly shown?: ShownWithKeys
  /** The deal (`idOf`) that this device's person agreed to. One that names them as a signer needs it: to enter it is to sign it. A `Wallet` gives it after its review. */
  readonly approved?: Uint8Array
  /** What the entry names beside its programs, such as the input of a run, by content hash (`putContent` stores it): the log keeps it and hands it on for as long as it has the entry. */
  readonly content?: readonly string[]
}
/** The replica a ledger runs on, and the only thing its kinds do differently. */
export interface LedgerHost {
  readonly session: LogSession
  readonly genesis: DomainLogGenesis
  readonly cas: ContentAddressedStore
  /** Author an entry in `topic` and return the entry's id once it is folded here, provisionally. The entry says that it was agreed to (`approved`): `submit` looked. For a `commandId` that this device wrote before it is that entry. */
  write(topic: string, entry: LedgerEntry, write: Omit<Write, 'approved' | 'keys' | 'content'>): Promise<string>
}

/** An app's session: its outbox keeps the write on the device and syncs it with the page's log service and peers. */
const onPage = (app: LogApplicationSession): LedgerHost => ({
  session: app.session, genesis: app.genesis, cas: app.cas,
  async write(topic, { payload, content }, { commandId, shown, ...at }) {
    const operation = await app.submit({ updates: [{ topic, command: TRANSITION, input: payload }], operationId: commandId, content, ...at, ...(shown ? { shown } : {}), approved: true })
    await operation.materialized()
    return operation.id
  },
})

/** Another ledger to go by: whose it is, and what differs from the usual rule. */
export type SourceOfLedger = Omit<Partial<SourceRule>, 'of'> & { readonly logId: string; readonly domain?: string }

/** A resource this ledger defines, and how much of it there is. */
export interface Asset { readonly definition: Definition; readonly supply: SupplyRecord }
export interface LedgerOptions { readonly domain?: string; readonly accountProgram?: Uint8Array; readonly termsProgram?: Uint8Array }
/** Filter for listing authority `shown` law rows (`LedgerSession.shownLaws`). */
export interface ShownLawFilter {
  readonly program?: Uint8Array | string
  readonly law?: Uint8Array | string
  /** Only return rows that currently stand (`isLawShown`, accounting for convictions and transitive lemmas). */
  readonly standingOnly?: boolean
}
/** One phase-1 anti-copying law commitment from `AuthorityRegisters.lawCommits`. */
export interface LawCommitEntry {
  readonly shownKey: string
  readonly checker: string
  readonly commit: string
}
export type { Law, LawClaim, LawPolicy, ShownRecord } from '@chronolog/peer-session'

export class LedgerSession {
  readonly session: LogSession
  readonly cas: ContentAddressedStore
  readonly genesis: DomainLogGenesis
  private readonly tables: LedgerTables<LogSessionSnapshot>
  /** The principal of this device's key. */
  private readonly me: Uint8Array
  /** Stands for all that the ledger's rules are bound to. */
  readonly #any: string
  /** The money book's topic, in which every entry stands. */
  readonly #book: string
  private constructor(private readonly host: LedgerHost, readonly domain: string,
    /** The program of accounts about which several decide, as this app uses it (`Wallet`). Null: none, and a review can't read what such an account is asked. */
    readonly accountProgram: Uint8Array | null,
    /** The program of accounts for something set aside, as this app uses it (`lots`, `Wallet`). Null: none. */
    readonly termsProgram: Uint8Array | null) {
    const { session } = host
    this.me = principalId(session.identity.publicKey)
    this.#any = ledgerTopics(domain)[0]!
    this.#book = bookOf(domain)
    this.session = session
    this.genesis = host.genesis
    this.cas = host.cas
    this.tables = new LedgerTables({
      now: () => session.captureSnapshot(),
      changes: (from, to, take) => session.changes(this.#book, BOOK_ROWS, from, to, take, { below: true }),
      same: (a, b) => a.stateRoot === b.stateRoot,
      stands: (at, topic) => at.domains.get(this.domain)?.states.has(topic) ?? false,
    })
  }

  /** The ledger of an app's page, at the topic `options.domain`. The page's log has settings for it (`ledgerSettings`); an owner then binds the ledger once (`bind`). */
  static on(app: LogApplicationSession, options: LedgerOptions = {}): LedgerSession { return LedgerSession.over(onPage(app), options) }
  /** The ledger of any replica; `openLedger` makes the ones this process holds itself. */
  static over(host: LedgerHost, options: LedgerOptions = {}): LedgerSession { return new LedgerSession(host, options.domain ?? LEDGER_DOMAIN, options.accountProgram ?? null, options.termsProgram ?? null) }

  /** The binding in force, or null while nobody has made a ledger here (an authority act, which this replica may not hold yet). */
  get binding(): BindRegister | null {
    const bound = this.session.authority?.latest().registers.bindingOf(this.#any)
    return bound?.domain === this.domain && bound.interpreter === 'batch' ? bound : null
  }
  private get inForce(): BindRegister {
    const bound = this.binding
    if (!bound) throw Object.assign(new Error('LEDGER_UNBOUND'), { code: 'LEDGER_UNBOUND' })
    return bound
  }
  /** What the binding in force says to the rules. Other rules than ours may have a config of their own: then this throws. */
  get config(): RulesConfig { return configOf(this.inForce) }
  /** All that decides what an entry does here, but for the entry and the state. */
  get rules(): LedgerRules { return rulesOf(this.session.logId, this.domain, this.inForce) }
  /**
   * The money book that stands now: by this another ledger knows this one, whose steps it checks (`bookOfDigest`). Where the rules name another (`config.book`), that one
   * takes its place once an entry has announced it and its time has come (`bookFrom`).
   */
  async book(): Promise<BookOf> {
    void this.inForce
    const held = await this.session.held(this.#book, this.session.nowMs())
    if (!held) throw Object.assign(new Error('LEDGER_UNBOUND: no money book stands below its rules'), { code: 'LEDGER_UNBOUND' })
    return { logId: fromHex(this.session.logId), domainId: this.domain, program: fromHex(held.program), config: held.config }
  }
  /** What a deal for this ledger goes by, as it stands now. */
  async terms(): Promise<LedgerTerms> {
    const { maxFuel, book, bookConfig } = this.config, { logId, domainId, program, config } = await this.book()
    return { logId, domainId, maxFuel, book: { program, config }, changing: !equalBytes(program, book) || !equalBytes(config, bookConfig), author: this.author }
  }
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
    if (this.session.host && content.length) await this.session.publishContent(content.map(ref => ref.slice(REF.length)))
    const result = await this.session.submitAuthority(assertions)
    if (!result.ok) throw Object.assign(new Error(`${what} refused: ${result.code}` + (result.reason ? `: ${result.reason}` : '')), { code: result.code })
    return result.factId
  }

  /** Put content that an authority act is to name into this replica's store, and return its ref. */
  async putContent(content: Uint8Array | string): Promise<string> { return putGenesis(this.cas, typeof content === 'string' ? new TextEncoder().encode(content) : content) }

  /**
   * With room for an entry that shows a step of a checkable ledger (Spec 07 §7), which may take all that ledger allows, and for what the
   * evidence itself counts, as far as the log allows it for this domain. The log refuses what counts more, so rules that say more are none.
   */
  private rulesFrom(c: RulesForm & { readonly book: Uint8Array }): RulesConfig {
    const most = BigInt(this.session.factFuel(this.domain)), wanted = c.home ? CHECKABLE_FUEL : 800_000n
    if (c.maxFuel !== undefined && c.maxFuel > most) throw new RangeError(`LEDGER_FUEL_ABOVE_DOMAIN:${c.maxFuel}>${most}`)
    return rulesConfig({ maxFuel: wanted < most ? wanted : most, ...c })
  }

  /**
   * Make the ledger: bind its rules, a module's bytes (`loadLedgerPrograms`), to the ledger's topics, with the money book that they ask. The binding names the genesis and never a state: the modules
   * make the first state from it on every device, and refuse one that they do not allow. An authority act: the caller needs `bind` (owner or
   * admin). Where a group has the log (`governedBy`) the same act hands it to them, and it is the last the owner does alone. What they change later
   * holds `noticeMs` after they decided it: 14 days if nothing is said here, and 0 for at once.
   * Optional `laws` pin a monotonic constitution on the ledger's top-level binding (Spec 17 §13): rebinds may add laws and never drop one.
   */
  async bind({ rules, book, contracts = [] }: LedgerPrograms, genesis: GenesisForm | Uint8Array = {}, config: RulesForm = {}, { noticeMs, laws }: { readonly noticeMs?: number; readonly laws?: readonly (Uint8Array | string)[] } = {}): Promise<void> {
    const module = await this.putContent(rules), below = await this.putContent(book), initialState = await this.putContent(genesis instanceof Uint8Array ? genesis : encodeGenesis(genesis))
    const others = await Promise.all(contracts.map(bytes => this.putContent(bytes)))
    const pinnedLaws = laws?.length ? [...new Set(laws.map(idHex))].sort() : undefined
    await this.act('ledger bind', [
      { relation: 'bind', topics: ledgerTopics(this.domain), interpreter: 'batch', module, exportName: 'default', imports: {}, builtins: {}, initialState,
        ...(pinnedLaws ? { laws: pinnedLaws } : {}),
        config: batchConfig(RulesConfig.encode(this.rulesFrom({ ...config, book: hashOf(below) })), BATCH_LIMITS, this.domain === '/' ? undefined : this.domain, [below, ...others]) },
      ...handToVoters(this.session.authority!.latest().registers, noticeMs),
    ], [module, below, initialState, ...others])
  }

  /**
   * The act that changes the ledger's rules, the money book below them or what they allow, for `propose` or an owner's own `session.submitAuthority`. The state goes over
   * as it is: a program that cannot take it over does not come into force, and the one before it goes on.
   * Another money book, or another config for it, stands only from `bookFrom` on, and if an entry has announced it by then (`Plan.book`), the ledger's notice earlier. If nobody
   * did, the one before it stays. Unless that time is said, it leaves a day for it, beside what the voters' own notice takes.
   * Optional `laws` tighten the ledger's top-level constitution (Chronolog monotonically unions with any laws already bound).
   */
  async change(next: { readonly rules?: Uint8Array; readonly book?: Uint8Array; readonly config?: RulesForm; readonly laws?: readonly (Uint8Array | string)[] }): Promise<AuthorityAssertion> {
    const now = this.inForce, module = next.rules ? await this.putContent(next.rules) : now.module, below = next.book && await this.putContent(next.book)
    const come = [...next.rules ? [module] : [], ...below ? [below] : []]
    if (this.session.host && come.length) await this.session.publishContent(come.map(ref => ref.slice(REF.length)))
    const { bookConfig, format: _, ...is } = this.config, to = this.rulesFrom({ ...is, bookMaxFuel: BookConfig.decode(bookConfig).maxFuel, ...next.config, ...(below && { book: hashOf(below) }) })
    const stays = equalBytes(to.book, is.book) && equalBytes(to.bookConfig, bookConfig), soonest = this.session.nowMs() + this.rulesStand.noticeMs + Number(is.noticeMs) + DAY_MS
    const names = below && [...new Set([...(now.config as BatchBindingConfig).names ?? [], below])]
    const config = next.config || below ? { ...now.config as object, ...names && { names }, program: toHex(RulesConfig.encode(stays ? to : { ...to, bookFrom: next.config?.bookFrom ?? BigInt(soonest) })) } : now.config
    const laws = next.laws !== undefined || now.laws?.length
      ? [...new Set([...(now.laws ?? []), ...(next.laws ?? []).map(idHex)])].sort()
      : undefined
    return { relation: 'rebind', topics: now.topics, interpreter: 'batch', module, exportName: 'default', imports: {}, builtins: {}, config, ...(laws?.length ? { laws } : {}), from: { programHash: now.programHash, revision: now.revision } }
  }

  /**
   * Compute the binding program identity (`program`, `bound`) that `bind(programs, genesis, config)` produces,
   * before binding — so laws can be shown of it (`showLaw`) before pinning them in `bind(..., { laws })`.
   */
  async bindingProgram({ rules, book, contracts = [] }: LedgerPrograms, genesis: GenesisForm | Uint8Array = {}, config: RulesForm = {}): Promise<{ readonly program: string; readonly bound: Uint8Array }> {
    const module = await this.putContent(rules), below = await this.putContent(book), initialState = await this.putContent(genesis instanceof Uint8Array ? genesis : encodeGenesis(genesis))
    const others = await Promise.all(contracts.map(bytes => this.putContent(bytes)))
    return this.session.programToBind({
      interpreter: 'batch', module, exportName: 'default', imports: {}, builtins: {}, initialState,
      config: batchConfig(RulesConfig.encode(this.rulesFrom({ ...config, book: hashOf(below) })), BATCH_LIMITS, this.domain === '/' ? undefined : this.domain, [below, ...others]),
    })
  }

  /** Laws monotonically pinned on this ledger's top-level binding (its constitution, Spec 17 §13). */
  constitution(): readonly string[] { return [...(this.binding?.laws ?? [])] }
  /** Enrolled law checkers and liar bound `L` (`law_policy`), or null if none. */
  lawPolicy(): LawPolicy | null { return this.session.lawPolicy() }
  /** Authority assertion setting or clearing enrolled law checkers and liar bound `L`, for `propose` or `setLawPolicy`. */
  lawPolicyAct(policy: LawPolicy | null): AuthorityAssertion { return { relation: 'law_policy', at: '/', policy } }
  /** Set or clear enrolled law checkers and liar bound `L` (refused with `AUTHORITY_RULE_ASKS` once voters govern). */
  async setLawPolicy(policy: LawPolicy | null): Promise<void> { await this.act('law policy', [this.lawPolicyAct(policy)]) }
  /** The `ShownRecord` for `(program, law)`, or null if never shown. */
  shownLaw(program: Uint8Array | string, law: Uint8Array | string): ShownRecord | null { return this.session.shownLaw(idHex(program), idHex(law)) }
  /** Whether `program` is currently shown to keep `law`, accounting for convictions and transitive lemmas. */
  isLawShown(program: Uint8Array | string, law: Uint8Array | string): boolean { return this.session.isLawShown(idHex(program), idHex(law)) }
  /** Enumerate authority `shown` law rows, optionally filtered by `program`, `law`, and/or `standingOnly`. */
  shownLaws(filter: ShownLawFilter = {}): readonly ShownRecord[] {
    const shown = this.session.authority?.latest().registers.shown
    if (!shown) return []
    const program = filter.program !== undefined ? idHex(filter.program) : undefined
    const law = filter.law !== undefined ? idHex(filter.law) : undefined
    const out: ShownRecord[] = []
    for (const record of shown.values()) {
      if (program !== undefined && record.program !== program) continue
      if (law !== undefined && record.law !== law) continue
      if (filter.standingOnly && !isLawShown(shown, record.program, record.law)) continue
      out.push(record)
    }
    return out
  }
  /** Enumerate phase-1 anti-copying commitments (`law_commit`), optionally filtered by `(program, law)`. */
  lawCommits(filter: { readonly program?: Uint8Array | string; readonly law?: Uint8Array | string } = {}): readonly LawCommitEntry[] {
    const commits = this.session.authority?.latest().registers.lawCommits
    if (!commits) return []
    const wantKey = filter.program !== undefined && filter.law !== undefined ? shownId(idHex(filter.program), idHex(filter.law)) : undefined
    const out: LawCommitEntry[] = []
    for (const [key, commit] of commits.entries()) {
      const sep = key.indexOf(':')
      if (sep < 0) continue
      const shownKey = key.slice(0, sep), checker = key.slice(sep + 1)
      if (wantKey !== undefined && shownKey !== wantKey) continue
      out.push({ shownKey, checker, commit })
    }
    return out
  }
  /** Phase-1 anti-copying commitment by an enrolled checker for `(program, law)` (`law_commit`). */
  async commitLawCheck(
    params: { readonly program: Uint8Array | string; readonly law: Uint8Array | string; readonly proof: Uint8Array | string; readonly marks: Uint8Array | string },
    options?: { readonly authorTimeMs?: number },
  ): Promise<void> {
    const result = await this.session.commitLawCheck(
      { program: idHex(params.program), law: idHex(params.law), proof: idHex(params.proof), marks: idHex(params.marks) },
      options,
    )
    if (!result.ok) throw Object.assign(new Error(`law commit refused: ${result.code}` + ('reason' in result && result.reason ? `: ${result.reason}` : '')), { code: result.code })
  }
  /** Unified letting-in call (`law_show`: `by: 'proof' | 'claims' | 'lemma'`). */
  async showLaw(
    params:
      | { readonly program: Uint8Array | string; readonly law: Uint8Array | string; readonly lawSpec: Law; readonly by: 'proof'; readonly from: Uint8Array | string; readonly bound?: Uint8Array; readonly partition?: 'public' | 'private' }
      | { readonly program: Uint8Array | string; readonly law: Uint8Array | string; readonly by: 'claims'; readonly from: Uint8Array | string; readonly marks: Uint8Array | string; readonly output?: Uint8Array | string; readonly claims: readonly LawClaim[] }
      | { readonly program: Uint8Array | string; readonly law: Uint8Array | string; readonly by: 'lemma'; readonly from: Uint8Array | string },
    options?: { readonly authorTimeMs?: number },
  ): Promise<ShownRecord> {
    const program = idHex(params.program), law = idHex(params.law), from = idHex(params.from)
    if (params.by === 'proof') {
      return await this.session.showLaw({ program, law, lawSpec: params.lawSpec, by: 'proof', from, ...(params.bound ? { bound: params.bound } : {}), ...(params.partition ? { partition: params.partition } : {}) }, options)
    }
    if (params.by === 'claims') {
      return await this.session.showLaw({ program, law, by: 'claims', from, marks: idHex(params.marks), ...(params.output !== undefined ? { output: idHex(params.output) } : {}), claims: params.claims }, options)
    }
    return await this.session.showLaw({ program, law, by: 'lemma', from }, options)
  }
  /** Permanently convict a false `shown` record by `L + 1` enrolled checkers (`law_convict`). */
  async convictLaw(
    params: { readonly program: Uint8Array | string; readonly law: Uint8Array | string; readonly proof: Uint8Array | string; readonly reason: string; readonly refuters: readonly PrincipalId[]; readonly signatures: readonly string[] },
    options?: { readonly authorTimeMs?: number },
  ): Promise<ShownRecord> {
    return await this.session.convictLaw({ program: idHex(params.program), law: idHex(params.law), proof: idHex(params.proof), reason: params.reason, refuters: params.refuters, signatures: params.signatures }, options)
  }
  /** Verify `accountId(first) === at` and return all standing authority `shown` laws for `first.program` (Spec 28 §13.9). */
  accountLaws(at: Uint8Array, first: First): { readonly program: Uint8Array; readonly standing: readonly ShownRecord[] } {
    if (!equalBytes(accountId(first), fixedBytes(at))) throw new Error('ACCOUNT_FIRST_MISMATCH: First does not hash to this account id')
    return { program: first.program, standing: this.shownLaws({ program: first.program, standingOnly: true }) }
  }

  /**
   * Propose acts that need the voters (`RULE_WORDS`, `PEOPLE_WORDS`), as one of them: they apply together, once more than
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
  get rulesStand(): RulesStand { return rulesStand(this.session.authority!.latest().registers, this.domain) }
  /**
   * What a change that waits makes of entries that are still open here, each tried under the rules of now and under those. They come as they would be entered: with the
   * signatures of others, and null where this device's own key signs (`signDrawn`). `keys`: as for `submit`, those of signers whom the log may not know yet. It says what this device knows now, and is no promise: the state goes on until then.
   */
  async foretell(change: WaitingChange, open: readonly SignedEntry[], keys: readonly Uint8Array[] = []): Promise<readonly Foretold[]> {
    this.session.passKeys(keys.map(key => ['ml-dsa-65', key]))
    const now = await this.change({}) as Extract<AuthorityAssertion, { relation: 'rebind' }>
    return foretell({ session: this.session, domain: this.domain, any: this.#any }, now, change, open, {
      rulesOf: act => rulesOf(this.session.logId, this.domain, act), entry: it => this.entryOf(it),
    })
  }
  /** Names the rules in force and who decides about them: another name, other rules (`NoticeWatch`). */
  get rulesName(): string {
    const { programHash, revision } = this.inForce
    return JSON.stringify([programHash, revision, rulesAbove(this.session.authority!.latest().registers, this.domain).map(rule => rule.id).sort()])
  }
  /** Put a change that waited out its notice into force: anybody who belongs to the log may. If what it changes is different by now, the voters are asked again. */
  async carryOut(id: string): Promise<void> { await this.act('change', [{ relation: 'carry_out', proposalId: id }]) }
  /**
   * Be against a proposal from now on, as one of the voters, also after having agreed and while it waits. If too few are left who agree, it is decided no longer, and waits anew if
   * enough agree again. What is not decided yet goes altogether once whoever proposed it takes it back.
   */
  async withdraw(id: string): Promise<void> {
    const { proposals, accounts } = this.session.authority!.latest().registers, p = proposals.get(id), me = this.session.identity.id, account = accounts.get(me)
    const mine = p !== undefined && p.passed === undefined && p.proposerKey === (account === undefined ? deviceSubjectOf(me) : accountSubject(account))
    await this.act('withdrawal', [mine ? { relation: 'withdraw_proposal', proposalId: id } : { relation: 'voice', proposalId: id, says: 'no' }])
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
   * The ledger whose vaults check this one, when these acts change the money book they know it by; null when
   * they do not. What the rules above it say is no concern of theirs. No later state could stand there, so a vault only closes, by the last that did (Spec 07
   * §8). Whether there is a vault yet cannot be seen from here: that its config allows for one is enough.
   */
  strandsVault(acts: readonly AuthorityAssertion[]): { readonly logId: Uint8Array; readonly domainId: string } | null {
    const now = this.inForce, { home } = configOf(now), known = bookOfDigest(bookUnder(this.rules))
    if (!home) return null
    const same = (a: Extract<AuthorityAssertion, { relation: 'rebind' }>) => {
      try { return equalBytes(bookOfDigest(bookUnder(rulesOf(this.session.logId, this.domain, a))), known) } catch { return false }
    }
    return acts.some(a => a.relation === 'rebind' && a.topics.some(t => now.topics.includes(t)) && !same(a)) ? home : null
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
    if (!options.closesVault && this.strandsVault(acts)) throw new Error('VAULT_WOULD_CLOSE: vaults know this ledger by the money book this changes, and could only close')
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
  /** The same, done alone by whoever may. Where voters govern the ledger it is refused with `AUTHORITY_RULE_ASKS`. */
  async setSource(name: string, source: SourceOfLedger | null): Promise<void> { await this.act('source', [this.sourceAct(name, source)]) }

  /** What a program needs that stands below the ledger's rules and is asked this, as it says itself. A `Wallet` and whoever draws up a deal (`draw`) ask it. */
  async needs({ program, config, input }: AskBelow): Promise<Needs> {
    const needs = await this.session.boundBelow(this.#any, { module: REF + toHex(program), config, input })
    if (!needs) throw new RangeError('LEDGER_WORK_TOO_LARGE')
    return { fuel: needs.fuel, uses: needs.uses.map(topicUse), signers: [...needs.signers] }
  }
  /** The entry that a signed deal comes in, as the ledger stands now. `content`: what it declares beside its programs (`Write.content`). */
  async entryOf(entry: SignedEntry, content: readonly string[] = []): Promise<LedgerEntry> {
    const terms = await this.terms()
    // Larger than every replica takes is an error here, before anybody writes it
    const fits = (bytes: Uint8Array) => { if (bytes.length > MAX_PART_BYTES) throw new RangeError(`LEDGER_ENTRY_TOO_LARGE: more than ${MAX_PART_BYTES} bytes`) }
    const book = bookAsked(terms, entry)
    fits(book.input)
    const payload = entryPayload(terms, entry, book, await this.needs(book))
    fits(payload)
    // Whoever announces another book shows both
    const programs = [...contentOf(terms, entry), ...entry.own.book ? [this.config.book] : []].map(toHex)
    return { payload, content: [...new Set([...programs, ...content.map(hash => toHex(hashOf(hash.startsWith(REF) ? hash : REF + hash)))])] }
  }

  /**
   * Write one deal. It applies provisionally at once. `commandId` makes the request retryable. The deal's
   * own `once` is what lets it happen a single time, however often and by whomever it is written.
   */
  async submit(entry: SignedEntry, { approved, keys = [], content = [], ...options }: Write): Promise<SubmitResult> {
    const { deal } = entry, made = await this.entryOf(entry, content)
    if (deal.signers.some(who => equalBytes(who, this.me)) && !(approved && equalBytes(approved, idOf(entry))))
      throw Object.assign(new Error('LEDGER_NOT_APPROVED: to enter this is to sign it, and nobody on this device agreed to it'), { code: 'LEDGER_NOT_APPROVED' })
    const shows = options.shown ? showsOf(options.shown) : 0
    if (shows > deal.shows) throw new RangeError(`LEDGER_SHOWS_MORE:${shows}>${deal.shows}`)
    this.session.passKeys(keys.map(key => ['ml-dsa-65', key]))
    const factId = await this.host.write(this.#book, made, options)
    return { factId, outcome: this.outcome(factId) ?? 'pending' }
  }

  /** The most an entry can count, as the rules tell from its payload alone. It throws for one that no replica would run to its end. */
  async bound(payload: Uint8Array): Promise<bigint> {
    void this.inForce
    const bound = await this.session.boundOf(this.#any, payload)
    if (!bound) throw new RangeError('LEDGER_WORK_TOO_LARGE')
    return BigInt(bound.fuel)
  }

  #ask(questions: readonly BookQuestion[]) { return { name: BOOK_QUESTIONS, ask: encodeBookQuestions(questions), topics: bookTopicsAsked(questions).map(own => topicIn(this.#book, own)) } }
  /**
   * What the money book answers about the state as this replica has folded it (provisional). All answers are about one state.
   * Whatever part of it this replica lacks is loaded; it throws rather than answer wrongly.
   */
  async read<const Q extends readonly BookQuestion[]>(...questions: Q): Promise<Answers<Q>> {
    void this.inForce
    return decodeBookAnswers(questions, await this.session.query(this.#book, this.#ask(questions)) as Uint8Array)
  }
  /** The same at the domain's final cut. Nothing is final while the history is disputed (`dispute`). */
  async readFinal<const Q extends readonly BookQuestion[]>(...questions: Q): Promise<FinalRead<Answers<Q>>> {
    void this.inForce
    if (this.dispute()) return { kind: 'pending', reason: 'disputed' }
    const read = await this.session.queryFinal(this.#book, this.#ask(questions))
    return read.kind === 'final' ? { kind: 'final', cut: read.cut, answers: decodeBookAnswers(questions, read.value as Uint8Array) } : read
  }

  /** What the rules answer, which know nothing of money. */
  async #rules<const Q extends readonly RulesQuestion[]>(...questions: Q): Promise<{ -readonly [I in keyof Q]: RulesAnswer<Q[I]> }> {
    void this.inForce
    return decodeRulesAnswers(questions, await this.session.query(this.#any, { name: RULES_QUESTIONS, ask: encodeRulesQuestions(questions), topics: rulesTopicsAsked(questions).map(own => topicIn(this.domain, own)) }) as Uint8Array)
  }
  /** What an entry must keep here, by the rules and by the money book. */
  async limits(): Promise<RulesLimits & Pick<BookLimits, 'bounds'>> {
    const [[rules], [{ bounds }]] = await Promise.all([this.#rules({ kind: 'limits' }), this.read({ kind: 'limits' })])
    return { ...rules, bounds }
  }
  /** Since when and why what somebody has of an asset is frozen, or null. */
  async frozen(owner: Uint8Array, resourceId: Uint8Array): Promise<Frozen | null> { return (await this.#rules({ kind: 'frozen', owner, resourceId }))[0] }
  /** What stands in the state of an account's program; null: nothing. */
  async state(at: Uint8Array, key: Uint8Array): Promise<Uint8Array | null> { return (await this.read({ kind: 'state', account: at, rowKey: key }))[0] }
  /** The module of a contract, or null where nobody here has it. */
  async module(program: Uint8Array): Promise<Uint8Array | null> {
    const hash = toHex(program), read = () => readBlobDag(this.cas, hash, 'any').catch(() => null)
    return await read() ?? (await this.session.fetchContent([hash]).catch(() => null), await read())
  }
  /** The contracts that match `filter`, by their account's id (hex), each with its program (hex). */
  async contracts({ at, program, named }: ContractFilter = {}): Promise<Map<string, string>> {
    void this.inForce
    return this.tables.read(match => {
      const all = match('contracts', { at, program })
      // Whom its state names stands in its rows
      const about = named && new Set(match('state', { at, named }).map(({ key }) => toHex(key[0]!)))
      return new Map(all.map(({ key, row }) => [toHex(key[0]!), toHex(row)] as const).filter(([id]) => !about || about.has(id)))
    })
  }
  /** All that stands in the state of an account's program, by its key (hex), as this replica has folded it (provisional). */
  async stateOf(at: Uint8Array): Promise<Map<string, Uint8Array>> {
    void this.inForce
    return new Map((await this.tables.find('state', { at })).map(({ key, row }) => [toHex(key[1]!), row]))
  }
  /**
   * What is set aside in accounts under terms (`terms.ts`) and names `named`: as its owner, as one who may take it, or as where it goes. By default all of it.
   * Empty where this ledger's apps use no such program.
   */
  async lots(named?: Uint8Array, program = this.termsProgram): Promise<terms.Lot[]> {
    if (!program) return []
    void this.inForce
    return this.tables.read(match => {
      const contracts = new Set(match('contracts', { program }).map(({ key }) => toHex(key[0]!)))
      if (contracts.size === 0) return []
      return match('state', named ? { named } : {}).flatMap(({ key, row }) =>
        contracts.has(toHex(key[0]!)) && equalBytes(key[1]!, terms.TERMS_KEY) ? [terms.lot(program, key[0]!, row)] : [])
    })
  }

  /** Every resource defined here, and how much of it there is (provisional). */
  async assets(): Promise<Asset[]> {
    void this.inForce
    return this.tables.read(match => {
      const supply = new Map(match('supply').map(({ key, row }) => [toHex(key[0]!), row]))
      return match('definitions').map(({ key, row }) => ({ definition: row, supply: supply.get(toHex(key[0]!)) ?? { totalMinted: 0n, totalBurned: 0n, circulating: 0n } }))
    })
  }

  /** The account of whoever's key this is (Spec 28 §13.8), as it stands on this replica: with what begins it while it has not. */
  async personOf(key: Uint8Array): Promise<Asking> {
    const program = this.accountProgram
    if (!program) throw new TypeError('LEDGER_NO_ACCOUNT_PROGRAM')
    const it = personOf(program, key)
    return (await this.state(it.at, RULES_KEY)) !== null ? { ...it, first: null } : it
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

const DAY_MS = 86_400_000
type Bound = { readonly module: string; readonly config?: unknown }
const REF = 'cas:sha256-'
const HEX64 = /^[0-9a-f]{64}$/u
const idHex = (value: Uint8Array | string): string => {
  if (typeof value === 'string') {
    if (!HEX64.test(value)) throw new RangeError('INVALID_ID: expected 64 lowercase hex characters')
    return value
  }
  return toHex(fixedBytes(value))
}
const hashOf = (ref: string) => fromHex(ref.slice(REF.length))
const configBytes = (b: Bound) => fromHex((b.config as { readonly program: string }).program)
const configOf = (b: Bound) => RulesConfig.decode(configBytes(b))
const rulesOf = (logId: string, domainId: string, b: Bound): LedgerRules => ({ logId: fromHex(logId), domainId, config: configBytes(b), module: hashOf(b.module) })
const bookUnder = ({ logId, domainId, config }: LedgerRules): BookOf => { const { book, bookConfig } = RulesConfig.decode(config); return { logId, domainId, program: book, config: bookConfig } }
