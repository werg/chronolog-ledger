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
  BATCH_LIMITS, factFuelOf, proposalIdOf, putGenesis, sequenceBatchDigest,
  type AuthorityAssertion, type BindRegister, type DomainLogGenesis, type FinalCut, type LogApplicationSession, type LogSession, type LogSessionSnapshot, type SignerChange,
} from '@chronolog/peer-session'
import type { ContentAddressedStore } from '@chronolog/peer-session/kernel'
import {
  CHECKABLE_FUEL, decodeAnswers, decodeLedgerConfig, effectId, encodeEvidence, encodeGenesis, encodeLedgerCbor, encodeLedgerConfig, encodeLedgerImport, encodePayload, encodeQuestions, encodeSignedStatement,
  encodeTransaction, encodeTransitionIntent, equalBytes, fromHex, holderOf, LEDGER_QUESTIONS, MAX_PART_BYTES, objectPrincipal, principalId, rulesHash, sigPayload, toHex, topic, topicsAsked, txId,
  type Answer, type CborVal, type GenesisForm, type GrantRecord, type HeldRef, type IntentBody, type LaidRow, type LedgerConfig, type LedgerImport, type LedgerLimits, type LedgerRules, type Question,
  type ResourceDescriptor, type SignedStatement, type SupplyRecord, type TransitionIntent, type U256, type VersionedObject,
} from '@chronolog-ledger/core'
import { LedgerTables, LEDGER_ROWS, type ObjectFilter, type RowFilter } from './tables.js'
import { LEDGER_DOMAIN, LEDGER_TOPICS } from './topics.js'
import { handToVoters } from './voters.js'

/** How long a proposal waits for the voters unless it says otherwise. */
const PROPOSAL_MS = 7 * 24 * 60 * 60 * 1000
/** All of a ledger's topics have one program: any of them stands for it. */
const ANY = LEDGER_TOPICS[0]
export const TRANSITION = 'transition'

export type { ObjectFilter, RowFilter } from './tables.js'
export { LEDGER_DOMAIN, LEDGER_FACT_FUEL, LEDGER_TOPICS, ledgerPageTopics } from './topics.js'

/** The ledger an intent is for, the authority cut it names, the most fuel it may count, and whose signature on the entry counts for what is in it (`LedgerSession.author`). */
export interface LedgerTerms { readonly logId: Uint8Array; readonly domainId: string; readonly authorityCutMs: bigint; readonly maxFuel: bigint; readonly author: Uint8Array | null }

/** One signed ledger transition and what it brings with it. */
export interface LedgerTransition {
  readonly intent: TransitionIntent
  /** ML-DSA-65 public keys of the required signers and the statements' signers. */
  readonly keys: readonly Uint8Array[]
  /** The signed statements the intent names, in its order. */
  readonly statements?: readonly SignedStatement[]
  /** The rows of other ledgers the intent names, in its order. */
  readonly imports?: readonly LedgerImport[]
  /** What shows the findings among the statements (`encodeEvidence`), in their order. */
  readonly evidence?: readonly Uint8Array[]
}

/** One larger than every replica takes is an error here, before anybody writes it. */
function fits(what: Uint8Array | CborVal): void {
  const n = (what instanceof Uint8Array ? what : encodeLedgerCbor(what)).length
  if (n > MAX_PART_BYTES) throw new RangeError(`LEDGER_PART_TOO_LARGE:${n}>${MAX_PART_BYTES}`)
}
/** The bytes of the entry that a transition makes. */
export function transitionPayload({ intent, keys, statements = [], imports = [], evidence = [] }: LedgerTransition): Uint8Array {
  for (const part of [encodeTransitionIntent(intent), ...statements.map(encodeSignedStatement), ...imports.map(encodeLedgerImport), ...evidence]) fits(part)
  return encodePayload(encodeTransaction({ intent, keys, statements, imports }), evidence)
}

/** The message a required signer signs for `body`: the 32-byte signature payload. A statement's signers sign its digest itself. */
export const intentMessage = (body: IntentBody) => sigPayload(body.logId, body.domainId, txId(body))

export interface SubmitResult {
  readonly factId: string
  /** `accepted` or the refusal code, provisionally: final once `status(factId)` is `final`. `pending` while this replica lacks something the entry needs. */
  readonly outcome: string
  /** What each guarded object it used up wrote to the outside, if it was accepted. */
  readonly effects: readonly EffectRef[]
}
/** An effect of a contract: with whom it lies, and Chronolog's id of it, by which a service delivers it only once. */
export interface EffectRef { readonly holder: Uint8Array; readonly effectId: Uint8Array }
export type Intention = NonNullable<Answer<Extract<Question, { kind: 'intention' }>>>

/** What was read, or why there is nothing final yet. */
export type FinalRead<T> = { readonly kind: 'final'; readonly cut: FinalCut; readonly answers: T } | { readonly kind: 'pending'; readonly reason: string }
type Answers<Q extends readonly Question[]> = { -readonly [I in keyof Q]: Answer<Q[I]> }

/**
 * Two histories of one ledger, each certified by its committee. It takes members with a third of the
 * weight or more who lie (on a crash-tolerant committee or with one orderer, a single one).
 */
export interface Dispute {
  /** False while nobody has said which history goes on. True once a step of the log's signers named who orders now and that one goes on from the other history: this replica must start again with an empty store. */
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
  /** The transaction (its id) that this device's person agreed to. One that names them as a signer needs it: to enter it is to sign it. A `Wallet` gives it after its review. */
  readonly approved?: Uint8Array
}
/** The replica a ledger runs on, and the only thing its kinds do differently. */
export interface LedgerHost {
  readonly session: LogSession
  readonly genesis: DomainLogGenesis
  readonly cas: ContentAddressedStore
  /** Author a transition in `topic` and return the entry's id once it is folded here, provisionally. */
  write(topic: string, input: Uint8Array, write: Omit<Write, 'approved'>): Promise<string>
}

/** An app's session: its outbox keeps the write on the device and syncs it with the page's log service and peers. */
const onPage = (app: LogApplicationSession): LedgerHost => ({
  session: app.session, genesis: app.genesis, cas: app.cas,
  async write(topic, input, { commandId, ...at }) {
    const operation = await app.submit({ updates: [{ topic, command: TRANSITION, input }], operationId: commandId, ...at })
    await operation.materialized()
    return operation.id
  },
})

/** A resource this ledger defines, and how much of it there is. */
export interface Asset { readonly definition: ResourceDescriptor; readonly supply: SupplyRecord }
/** A capability someone was given over another's belongings, and what is left of it now (null: no limit). */
export interface Allowance { readonly object: VersionedObject; readonly record: GrantRecord; readonly left: U256 | null; readonly ended: boolean }

export class LedgerSession {
  readonly session: LogSession
  readonly cas: ContentAddressedStore
  readonly genesis: DomainLogGenesis
  private readonly tables: LedgerTables<LogSessionSnapshot>
  /** The principal of this device's key. */
  private readonly me: Uint8Array
  private constructor(private readonly host: LedgerHost, readonly domain: string) {
    const { session } = host
    this.me = principalId(session.identity.publicKey)
    this.session = session
    this.genesis = host.genesis
    this.cas = host.cas
    this.tables = new LedgerTables({
      now: () => session.captureSnapshot(),
      changes: (from, to, take) => session.changes(domain, ANY, LEDGER_ROWS, from, to, take),
      same: (a, b) => a.stateRoot === b.stateRoot,
      done: snapshot => { session.releaseSnapshot(snapshot.pinId) },
    })
  }

  /** The ledger of an app's page. The page's log reserves a domain for it (`ledgerPageTopics`); an owner then binds the ledger once (`bind`). */
  static on(app: LogApplicationSession, options: { readonly domain?: string } = {}): LedgerSession { return LedgerSession.over(onPage(app), options) }
  /** The ledger of any replica; `openLedger` makes the ones this process holds itself. */
  static over(host: LedgerHost, options: { readonly domain?: string } = {}): LedgerSession { return new LedgerSession(host, options.domain ?? LEDGER_DOMAIN) }

  /** The binding in force, or null while nobody has made a ledger here (an authority act, which this replica may not hold yet). */
  get binding(): BindRegister | null {
    const bound = this.session.authority?.latest().registers.bindings.get(ANY)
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
  async terms(): Promise<LedgerTerms> { return { logId: fromHex(this.session.logId), domainId: this.domain, authorityCutMs: 0n, maxFuel: (await this.limits()).maxFuel, author: this.author } }
  /** Whose signature on this device's entries counts for what is in them; null where the ledger's steps are checked by others, who don't see it yet (Spec 03 §2.1). */
  get author(): Uint8Array | null { return this.binding && this.config.checkable ? null : this.me }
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
    const most = BigInt(factFuelOf(this.session.domains.find(d => d.domain === this.domain))), wanted = c.checkable ? CHECKABLE_FUEL : 10_000_000n
    if (c.maxFuel !== undefined && c.maxFuel > most) throw new RangeError(`LEDGER_FUEL_ABOVE_DOMAIN:${c.maxFuel}>${most}`)
    return { maxFuel: wanted < most ? wanted : most, programs: 'open', sources: [], checkable: null, ...c }
  }

  /**
   * Make the ledger: bind `program`, a module's bytes (`loadLedgerProgram`), to the ledger's topics. The binding names the genesis and never a state: the module
   * makes the first state from it on every device, and refuses one that its rules do not allow. An authority act: the caller needs `bind` (owner or
   * admin). Where a group has the log (`governedBy`) the same act hands it to them, and it is the last the owner does alone.
   */
  async bind(program: Uint8Array, genesis: GenesisForm | Uint8Array = {}, config: Partial<LedgerConfig> = {}): Promise<void> {
    const module = await this.putContent(program), initialState = await this.putContent(genesis instanceof Uint8Array ? genesis : encodeGenesis(genesis))
    await this.act('ledger bind', [
      { relation: 'bind', domain: this.domain, topics: LEDGER_TOPICS, interpreter: 'batch', module, exportName: 'default', imports: {}, builtins: {}, initialState,
        config: { program: toHex(encodeLedgerConfig(this.rulesFrom(config))), limits: BATCH_LIMITS } },
      ...handToVoters(this.session.authority!.latest().registers),
    ], [module, initialState])
  }

  /**
   * The act that changes the ledger's program or its config, for `propose` or an owner's own `session.submitAuthority`. The state goes over
   * as it is: a program that cannot take it over does not come into force, and the one before it goes on.
   */
  async change(next: { readonly program?: Uint8Array; readonly config?: Partial<LedgerConfig> }): Promise<AuthorityAssertion> {
    const now = this.inForce, module = next.program ? await this.putContent(next.program) : now.module
    if (this.session.host && next.program) await this.session.publishContent([module.slice('cas:sha256-'.length)])
    const config = next.config ? { program: toHex(encodeLedgerConfig(this.rulesFrom({ ...this.config, ...next.config }))), limits: (now.config as { limits: typeof BATCH_LIMITS }).limits } : now.config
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
   * Agree to a proposal or a step, as one of the voters. The one that completes the number puts it into force.
   * Like `propose`, it refuses what leaves a vault only to close, unless the caller says it knows.
   */
  async endorse(proposalId: string, options: { readonly closesVault?: true } = {}): Promise<void> {
    const { proposals, signersAsks } = this.session.authority!.latest().registers
    this.requireNoVaultCloses(proposals.get(proposalId)?.assertions ?? [], options)
    await this.act('endorsement', [signersAsks.has(proposalId) ? { relation: 'signers_say', ask: proposalId, word: { yes: {} }, step: this.lastStep } : { relation: 'endorse', proposalId }])
  }
  private requireNoVaultCloses(acts: readonly AuthorityAssertion[], options: { readonly closesVault?: true }) {
    if (!options.closesVault && this.strandsVault(acts)) throw new Error('VAULT_WOULD_CLOSE: vaults know this ledger by the rules this changes, and could only close')
  }

  /**
   * Write one transition. It applies provisionally at once. `commandId` makes the request retryable, and the ids of its effects come from it. The transition's
   * own `once` is what lets it happen a single time, however often and by whomever it is written.
   */
  async submit(transition: LedgerTransition, { approved, ...options }: Write): Promise<SubmitResult> {
    void this.inForce
    const { body } = transition.intent
    if (body.requiredSigners.some(who => equalBytes(who, this.me)) && !(approved && equalBytes(approved, txId(body))))
      throw Object.assign(new Error('LEDGER_NOT_APPROVED: to enter this is to sign it, and nobody on this device agreed to it'), { code: 'LEDGER_NOT_APPROVED' })
    // An entry stands in one of the topics it uses. The account with the mark of `once` always is one
    const factId = await this.host.write(topic('account', body.once.at), transitionPayload(transition), options)
    const outcome = this.outcome(factId) ?? 'pending'
    return { factId, outcome, effects: outcome === 'accepted' ? this.effectsOf(factId, body) : [] }
  }

  /** The effects of an accepted transition: one for each guarded object it used up, by the slot the rules give it. */
  effectsOf(factId: string, body: IntentBody): EffectRef[] {
    const request = this.session.requestOf(this.domain, factId)
    if (!request) return []
    return body.consumedInputs.flatMap(({ object: r }) => {
      const holder = objectPrincipal(r.objectId)
      return r.holder && equalBytes(r.holder, holder) ? [{ holder, effectId: effectId(fromHex(request), r) }] : []
    })
  }

  /** The most a payload can count, as the program tells from its bytes alone. It throws for one that no replica would run to its end. */
  async bound(payload: Uint8Array): Promise<bigint> {
    void this.inForce
    const bound = await this.session.boundOf(this.domain, ANY, payload)
    if (!bound) throw new RangeError('LEDGER_WORK_TOO_LARGE')
    return BigInt(bound.fuel)
  }

  /**
   * What the program answers about the state as this replica has folded it (provisional). All answers are about one state.
   * Whatever part of it this replica lacks is loaded; it throws rather than answer wrongly.
   */
  async read<const Q extends readonly Question[]>(...questions: Q): Promise<Answers<Q>> {
    void this.inForce
    return decodeAnswers(questions, await this.session.query(this.domain, ANY, ask(questions)) as Uint8Array)
  }
  /** The same at the domain's final cut. Nothing is final while the history is disputed (`dispute`). */
  async readFinal<const Q extends readonly Question[]>(...questions: Q): Promise<FinalRead<Answers<Q>>> {
    void this.inForce
    if (this.dispute()) return { kind: 'pending', reason: 'disputed' }
    const read = await this.session.queryFinal(this.domain, ANY, ask(questions))
    return read.kind === 'final' ? { kind: 'final', cut: read.cut, answers: decodeAnswers(questions, read.value as Uint8Array) } : read
  }

  /** What a transaction must keep here, by the config and by the program. */
  async limits(): Promise<LedgerLimits> { return (await this.read({ kind: 'limits' }))[0] }
  /** A live object where the caller knows whose it is (a kit plan's outputs say it), or by its id alone (hex); null when there is none. */
  async object(which: Pick<HeldRef, 'holder' | 'objectId'> | Pick<VersionedObject, 'objectId' | 'ownership'> | string): Promise<VersionedObject | null> {
    if (typeof which === 'string') return (await this.tables.find('objects', { id: fromHex(which) }))[0]?.row ?? null
    return (await this.read({ kind: 'object', holder: 'holder' in which ? which.holder : holderOf(which.ownership, which.objectId), objectId: which.objectId }))[0]
  }
  /** The live objects, or those that match `filter`, by id. */
  async objects({ owner, program, grantor, asset, named }: ObjectFilter = {}): Promise<VersionedObject[]> {
    void this.inForce
    return (await this.tables.find('objects', { owner, contract: program, grantor, asset, named })).map(o => o.row)
  }
  /** A row that was laid, by id (hex), as long as something is left in it. */
  async row(id: string): Promise<LaidRow | null> { return (await this.read({ kind: 'row', rowId: fromHex(id) }))[0] }
  /** The rows that somebody laid, or that their terms name them in, by id (hex). */
  async rows({ owner, named, asset }: RowFilter = {}): Promise<Map<string, LaidRow>> {
    void this.inForce
    return new Map((await this.tables.find('rows', { owner, named, asset })).map(({ key, row }) => [toHex(key[0]!), row]))
  }

  /**
   * The allowances over what a principal, or an object's account, owns, and the powers to act for it,
   * with what is left of each (provisional). `ended` ones, which were revoked or came from one that
   * was, are of no use to anyone but still exist.
   */
  async allowances(grantor: Uint8Array): Promise<Allowance[]> {
    const objects = await this.objects({ grantor }), timeMs = BigInt(this.session.nowMs())
    const grants = await this.read(...objects.map(o => ({ kind: 'grant' as const, giver: o.capability!.giver, timeMs, objectId: o.objectId })))
    return objects.flatMap((object, i) => {
      const grant = grants[i]
      return grant ? [{ object, record: grant.grants[0]!, left: grant.left, ended: grant.grants.some(g => g.revoked) }] : []
    })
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

  /** What a settled contract wrote to the outside, once that is final here, else null. Whoever delivers it demands this and remembers the id. */
  async finalEffect({ holder, effectId }: EffectRef): Promise<Intention | null> {
    const read = await this.readFinal({ kind: 'intention', holder, effectId })
    return read.kind === 'final' ? read.answers[0] : null
  }

  /** An entry's standing; a disputed decision is only `provisional`. */
  status(factId: string): ReturnType<LogSession['factStatus']> {
    const status = this.session.factStatus(this.domain, factId)
    if (status !== 'final' && status !== 'accepted') return status
    return this.dispute()?.facts.some(f => f.factId === factId) ? 'provisional' : status
  }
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
    const command = this.session.finalCommand(this.domain, factId) ?? this.session.provisionalCommands(this.domain).find(c => c.factId === factId)
    const [part] = command?.parts ?? []
    return part?.outcome === undefined ? undefined : part.outcome === 'accepted' ? 'accepted' : part.reason ?? 'refused'
  }
  /** Chronolog's checkpoint of the ledger domain. */
  async exportCheckpoint() { return this.dispute() ? null : await this.session.exportCheckpoint(this.domain) }
}

const ask = (questions: readonly Question[]) => ({ name: LEDGER_QUESTIONS, ask: encodeQuestions(questions), topics: topicsAsked(questions) })
type Bound = { readonly module: string; readonly config?: unknown }
const configBytes = (b: Bound) => fromHex((b.config as { readonly program: string }).program)
const configOf = (b: Bound) => decodeLedgerConfig(configBytes(b))
const rulesOf = (logId: string, domainId: string, b: Bound): LedgerRules => ({ logId: fromHex(logId), domainId, config: configBytes(b), module: fromHex(b.module.slice('cas:sha256-'.length)) })
