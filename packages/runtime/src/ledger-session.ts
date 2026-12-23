/**
 * The ledger on a Chronolog page log: a thin layer over `LogSession`, whether this process holds the
 * replica itself (`openLedger`) or an app's page does (`LedgerSession.on`, its application session). Chronolog orders the facts,
 * authenticates authors, folds, decides finality (from anchors, or by the domain's certified batches)
 * and checkpoints the log; the ledger
 * contributes one pinned program (the bundled transition kernel, `@chronolog-ledger/ledger-program`)
 * on its domain's `ledger` topic, and the closed `chronolog/effects` program on the same domain for
 * what settled transitions release to the outside. Predicates run on the pinned CRL interpreter, which the log's registry names
 * (`ledgerRegistration`) and the ledger domain lists in its `uses`.
 *
 * Writes apply provisionally at once (`submit` returns the provisional outcome); finality is opt-in
 * (`status`, `readFinal`, `finalRelease`). Replicas sync peer to peer (`reconcilePeerSessions`).
 */
import {
  DEFAULT_RUNTIME_MANIFEST, domainLabel, domainPrivacyAt, domainUsesAt, isSequencePolicy, LOG_BATCH_BYTES, proposalIdOf, registryAt, sequenceBatchDigest, SEQUENCE_REGISTRY, STANDARD_USES,
  type AuthorityAssertion, type DomainLogGenesis, type LogApplicationSession, type LogSession,
} from '@chronolog/peer-session'
import type { ContentAddressedStore } from '@chronolog/peer-session/kernel'
import {
  applicationEffectId, EFFECTS_PROGRAM_REF, EFFECTS_PROGRAM_SOURCE, effectPayloadDigest, readSessionEffects, type VerifiedEffectRelease,
} from '@chronolog/peer-session/effects'
import {
  decodeGrantRecord, decodeVersionedObject, encodeLedgerCbor, encodeLedgerImport, encodeSignedStatement, encodeTransitionIntent, equalBytes, fromHex, MAX_PART_BYTES, rulesHash, sha256, sigPayload, toHex, txId,
  type CborVal, type GrantRecord, type IntentBody, type LedgerImport, type ResourceDescriptor, type SignedStatement, type TransitionIntent, type VersionedObject,
} from '@chronolog-ledger/core'
import {
  CHECKABLE_FUEL, checkableRules, consumptionSlot, EMPTY_TABLES_ROOT, genesisState, isGenesisState, LEDGER_PROGRAM_FORMAT, LedgerState, prollyTablesBackend, readConfig, tableKey,
  type EffectIntention,
  type LedgerGenesis, type LedgerProgramConfig, type LedgerStateJson, type TransitionPayload,
} from '@chronolog-ledger/ledger-program'
import { ObjectIndex, type ObjectFilter } from './object-index.js'
import { readEntries } from './table-reads.js'
import { LEDGER_DOMAIN } from './topics.js'
import { handToVoters } from './voters.js'
import { CRL_INTERPRETER_REF } from './wasm-interpreter.js'

/** The ledger domain's `factFuel`: room for the largest transition with its predicates in wasm. CRL statement fuel (the binding's `maxFuel`) binds first. */
export const LEDGER_FACT_FUEL = 5_000_000

/** How long a proposal waits for the voters unless it says otherwise. */
const PROPOSAL_MS = 7 * 24 * 60 * 60 * 1000

const utf8 = (s: string) => new TextEncoder().encode(s)

/** Builtins the ledger binding enables, at the versions Chronolog's runtime manifest pins. */
export const LEDGER_BUILTINS: Readonly<Record<string, string>> = Object.freeze(Object.fromEntries(
  // prolly: the ledger tables tree (state.ts); cas: its nodes; sqlite: the effects program keeps its releases there.
  ['chronolog:wasm', 'chronolog:crypto', 'chronolog:prolly', 'chronolog:cas', 'chronolog:sqlite'].map(name => {
    const version = (DEFAULT_RUNTIME_MANIFEST.builtins as Readonly<Record<string, string>>)[name]
    if (version === undefined) throw new Error('Chronolog runtime lacks ' + name)
    return [name, version]
  })))

export type { ObjectFilter } from './object-index.js'
export { LEDGER_DOMAIN, ledgerPageTopics } from './topics.js'

/** Content every replica's CAS must hold before it folds the ledger domain (`loadLedgerContent` in Node; a page ships it). */
export interface LedgerContent {
  readonly program: Uint8Array
  readonly interpreter: Uint8Array
}

/** The registry name of the CRL interpreter, and the byte ABI it implements. */
export const CRL_REGISTRY_NAME = 'crl'
export const CRL_PROFILE = 'chronolog-ledger/crl/v1'

/**
 * What a log's authority domain states so a ledger can run in `domain`: the CRL interpreter as a
 * registry entry, the entry among the programs the domain uses, and every way for members to order it.
 * With `seal`, nobody changes what it uses afterwards, so all of them are there from the start: a ledger
 * that begins with one orderer can go over to a committee later (`domain_finality`). Part of the genesis authority (`createLedgerLog`), or an owner's act on an
 * existing log (`LedgerSession.register`). `uses` is what the domain used so far: it must keep naming
 * the verifier that makes the domain final. `registered` are the orders the log's registry has already.
 */
export function ledgerRegistration(domain: string, options: { readonly ref?: string; readonly uses?: readonly string[]; readonly registered?: readonly string[]; readonly seal?: boolean } = {}): AuthorityAssertion[] {
  const orders = [...SEQUENCE_REGISTRY]
  return [
    ...orders.filter(([name]) => !options.registered?.includes(name)).map(([name, entry]) => ({ relation: 'registry_entry' as const, name, ...entry })),
    { relation: 'registry_entry', registry: 'interpreter', name: CRL_REGISTRY_NAME, ref: options.ref ?? CRL_INTERPRETER_REF, profile: CRL_PROFILE },
    { relation: 'domain_uses', domain, uses: [...new Set([...(options.uses ?? STANDARD_USES), ...orders.map(([name]) => name), CRL_REGISTRY_NAME])].sort() },
    ...(options.seal ?? true ? [
      { relation: 'seal' as const, action: `registry:${CRL_REGISTRY_NAME}` as const, resource: 'authority' },
      { relation: 'seal' as const, action: 'uses' as const, resource: domain }] : []),
  ]
}

/** The ledger an intent is for, the authority cut it names, and the most fuel it may count. */
export interface LedgerTerms { readonly logId: Uint8Array; readonly domainId: string; readonly authorityCutMs: bigint; readonly maxFuel: bigint }

/** One signed ledger transition and what it brings with it. */
export interface LedgerTransition {
  readonly intent: TransitionIntent
  /** ML-DSA-65 public keys of the required signers and the statements' signers. */
  readonly keys: readonly Uint8Array[]
  /** The signed statements the intent names, in its order. */
  readonly statements?: readonly SignedStatement[]
  /** The objects of other ledgers the intent names, in its order. */
  readonly imports?: readonly LedgerImport[]
  /** What shows the findings among the statements (`encodeEvidence`), in their order. */
  readonly evidence?: readonly Uint8Array[]
}

/** What the first state may take of the fact that binds it, whose rows are hex there: under 1 MiB of rows. The rest of the fact is small. */
export const MAX_GENESIS_BYTES = LOG_BATCH_BYTES - 64 * 1024
/** One larger than every replica takes is an error here, before anybody writes it. */
const part = (x: CborVal | Uint8Array) => {
  const bytes = x instanceof Uint8Array ? x : encodeLedgerCbor(x)
  if (bytes.length > MAX_PART_BYTES) throw new RangeError(`LEDGER_PART_TOO_LARGE:${bytes.length}>${MAX_PART_BYTES}`)
  return toHex(bytes)
}
export function transitionPayload(t: LedgerTransition): TransitionPayload {
  return {
    intent: part(encodeTransitionIntent(t.intent)),
    keys: t.keys.map(toHex),
    ...(t.statements?.length ? { statements: t.statements.map(s => part(encodeSignedStatement(s))) } : {}),
    ...(t.imports?.length ? { imports: t.imports.map(x => part(encodeLedgerImport(x))) } : {}),
    ...(t.evidence?.length ? { evidence: t.evidence.map(part) } : {}),
  }
}

/** The message a required signer signs for `body`: the 32-byte signature payload. A statement's signers sign its digest itself. */
export const intentMessage = (body: IntentBody) => sigPayload(body.logId, body.domainId, txId(body))

export interface SubmitResult {
  readonly factId: string
  /** `accepted` or the refusal code, provisionally: final once `status(factId)` is `final`. `pending` while this replica lacks something the fact needs. */
  readonly outcome: string
  /** Chronolog's full refusal reason, when refused. */
  readonly detail?: string
  /** Effect ids the transition intends and the same fact releases (to `destination`). */
  readonly effects: readonly string[]
}

/**
 * Two histories of one ledger, each certified by its committee. It takes members with a third of the
 * weight or more who lie (on a crash-tolerant committee or with one orderer, a single one).
 */
export interface Dispute {
  /** False while the log's governance has not said which history goes on. True once it named the other one: this replica must start again with an empty store. */
  readonly lost: boolean
  /** The first batch the histories differ in. */
  readonly fromHeight: number
  /** The members (keys, hex) who signed both; the two certificates that prove it are in `session.finality(domain).sequence.conflicts`. */
  readonly signers: readonly string[]
  /** What this replica had shown as final since then, and with which outcome. None of it is final now. */
  readonly facts: readonly { readonly factId: string; readonly outcome: string }[]
}

export type Part = { readonly topic: string; readonly command: string; readonly input: unknown }
export type Write = { readonly commandId: string; readonly authorTimeMs?: number }
/** The replica a ledger runs on, and the only two things its kinds do differently. */
export interface LedgerHost {
  readonly session: LogSession
  readonly genesis: DomainLogGenesis
  readonly cas: ContentAddressedStore
  /** The ledger topic's state if `part` were written now, or null when it would be refused. */
  preview(part: Part, write: Write): Promise<unknown>
  /** Author the parts as one fact and return its id once it is folded here, provisionally. */
  write(parts: readonly [Part, ...Part[]], write: Write): Promise<string>
}

/** An app's session: its outbox keeps the write on the device and syncs it with the page's log service and peers. */
const onPage = (app: LogApplicationSession): LedgerHost => ({
  session: app.session, genesis: app.genesis, cas: app.cas,
  async preview(part, { commandId, ...at }) {
    const { outcomes, states } = await app.simulate({ updates: [part], operationId: commandId, ...at })
    return outcomes[0]?.outcome === 'accepted' ? states[part.topic] : null
  },
  async write(parts, { commandId, ...at }) {
    const operation = await app.submit({ updates: parts, operationId: commandId, ...at })
    await operation.materialized()
    return operation.id
  },
})

/** A resource this ledger defines, and how much of it circulates. */
export interface Asset { readonly definition: ResourceDescriptor; readonly circulating: bigint }
/** A capability someone was given over another's belongings, and what is left of it. */
export interface Allowance { readonly object: VersionedObject; readonly record: GrantRecord; readonly ended: boolean }

export class LedgerSession {
  readonly session: LogSession
  readonly cas: ContentAddressedStore
  readonly genesis: DomainLogGenesis
  private readonly index: ObjectIndex
  private constructor(private readonly host: LedgerHost, readonly domain: string, readonly refs: { readonly program: string; readonly interpreter: string }) {
    this.session = host.session
    this.cas = host.cas
    this.genesis = host.genesis
    this.index = new ObjectIndex(host.cas)
  }

  /**
   * Why this replica must not follow the ledger domain, or null. Chronolog itself refuses a domain
   * whose lane or finality verifier it does not implement; what is left is the ledger's: the log's
   * registry must name the interpreter this replica runs, the domain must list it, and the `ledger`
   * topic must be, and always have been, bound to this ledger program for this log and domain, from
   * a genesis the program's own rules accept. Whoever may bind can therefore start a ledger, but not
   * one with value nobody issued. Checked on what the authority domain holds now, or held at `cutMs`.
   * A replica without the authority facts refuses too: it never follows a domain unchecked. One that
   * started from an authority checkpoint checks the bindings from there on. Codes:
   * `INTERPRETER_UNREGISTERED`, `INTERPRETER_UNLISTED`, `INTERPRETER_UNSUPPORTED`,
   * `LEDGER_PROGRAM_UNSUPPORTED`, `LEDGER_CONFIG_INVALID`, `LEDGER_GENESIS_INVALID`.
   */
  registrationRefusal(cutMs?: number): string | null {
    const authority = this.session.authority
    if (!authority) return 'INTERPRETER_UNREGISTERED'
    const at = cutMs ?? Number.MAX_SAFE_INTEGER
    const registers = authority.registersAt(at)
    const entry = registryAt(registers, CRL_REGISTRY_NAME, at)
    if (entry === undefined || entry.registry !== 'interpreter') return 'INTERPRETER_UNREGISTERED'
    if (!domainUsesAt(registers, this.domain, at)?.includes(CRL_REGISTRY_NAME)) return 'INTERPRETER_UNLISTED'
    if (entry.ref !== this.refs.interpreter || entry.profile !== CRL_PROFILE) return 'INTERPRETER_UNSUPPORTED'
    return this.bindingRefusals(authority).find(b => b.fromMs <= at)?.refusal ?? null
  }

  private judged: { readonly version: number; readonly refusals: readonly { readonly fromMs: number; readonly refusal: string }[] } | undefined
  /** Every binding of the ledger topic in the authority domain's history that this replica refuses, oldest first. */
  private bindingRefusals(authority: NonNullable<LogSession['authority']>) {
    if (this.judged?.version === authority.version) return this.judged.refusals
    const refusals: { fromMs: number; refusal: string }[] = [], seen = new Set<string>()
    const times = new Set([...authority.facts().values()].flatMap(f => f.authorTime ?? [])).add(authority.base?.throughMs ?? this.genesis.createdAtMs)
    for (const fromMs of [...times].sort((a, b) => a - b)) {
      const binding = authority.bindings(fromMs).get('ledger')
      if (!binding || seen.has(binding.revision + binding.programHash)) continue
      seen.add(binding.revision + binding.programHash)
      const refusal = this.bindingRefusal(binding)
      if (refusal) refusals.push({ fromMs, refusal })
    }
    this.judged = { version: authority.version, refusals }
    return refusals
  }
  private bindingRefusal(b: { readonly domain: string; readonly module: string; readonly exportName: string; readonly initialState: unknown; readonly config?: unknown }): string | null {
    if (b.domain !== this.domain || b.module !== this.refs.program || b.exportName !== 'default') return 'LEDGER_PROGRAM_UNSUPPORTED'
    try {
      const c = readConfig(b.config)
      if (c.logId !== this.session.logId || c.domainId !== this.domain || c.crl !== this.refs.interpreter) return 'LEDGER_CONFIG_INVALID'
    } catch { return 'LEDGER_CONFIG_INVALID' }
    return isGenesisState(b.initialState, fromHex(this.session.logId), this.domain) ? null : 'LEDGER_GENESIS_INVALID'
  }

  /** Throw the refusal unless this replica can follow the ledger domain (at `cutMs`). */
  requireRegistered(cutMs?: number): void {
    const refusal = this.registrationRefusal(cutMs)
    if (refusal) throw new Error(refusal)
  }

  /** Register the ledger's interpreter on a log not made by `createLedgerLog` (`ledgerRegistration`; needs `govern`). */
  async register(options: Parameters<typeof ledgerRegistration>[1] = {}) {
    const regs = this.session.authority?.latest().registers, uses = regs && domainUsesAt(regs, this.domain, Number.MAX_SAFE_INTEGER)
    const registered = regs ? [...SEQUENCE_REGISTRY.keys()].filter(name => registryAt(regs, name, Number.MAX_SAFE_INTEGER)) : []
    await this.act('registration', ledgerRegistration(this.domain, { ref: this.refs.interpreter, registered, ...(uses ? { uses } : {}), ...options }))
  }

  /** An authority act. Where the log has a service, that must hold what the act names first. */
  private async act(what: string, assertions: readonly AuthorityAssertion[], content: readonly string[] = []) {
    if (this.session.host && content.length) await this.session.publishContent(content.map(ref => ref.slice('cas:sha256-'.length)))
    const result = await this.session.submitAuthority(assertions)
    if (!result.ok) throw new Error(`${what} refused: ${result.code}` + (result.reason ? `: ${result.reason}` : ''))
  }

  /**
   * The ledger of an app's page. The page's log reserves a domain for it (`ledgerPageTopics`); an
   * owner then registers the interpreter and binds the ledger once (`register`, `bind`). Every
   * device needs the content: it is what its replica checks the binding against.
   */
  static on(app: LogApplicationSession, options: { readonly content: LedgerContent; readonly domain?: string }): Promise<LedgerSession> {
    return LedgerSession.over(onPage(app), options)
  }

  /** The ledger of any replica; `openLedger` makes the ones this process holds itself. */
  static async over(host: LedgerHost, options: { readonly content: LedgerContent; readonly domain?: string }): Promise<LedgerSession> {
    return new LedgerSession(host, options.domain ?? LEDGER_DOMAIN, await putContent(host.cas, options.content))
  }

  /**
   * Put a program module (an ES module source) into this replica's CAS and return its ref. Each
   * replica that folds the topic needs it.
   * TODO(upstream: peer CAS fetch over the fact protocol; then fetch bound modules from peers).
   */
  async putModule(source: string): Promise<string> {
    return 'cas:sha256-' + await this.cas.put(utf8(source), [], 'public')
  }

  /** Bind `topic` of `domain` to a pinned module (an authority act: `bind`, owner or admin). */
  async bindModule(params: { domain: string; topic: string; source: string; exportName?: string; initialState?: unknown;
      config?: unknown; builtins?: Readonly<Record<string, string>> }): Promise<string> {
    const module = await this.putModule(params.source)
    await this.act('bind', [{ relation: 'bind', domain: params.domain, topic: params.topic, module,
      exportName: params.exportName ?? 'default', imports: {}, builtins: params.builtins ?? {},
      initialState: params.initialState ?? null, ...(params.config !== undefined ? { config: params.config } : {}) }], [module])
    return module
  }

  /** What an intent for this ledger names, by the binding in force. */
  get ref(): LedgerTerms {
    this.requireRegistered()
    const config = readConfig(this.session.authority!.latest().registers.bindings.get('ledger')!.config)
    return { logId: fromHex(config.logId), domainId: config.domainId, authorityCutMs: BigInt(config.authorityCutMs), maxFuel: BigInt(config.maxFuel) }
  }

  /**
   * The program config a binding signs; `logId` defaults to the page log's id. By `maxFuel` it has room to be shown a step of a
   * checkable ledger (Spec 07 §7), which may take all that ledger allows, and for what the evidence itself counts.
   */
  config(overrides: Partial<Omit<LedgerProgramConfig, 'format' | 'crl'>> = {}): LedgerProgramConfig {
    return { format: LEDGER_PROGRAM_FORMAT, crl: this.refs.interpreter, predicates: 'wasm', logId: this.session.logId, domainId: this.domain,
      authorityCutMs: '1', maxFuel: String(overrides.checkable ? CHECKABLE_FUEL : 10_000_000), revokedPrincipals: [], roles: [], programs: 'open', sources: [], ...overrides }
  }

  /**
   * Bind the ledger program (initial state from `genesis`) and the effects program, and seal the
   * second. An authority act: the caller needs `bind` (owner or admin). Where the log names voters
   * (`LedgerLogOptions.voters`) the same act hands it to them, and it is the last the owner does alone.
   */
  async bind(genesis: LedgerGenesis, options: { config?: LedgerProgramConfig; destinations?: readonly string[] } = {}) {
    const config = options.config ?? this.config()
    if (!equalBytes(fromHex(config.logId), genesis.logId) || config.domainId !== genesis.domainId) throw new Error('ledger genesis does not match its config')
    const initialState = genesisState(genesis), bytes = JSON.stringify(initialState).length
    if (bytes > MAX_GENESIS_BYTES) throw new Error(`LEDGER_GENESIS_TOO_LARGE:${bytes}>${MAX_GENESIS_BYTES} (bind it with less, and add the rest by transitions)`)
    const effects = { format: 'chronolog-effect-program/v1', source: { topic: 'ledger', query: 'intention' },
      capability: 'writer', destinations: [...(options.destinations ?? ['payouts'])].sort() }
    await this.act('ledger bind', [
      { relation: 'bind', domain: this.domain, topic: 'ledger', module: this.refs.program, exportName: 'default', imports: {},
        builtins: LEDGER_BUILTINS, initialState, config },
      { relation: 'bind', domain: this.domain, topic: 'effects', module: EFFECTS_PROGRAM_REF, exportName: 'effects', imports: {},
        builtins: LEDGER_BUILTINS, initialState: {}, config: effects },
      { relation: 'seal', action: 'bind', resource: 'effects' },
      ...handToVoters(this.session.authority!.latest().registers),
    ], [this.refs.program, this.refs.interpreter, EFFECTS_PROGRAM_REF, EMPTY_TABLES_ROOT])
  }

  /**
   * Propose acts that need the voters (`VOTERS`), as one of them: they apply together, once more than
   * two thirds agree. Returns what `endorse` takes. Acts that leave a vault only to close
   * (`strandsVault`) are refused unless the caller says it knows (`closesVault`).
   */
  async propose(assertions: readonly AuthorityAssertion[], options: { readonly forMs?: number; readonly closesVault?: true } = {}): Promise<string> {
    this.requireNoVaultCloses(assertions, options)
    const nonce = toHex(crypto.getRandomValues(new Uint8Array(16)))
    await this.act('proposal', [{ relation: 'propose', nonce, expiresAtMs: this.session.nowMs() + (options.forMs ?? PROPOSAL_MS), assertions }])
    return proposalIdOf(this.session.logId, nonce, assertions)
  }

  /**
   * The ledger whose vaults check this one, when these acts change the rules they know it by; null when
   * they do not. No later state could stand there, so a vault only closes, by the last that did (Spec 07
   * §8). Whether there is a vault yet cannot be seen from here: that its config allows for one is enough.
   */
  strandsVault(acts: readonly AuthorityAssertion[]): { readonly logId: string; readonly domainId: string } | null {
    const config = readConfig(this.session.authority!.latest().registers.bindings.get('ledger')!.config)
    if (!config.checkable) return null
    const known = rulesHash(checkableRules(config))
    const same = (a: Extract<AuthorityAssertion, { relation: 'rebind' }>) => {
      // Of another program nothing is known
      if (a.module !== this.refs.program) return false
      try { return equalBytes(rulesHash(checkableRules(readConfig(a.config))), known) } catch { return false }
    }
    return acts.some(a => a.relation === 'rebind' && a.topic === 'ledger' && !same(a)) ? config.checkable.home : null
  }

  /**
   * Agree to a proposal, as one of the voters. The one that completes the number puts it into force.
   * Like `propose`, it refuses what leaves a vault only to close, unless the caller says it knows.
   */
  async endorse(proposalId: string, options: { readonly closesVault?: true } = {}): Promise<void> {
    this.requireNoVaultCloses(this.session.authority!.latest().registers.proposals.get(proposalId)?.assertions ?? [], options)
    await this.act('endorsement', [{ relation: 'endorse', proposalId }])
  }
  private requireNoVaultCloses(acts: readonly AuthorityAssertion[], options: { readonly closesVault?: true }) {
    if (!options.closesVault && this.strandsVault(acts)) throw new Error('VAULT_WOULD_CLOSE: vaults know this ledger by the rules this changes, and could only close')
  }

  /**
   * Write one transition. The fact applies provisionally at once. For each guarded object it consumes,
   * the same fact releases the effect the transition writes (the author reads them from a simulation;
   * the effects program refuses a release whose intention or digest does not match, which refuses the
   * whole fact). `commandId` makes the request retryable and names its effect ids.
   */
  async submit(transition: LedgerTransition, options: { commandId: string; authorTimeMs?: number; destination?: string }): Promise<SubmitResult> {
    this.requireRegistered()
    const part = { topic: 'ledger', command: 'transition', input: transitionPayload(transition) }
    const write = { commandId: options.commandId, ...(options.authorTimeMs !== undefined ? { authorTimeMs: options.authorTimeMs } : {}) }
    // One fact holds the transition and a release of every effect it writes, so these must be known first: that
    // is all the simulation is for. The fold judges the fact either way. Only the predicate of a consumed
    // object writes effects; what decides a grant, a revocation, a withdrawal or a supply cannot.
    const after = transition.intent.body.consumedInputs.length ? await this.host.preview(part, write) as LedgerStateJson | null | undefined : null
    const written = after ? await this.intentionsOf(transition, after, options.commandId) : []
    const factId = await this.host.write([part, ...written.map(e => ({ topic: 'effects', command: 'release', input: { command: 'release', arguments: {
      effectId: e.id, payloadDigest: effectPayloadDigest(e.payload as never), destination: options.destination ?? 'payouts' } } }))], write)
    const outcome = this.outcome(factId) ?? { outcome: 'pending' }
    return { factId, ...outcome, effects: outcome.outcome === 'accepted' ? written.map(e => e.id) : [] }
  }

  /** The effect intentions `transition` wrote into `state`, read from this replica's CAS. */
  private async intentionsOf(transition: LedgerTransition, state: LedgerStateJson, commandId: string): Promise<EffectIntention[]> {
    const privacy = domainPrivacyAt(this.session.authority!.latest().registers, this.domain, Number.MAX_SAFE_INTEGER)
    const label = privacy ? domainLabel({ privacy }) : 'public'
    const request = { logId: this.session.logId, topic: 'application', partition: label === 'public' ? label : `encrypted/${label}` as const,
      author: this.session.identity.publicKeyHex, commandId } as const
    const ids = transition.intent.body.consumedInputs.map(r => applicationEffectId(request, consumptionSlot(r)))
    const { intentions } = await this.part(state, ids.map(id => tableKey('intentions', id)))
    return ids.flatMap(id => intentions.get(id) ?? [])
  }

  /** The tables of a ledger state whose content is in this replica's memory, such as one it just exported or folded. */
  tables(state: LedgerStateJson): LedgerState {
    return new LedgerState(fromHex(this.session.logId), this.domain, state, prollyTablesBackend(this.cas))
  }

  /** An effect intention this replica has folded (provisional), or null. */
  async intention(effectId: string): Promise<EffectIntention | null> {
    this.requireRegistered()
    return await this.session.query(this.domain, 'ledger', { query: 'intention', arguments: { effectId } }) as EffectIntention | null
  }

  /** The ledger topic as this replica has folded it (provisional). */
  async read(): Promise<LedgerStateJson> {
    this.requireRegistered()
    return await this.session.query(this.domain, 'ledger', null) as LedgerStateJson
  }

  /** The ledger's live objects, or those that match `filter`, as this replica has folded them (provisional), by id. */
  async objects(filter?: ObjectFilter): Promise<VersionedObject[]> { return this.index.find(await this.read(), filter) }

  /**
   * The allowances over what a principal, or an object's account, owns, and the powers to act for it,
   * with what is left of each (provisional). `ended` ones, which were revoked or came from one that
   * was, are of no use to anyone but still exist.
   */
  async allowances(grantor: Uint8Array): Promise<Allowance[]> {
    const state = await this.read(), found = await this.index.find(state, { grantor }), chain = (o: VersionedObject) => [o.objectId, ...o.capability!.lineage]
    const { grants } = await this.part(state, [...new Set(found.flatMap(chain).map(id => tableKey('grants', toHex(id))))])
    return found.map(object => ({ object, record: grants.get(toHex(object.objectId))!, ended: chain(object).some(id => grants.get(toHex(id))!.revoked) }))
  }

  /** Every resource defined here, and how much of it there is (provisional). */
  async assets(): Promise<Asset[]> {
    const { definitions, supply } = await this.part(await this.read(), [tableKey('definitions', ''), tableKey('supply', '')])
    return definitions.keys().map(id => ({ definition: definitions.get(id)!, circulating: supply.get(id)?.circulating ?? 0n }))
  }

  /** `state` with only the entries `wanted` (`readEntries`), all in memory. */
  private async part(state: LedgerStateJson, wanted: readonly string[]): Promise<LedgerState> {
    return this.tables({ format: state.format, tables: EMPTY_TABLES_ROOT, pending: await readEntries(this.cas, state, wanted) })
  }

  /** A live object by id (hex), or null. */
  async object(objectId: string): Promise<VersionedObject | null> {
    this.requireRegistered()
    const cbor = await this.session.query(this.domain, 'ledger', { query: 'object', arguments: { objectId } }) as string | null
    return cbor === null ? null : decodeVersionedObject(fromHex(cbor))
  }

  /** A principal's balances as this replica has folded them (provisional), by resource id. Ids are hex. */
  async balances(principalId: string): Promise<Map<string, bigint>> {
    this.requireRegistered()
    const found = await this.session.query(this.domain, 'ledger', { query: 'balances', arguments: { principalId } }) as Record<string, string>
    return new Map(Object.entries(found).map(([resource, n]) => [resource, BigInt(n)]))
  }

  /** What is left of a capability this replica has folded (provisional), by its object id (hex), or null. */
  async grant(objectId: string): Promise<GrantRecord | null> {
    this.requireRegistered()
    const cbor = await this.session.query(this.domain, 'ledger', { query: 'grant', arguments: { objectId } }) as string | null
    return cbor === null ? null : decodeGrantRecord(fromHex(cbor))
  }

  /**
   * The ledger topic at the domain's final cut, or `pending`. A final read checks the registration in
   * force at that cut too: a cut before the ledger was registered is not final for this replica
   * (`pending`, reason `unregistered-at-cut`), and nothing is while the history is disputed (`dispute`).
   */
  async readFinal(): Promise<Awaited<ReturnType<LogSession['queryFinal']>> | { readonly kind: 'pending'; readonly reason: 'unregistered-at-cut' | 'disputed' }> {
    if (!this.registeredAtFinalCut()) return { kind: 'pending', reason: 'unregistered-at-cut' }
    if (this.dispute()) return { kind: 'pending', reason: 'disputed' }
    return await this.session.queryFinal(this.domain, 'ledger', null)
  }
  /** A fact's standing; a decision at a final cut from before the registration, or a disputed one, is only `provisional`. */
  status(factId: string): ReturnType<LogSession['factStatus']> {
    const registered = this.registeredAtFinalCut()
    const status = this.session.factStatus(this.domain, factId)
    if (status !== 'final' && status !== 'accepted') return status
    return registered && !this.dispute()?.facts.some(f => f.factId === factId) ? status : 'provisional'
  }
  /**
   * Whether the committee certified another history than the one this replica settled, or null (as
   * always while members with less than a third of the weight lie). An app tells its person: what
   * `facts` names was shown as final and is not. While there is a dispute nothing new turns final here.
   */
  dispute(): Dispute | null {
    const { session, domain } = this, sequence = session.finality(domain).sequence
    const kind = sequence?.waiting?.kind
    if (!sequence || (kind !== 'conflict' && kind !== 'start')) return null
    const start = session.authority?.latest().registers.domainFinality.get(domain)
      ?.flatMap(({ verifier: { policy } }) => isSequencePolicy(policy) && policy.start ? [policy.start] : []).at(-1)
    const lost = kind === 'start'
    const held = new Map([...session.sequenceCertificates(domain), ...sequence.conflicts.flatMap(c => [c.a, c.b])]
      .map(c => [sequenceBatchDigest(session.logId, domain, c.batch), c.batch]))
    const back = function* (head: string | undefined) { for (let b = held.get(head!); b; b = held.get(head)) { yield [head!, b] as const; head = b.prev } }
    // What governance decided earlier is decided
    const open = sequence.conflicts.filter(c => lost || !start || c.height > start.height)
    const from = Math.min(...open.map(c => c.height), ...(lost && start ? [start.height] : []))
    const theirs = new Set(lost ? [...back(start?.head)].map(([digest]) => digest) : []), mine = []
    for (const [digest, batch] of back(sequence.head)) {
      if (batch.height < from || theirs.has(digest)) break
      mine.unshift(batch)
    }
    return { lost, fromHeight: mine[0]?.height ?? from, signers: [...new Set(open.flatMap(c => c.signers))].sort(),
      facts: mine.flatMap(b => b.ids).map(factId => ({ factId, outcome: this.outcome(factId)?.outcome ?? 'refused' })) }
  }
  /**
   * Whether the domain's final cut is one this replica follows: `requireRegistered` now, then the
   * registration in force at the cut. Another interpreter in force there throws; none makes the cut
   * not final here (false). On the `settled-sequence` lane what is settled folds under the authority
   * its last batch names, which can be later than the time before which nothing more can enter.
   */
  private registeredAtFinalCut(): boolean {
    this.requireRegistered()
    const { finalThroughMs, sequence } = this.session.finality(this.domain)
    if (finalThroughMs === null) return true
    const refusal = this.registrationRefusal(Math.max(finalThroughMs, sequence?.authorityMs ?? finalThroughMs))
    if (refusal === null) return true
    if (refusal === 'INTERPRETER_UNSUPPORTED') throw new Error(refusal)
    return false
  }
  /**
   * A ledger fact's outcome on this replica now: `accepted` or the refusal code, final once
   * `status(factId)` is `final`; until then an earlier-authored fact arriving later can change it, or
   * on the `settled-sequence` lane a batch that settles others before it.
   */
  outcome(factId: string): { readonly outcome: string; readonly detail?: string } | undefined {
    this.requireRegistered()
    const command = this.session.finalCommand(this.domain, factId) ?? this.session.provisionalCommands(this.domain).find(c => c.factId === factId)
    if (!command || command.parts.some(p => p.outcome === undefined)) return undefined
    if (command.parts.every(p => p.outcome === 'accepted')) return { outcome: 'accepted' }
    const refused = command.parts.find(p => p.outcome !== 'accepted' && p.reason !== 'ATOMIC_FACT_ROLLED_BACK') ?? command.parts[0]!
    return { outcome: refusalCode(refused.reason), ...(refused.reason !== undefined ? { detail: refused.reason } : {}) }
  }
  refusal(factId: string) { return this.session.refusalOf(factId) }

  /**
   * An effect's release once it is final, else null. Chronolog verifies it against this replica's own
   * final prefix (`isVerifiedEffectRelease`), so whoever delivers the effect can demand one.
   */
  async finalRelease(effectId: string): Promise<VerifiedEffectRelease | null> {
    if (!this.registeredAtFinalCut() || this.dispute()) return null
    const read = await readSessionEffects(this.session).release(effectId)
    return read.kind === 'released' ? read.release : null
  }
  async provisionalRelease(effectId: string): Promise<unknown> {
    this.requireRegistered()
    return await this.session.query(this.domain, 'effects', { query: 'release', arguments: { effectId } })
  }

  /** Chronolog's checkpoint of the ledger domain (`chronolog-checkpoint/v4`). */
  async exportCheckpoint() {
    if (!this.registeredAtFinalCut() || this.dispute()) return null
    return await this.session.exportCheckpoint(this.domain)
  }
}

/** Put what every replica needs to fold the ledger into `cas`. */
export async function putContent(cas: ContentAddressedStore, content: LedgerContent) {
  const program = await cas.put(content.program, [], 'public'), interpreter = await cas.put(content.interpreter, [], 'public')
  if ('cas:sha256-' + await cas.put(utf8(EFFECTS_PROGRAM_SOURCE), [], 'public') !== EFFECTS_PROGRAM_REF) throw new Error('effects program ref mismatch')
  // A binding's initial state names the empty tables tree
  prollyTablesBackend(cas).empty()
  return { program: 'cas:sha256-' + program, interpreter: 'cas:sha256-' + interpreter }
}

/** The program's refusal code from Chronolog's outcome reason (`<code>` or `<code>: <detail>`). */
function refusalCode(reason: string | undefined): string {
  if (reason === undefined) return 'refused'
  return reason.split(': ')[0]!
}
