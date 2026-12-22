/**
 * The ledger on a Chronolog page log: a thin layer over `LogSession`. Chronolog orders the facts,
 * authenticates authors, folds, decides finality from anchors and checkpoints the log; the ledger
 * contributes one pinned program (the bundled transition kernel, `@chronolog-ledger/ledger-program`)
 * on its domain's `ledger` topic, and the closed `chronolog/effects` program on the same domain for
 * what settled transitions release to the outside. Predicates run on the pinned CRL interpreter, which the log's registry names
 * (`ledgerRegistration`) and the ledger domain lists in its `uses`.
 *
 * Writes apply provisionally at once (`submit` returns the provisional outcome); finality is opt-in
 * (`status`, `readFinal`, `finalRelease`). Replicas sync peer to peer (`reconcilePeerSessions`).
 */
import { readFile } from 'node:fs/promises'
import {
  buildLogGenesis, createBuiltinRuntime, DEFAULT_RUNTIME_MANIFEST, domainUsesAt, encodeCheckpointBundle, LogSession, registryAt,
  signCheckpointClaim, sqliteProvider, STANDARD_USES,
  type AuthorityAssertion, type DomainLogGenesis, type DomainOptions, type SettlementPolicy,
} from '@chronolog/peer-session'
import { ContentAddressedStore, decodeCasNode, MemoryBytesStore, QuickJsSandbox } from '@chronolog/peer-session/kernel'
import {
  applicationEffectId, EFFECTS_PROGRAM_REF, EFFECTS_PROGRAM_SOURCE, effectPayloadDigest, readSessionEffects, type VerifiedEffectRelease,
} from '@chronolog/peer-session/effects'
import {
  decodeGrantRecord, decodeVersionedObject, encodeLedgerCbor, encodeObjectImport, encodeSignedStatement, encodeTransitionIntent, equalBytes, fromHex, sha256, sigPayload, toHex, txId,
  type GrantRecord, type IntentBody, type ObjectImport, type SignedStatement, type TransitionIntent, type VersionedObject,
} from '@chronolog-ledger/core'
import {
  consumptionSlot, genesisState, isGenesisState, LEDGER_PROGRAM_FORMAT, LedgerState, prollyTablesBackend, readConfig,
  type EffectIntention,
  type LedgerGenesis, type LedgerProgramConfig, type LedgerStateJson, type TransitionPayload,
} from '@chronolog-ledger/ledger-program'
import { bundleLedgerReducer } from '../../ledger-program/src/bundle.js'
import { CRL_INTERPRETER_REF, CRL_INTERPRETER_SHA256 } from './wasm-interpreter.js'

// Chronolog's peer API the ledger's callers use with a session, re-exported from the pinned build.
export {
  admitAs, checkpointStateRoot, createLogIdentity, decodeCheckpointBundle, encodeCheckpointBundle, reconcilePeerSessions, signCheckpointClaim,
  verifyCheckpointClaim, type AnchorStatement, type DomainLogGenesis, type DomainOptions, type LogCheckpointBundle, type SettlementPolicy,
} from '@chronolog/peer-session'

/**
 * The gas limit a ledger fact asks for. Chronolog caps a fact at its domain's `factFuel` whatever it
 * asks (`LEDGER_FACT_FUEL` here); CRL statement fuel (the binding's `maxFuel`) binds first.
 */
export const LEDGER_GAS_LIMIT = 5_000_000
/** The ledger domain's `factFuel`: room for the largest transition with its predicates in wasm. */
export const LEDGER_FACT_FUEL = LEDGER_GAS_LIMIT

type LogIdentity = ConstructorParameters<typeof LogSession>[0]['identity']
const utf8 = (s: string) => new TextEncoder().encode(s)

/** Builtins the ledger binding enables, at the versions Chronolog's runtime manifest pins. */
export const LEDGER_BUILTINS: Readonly<Record<string, string>> = Object.freeze(Object.fromEntries(
  // prolly: the ledger tables tree (state.ts); sqlite: the effects program keeps its releases there.
  ['chronolog:wasm', 'chronolog:crypto', 'chronolog:prolly', 'chronolog:sqlite'].map(name => {
    const version = (DEFAULT_RUNTIME_MANIFEST.builtins as Readonly<Record<string, string>>)[name]
    if (version === undefined) throw new Error('Chronolog runtime lacks ' + name)
    return [name, version]
  })))

/** Content every replica's CAS must hold before it folds the ledger domain. */
export interface LedgerContent {
  readonly program: Uint8Array
  readonly interpreter: Uint8Array
}

let defaultContent: Promise<LedgerContent> | undefined
/** The production reducer bundle and the pinned interpreter (Node: built and read from the tree). */
export function loadLedgerContent(): Promise<LedgerContent> {
  defaultContent ??= (async () => {
    const interpreter = new Uint8Array(await readFile(new URL(
      '../../../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)))
    if (toHex(sha256(interpreter)) !== CRL_INTERPRETER_SHA256) throw new Error('CRL interpreter digest mismatch')
    return { program: utf8(await bundleLedgerReducer()), interpreter }
  })()
  return defaultContent
}

export interface LedgerLogOptions {
  readonly creator: LogIdentity
  readonly createdAtMs: number
  /** Who makes every domain final that names no `finality` of its own: owners or a committee, a notary as one option. */
  readonly finality: SettlementPolicy
  readonly domain?: string
  /** Who makes the ledger domain final when it is not `finality`. */
  readonly ledgerFinality?: SettlementPolicy
  /** Most fuel one ledger fact may spend (default `LEDGER_FACT_FUEL`). */
  readonly factFuel?: number
  /** More domains of the same page log, such as an authored-order document domain. */
  readonly domains?: readonly DomainOptions[]
  readonly initialAuthority?: readonly AuthorityAssertion[]
  /** What the page grants from its start besides the creator's ownership (default: nothing, by invitation only). */
  readonly grants?: Parameters<typeof buildLogGenesis>[0]['grants']
  /** Seal the interpreter entry and the ledger domain's `uses` at genesis (default true). */
  readonly seal?: boolean
}

/** The ledger's domain when none is named. */
export const LEDGER_DOMAIN = 'ledger'

/** The registry name of the CRL interpreter, and the byte ABI it implements. */
export const CRL_REGISTRY_NAME = 'crl'
export const CRL_PROFILE = 'chronolog-ledger/crl/v1'

/**
 * What a log's authority domain states so a ledger can run in `domain`: the CRL interpreter as a
 * registry entry, and the entry among the programs the domain uses. With `seal`, nobody changes
 * either afterwards. Part of the genesis authority (`createLedgerLog`), or an owner's act on an
 * existing log (`LedgerSession.register`).
 */
export function ledgerRegistration(domain: string, options: { readonly ref?: string; readonly uses?: readonly string[]; readonly seal?: boolean } = {}): AuthorityAssertion[] {
  return [
    { relation: 'registry_entry', registry: 'interpreter', name: CRL_REGISTRY_NAME, ref: options.ref ?? CRL_INTERPRETER_REF, profile: CRL_PROFILE },
    { relation: 'domain_uses', domain, uses: [...new Set([...(options.uses ?? STANDARD_USES), CRL_REGISTRY_NAME])].sort() },
    ...(options.seal ?? true ? [
      { relation: 'seal' as const, action: `registry:${CRL_REGISTRY_NAME}` as const, resource: 'authority' },
      { relation: 'seal' as const, action: 'uses' as const, resource: domain }] : []),
  ]
}

/** A page log with one authored-order ledger domain holding the `ledger` and `effects` topics, and `domains`. */
export function createLedgerLog(options: LedgerLogOptions) {
  const domain = options.domain ?? LEDGER_DOMAIN
  return buildLogGenesis({ creator: options.creator, createdAtMs: options.createdAtMs, finality: options.finality,
    grants: options.grants ?? [],
    domains: [{ domain, topics: ['ledger', 'effects'], isDefaultDomain: true, factFuel: options.factFuel ?? LEDGER_FACT_FUEL,
      ...(options.ledgerFinality !== undefined ? { finality: options.ledgerFinality } : {}) },
    ...(options.domains ?? []).map(d => ({ ...d, isDefaultDomain: false }))],
    initialAuthority: [...ledgerRegistration(domain, { seal: options.seal ?? true }), ...(options.initialAuthority ?? [])] })
}

export interface LedgerSessionOptions {
  readonly genesis: DomainLogGenesis
  readonly identity: LogIdentity
  readonly now?: () => number
  readonly domain?: string
  readonly content?: LedgerContent
}

/** One signed ledger transition and what it brings with it. */
export interface LedgerTransition {
  readonly intent: TransitionIntent
  /** ML-DSA-65 public keys of the required signers and the statements' signers. */
  readonly keys: readonly Uint8Array[]
  /** The signed statements the intent names, in its order. */
  readonly statements?: readonly SignedStatement[]
  /** The objects of other ledgers the intent names, in its order. */
  readonly imports?: readonly ObjectImport[]
}

export function transitionPayload(t: LedgerTransition): TransitionPayload {
  return {
    intent: toHex(encodeLedgerCbor(encodeTransitionIntent(t.intent))),
    keys: t.keys.map(toHex),
    ...(t.statements?.length ? { statements: t.statements.map(s => toHex(encodeLedgerCbor(encodeSignedStatement(s)))) } : {}),
    ...(t.imports?.length ? { imports: t.imports.map(x => toHex(encodeLedgerCbor(encodeObjectImport(x)))) } : {}),
  }
}

/** The message a required signer signs for `body`: the 32-byte signature payload. A statement's signers sign its digest itself. */
export const intentMessage = (body: IntentBody) => sigPayload(body.logId, body.domainId, txId(body))

export interface SubmitResult {
  readonly factId: string
  /** `accepted` or the refusal code, provisionally: final once `status(factId)` is `final`. */
  readonly outcome: string
  /** Chronolog's full refusal reason, when refused. */
  readonly detail?: string
  /** Effect ids the transition intends and the same fact releases (to `destination`). */
  readonly effects: readonly string[]
}

export class LedgerSession {
  private constructor(readonly session: LogSession, readonly domain: string, readonly content: LedgerContent,
    readonly cas: ContentAddressedStore, readonly refs: { readonly program: string; readonly interpreter: string },
    readonly genesis: DomainLogGenesis, private readonly author: string) {}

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
    const result = await this.session.submitAuthority(ledgerRegistration(this.domain, { ref: this.refs.interpreter, ...options }))
    if (!result.ok) throw new Error('registration refused: ' + result.code)
  }

  /**
   * Open a replica. Its CAS is seeded with the program, interpreter and effects program: the peer
   * fact protocol carries no CAS content.
   * TODO(upstream: peer CAS fetch over the fact protocol; then fetch declared content from peers).
   */
  static async open(options: LedgerSessionOptions): Promise<LedgerSession> {
    const content = options.content ?? await loadLedgerContent()
    const domain = options.domain ?? LEDGER_DOMAIN
    const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
    const sandbox = new QuickJsSandbox({ builtins: createBuiltinRuntime({ providers: [sqliteProvider()] }) })
    const session = new LogSession({ logId: options.genesis.logId, genesis: options.genesis, identity: options.identity,
      domains: options.genesis.domains, modules: { cas, sandbox }, ...(options.now !== undefined ? { now: options.now } : {}) })
    const program = await cas.put(content.program, [], 'public')
    const interpreter = await cas.put(content.interpreter, [], 'public')
    if ('cas:sha256-' + await cas.put(utf8(EFFECTS_PROGRAM_SOURCE), [], 'public') !== EFFECTS_PROGRAM_REF)
      throw new Error('effects program ref mismatch')
    return new LedgerSession(session, domain, content, cas,
      { program: 'cas:sha256-' + program, interpreter: 'cas:sha256-' + interpreter }, options.genesis, options.identity.publicKeyHex)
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
    const result = await this.session.submitAuthority([{ relation: 'bind', domain: params.domain, topic: params.topic, module,
      exportName: params.exportName ?? 'default', imports: {}, builtins: params.builtins ?? {},
      initialState: params.initialState ?? null, ...(params.config !== undefined ? { config: params.config } : {}) }] as never)
    if (!result.ok) throw new Error('bind refused: ' + JSON.stringify(result).slice(0, 200))
    return module
  }

  /** The program config a binding signs; `logId` defaults to the page log's id. */
  config(overrides: Partial<Omit<LedgerProgramConfig, 'format' | 'crl'>> = {}): LedgerProgramConfig {
    return { format: LEDGER_PROGRAM_FORMAT, crl: this.refs.interpreter, predicates: 'wasm', logId: this.session.logId, domainId: this.domain,
      authorityCutMs: '1', maxFuel: '4000000', revokedPrincipals: [], caps: [], programs: 'genesis', sources: [], ...overrides }
  }

  /**
   * Bind the ledger program (initial state from `genesis`) and the effects program, and seal both
   * bindings. An authority act: the caller needs `bind` (owner or admin).
   */
  async bind(genesis: LedgerGenesis, options: { config?: LedgerProgramConfig; destinations?: readonly string[] } = {}) {
    const config = options.config ?? this.config()
    if (!equalBytes(fromHex(config.logId), genesis.logId) || config.domainId !== genesis.domainId) throw new Error('ledger genesis does not match its config')
    const effects = { format: 'chronolog-effect-program/v1', source: { topic: 'ledger', query: 'intention' },
      capability: 'writer', destinations: [...(options.destinations ?? ['payouts'])].sort() }
    const result = await this.session.submitAuthority([
      { relation: 'bind', domain: this.domain, topic: 'ledger', module: this.refs.program, exportName: 'default', imports: {},
        builtins: LEDGER_BUILTINS, initialState: genesisState(genesis), config },
      { relation: 'bind', domain: this.domain, topic: 'effects', module: EFFECTS_PROGRAM_REF, exportName: 'effects', imports: {},
        builtins: LEDGER_BUILTINS, initialState: {}, config: effects },
      { relation: 'seal', action: 'bind', resource: 'effects' },
    ] as never)
    if (!result.ok) throw new Error('ledger bind refused: ' + JSON.stringify(result).slice(0, 200))
  }

  /**
   * Write one transition. The fact applies provisionally at once. For each guarded object it consumes,
   * the same fact releases the effect the transition writes (the author reads them from a simulation;
   * the effects program refuses a release whose intention or digest does not match, which refuses the
   * whole fact). `commandId` makes the request retryable and names its effect ids.
   */
  async submit(transition: LedgerTransition, options: { commandId: string; authorTimeMs?: number; destination?: string }): Promise<SubmitResult> {
    this.requireRegistered()
    const input = transitionPayload(transition)
    const part = { topic: 'ledger', command: 'transition', input }
    const sim = await this.session.simulateCommand({ domain: this.domain, parts: [part], commandId: options.commandId, gasLimit: LEDGER_GAS_LIMIT,
      ...(options.authorTimeMs !== undefined ? { authorTimeMs: options.authorTimeMs } : {}) } as never)
    const after = sim.topicStates.ledger as LedgerStateJson | null | undefined
    const written = after && sim.outcomes[0]?.status === 'accepted' ? this.intentionsOf(transition, after, options.commandId) : []
    const effects = written.map(e => e.id)
    const more = written.map(e => ({ topic: 'effects', command: 'release', input: { command: 'release', arguments: {
      effectId: e.id, payloadDigest: effectPayloadDigest(e.payload as never), destination: options.destination ?? 'payouts' } } }))
    const res = await this.session.authorCommand({ domain: this.domain, topic: 'ledger', command: 'transition', input, gasLimit: LEDGER_GAS_LIMIT,
      commandId: options.commandId, ...(options.authorTimeMs !== undefined ? { authorTimeMs: options.authorTimeMs } : {}),
      ...(more.length ? { more } : {}) })
    if (res.provisionalOutcomes.every(o => o.status === 'accepted')) return { factId: res.factId, outcome: 'accepted', effects }
    // The refused part's reason (the others report ATOMIC_FACT_ROLLED_BACK)
    const refused = res.provisionalOutcomes.find(o => o.status !== 'accepted' && o.reason !== 'ATOMIC_FACT_ROLLED_BACK') ?? res.provisionalOutcomes[0]
    const reason = refused?.reason
    return { factId: res.factId, outcome: refusalCode(reason), ...(reason !== undefined ? { detail: reason } : {}), effects: [] }
  }

  /** The effect intentions `transition` wrote into `state`, read from this replica's CAS. */
  private intentionsOf(transition: LedgerTransition, state: LedgerStateJson, commandId: string): EffectIntention[] {
    const tables = this.tables(state)
    const request = { logId: this.session.logId, topic: 'application', partition: 'public', author: this.author, commandId } as const
    return transition.intent.body.consumedInputs.flatMap(r => tables.intentions.get(applicationEffectId(request, consumptionSlot(r))) ?? [])
  }

  /** The tables of a ledger state this replica holds, read from its CAS. */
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

  /** The ids (hex) of the ledger's live objects. */
  async objects(): Promise<string[]> {
    this.requireRegistered()
    return await this.session.query(this.domain, 'ledger', { query: 'objects' }) as string[]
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
   * (`pending`, reason `unregistered-at-cut`).
   */
  async readFinal(): Promise<Awaited<ReturnType<LogSession['queryFinal']>> | { readonly kind: 'pending'; readonly reason: 'unregistered-at-cut' }> {
    if (!this.registeredAtFinalCut()) return { kind: 'pending', reason: 'unregistered-at-cut' }
    return await this.session.queryFinal(this.domain, 'ledger', null)
  }
  /** A fact's standing; a decision at a final cut from before the registration is only `provisional`. */
  status(factId: string): ReturnType<LogSession['factStatus']> {
    const registered = this.registeredAtFinalCut()
    const status = this.session.factStatus(this.domain, factId)
    return !registered && (status === 'final' || status === 'accepted') ? 'provisional' : status
  }
  /**
   * Whether the domain's final cut is one this replica follows: `requireRegistered` now, then the
   * registration in force at the cut. Another interpreter in force there throws; none makes the cut
   * not final here (false).
   */
  private registeredAtFinalCut(): boolean {
    this.requireRegistered()
    const cut = this.session.finality(this.domain).finalThroughMs
    if (cut === null) return true
    const refusal = this.registrationRefusal(cut)
    if (refusal === null) return true
    if (refusal === 'INTERPRETER_UNSUPPORTED') throw new Error(refusal)
    return false
  }
  /**
   * A ledger fact's outcome on this replica now: `accepted` or the refusal code, final once
   * `status(factId)` is `final`; until then an earlier-authored fact arriving later can change it.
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
    if (!this.registeredAtFinalCut()) return null
    const read = await readSessionEffects(this.session).release(effectId)
    return read.kind === 'released' ? read.release : null
  }
  async provisionalRelease(effectId: string): Promise<unknown> {
    this.requireRegistered()
    return await this.session.query(this.domain, 'effects', { query: 'release', arguments: { effectId } })
  }

  /** Chronolog's checkpoint of the ledger domain (`chronolog-checkpoint/v4`). */
  async exportCheckpoint() {
    if (!this.registeredAtFinalCut()) return null
    return await this.session.exportCheckpoint(this.domain)
  }
}

/**
 * Start a fresh replica of the ledger domain from `source`'s checkpoint instead of its history:
 * `source` exports the domain's final fold (`exportCheckpoint`), `signer` (an owner or admin of the
 * log) signs the claim over its root (`signCheckpointClaim`), and the bundle (`encodeCheckpointBundle`)
 * goes to the new replica peer to peer, with the authority domain's facts and anchors it checks the
 * claim against. The new replica verifies the claim and the signer's role at the cut and installs
 * the base (`installCheckpoints`); later facts reach it by `reconcilePeerSessions` as usual.
 *
 * A public checkpoint names the content its state references (the ledger tables, the effects
 * program's SQLite pages) by root, for a reader to fetch from a host or a linked peer when it reads
 * it. Replicas here have neither, so the closure comes along once the claim is accepted, every node
 * checked against its hash.
 */
export async function installLedgerCheckpoint(source: LedgerSession, target: LedgerSession,
    signer: { readonly publicKey: Uint8Array; readonly signingSeed: Uint8Array }) {
  const bundle = await source.exportCheckpoint()
  if (!bundle) throw new Error('CHECKPOINT_NOT_FINAL')
  const claim = signCheckpointClaim(signer, { logId: source.session.logId, domain: source.domain,
    throughMs: bundle.header.throughMs, stateRoot: bundle.stateRoot })
  const bytes = encodeCheckpointBundle(bundle)
  const authority = source.session.heldFacts('authority')
  if (!authority) throw new Error('CHECKPOINT_AUTHORITY_HISTORY_MISSING')
  await target.session.ingestPeerFacts('authority', authority)
  await target.session.ingestPeerAnchors('authority', source.session.anchorStatements('authority'))
  // The target follows the domain only as the authority domain it just received registers it
  target.requireRegistered()
  target.requireRegistered(claim.throughMs)
  const result = await target.session.installCheckpoints([{ checkpoint: { throughMs: claim.throughMs, stateRoot: claim.stateRoot, claim }, bundle: bytes }])
  if (result.installed.includes(source.domain)) await copyContent(source.cas, target.cas, bundle.externalPublicRoots)
  return { ...result, claim, bundle: bytes }
}

/**
 * Copy the public CAS nodes reachable from `roots`; `putManyVerified` refuses a node that is not its
 * hash. `collectSubgraph` leaves out what it lacks or what passes its bounds, so completeness is checked here.
 */
async function copyContent(from: ContentAddressedStore, to: ContentAddressedStore, roots: readonly string[]) {
  const nodes = await from.collectSubgraph(roots, { allowedPartition: 'public', maxNodes: CONTENT_MAX_NODES, maxBytes: CONTENT_MAX_BYTES })
  const held = new Set(nodes.map(n => n.hash))
  if (![...roots, ...nodes.flatMap(n => decodeCasNode(n.bytes).links)].every(h => held.has(h))) throw new Error('CHECKPOINT_CONTENT_INCOMPLETE')
  await to.putManyVerified(nodes)
}
const CONTENT_MAX_NODES = 1 << 20
const CONTENT_MAX_BYTES = 256 << 20

/** The program's refusal code from Chronolog's outcome reason (`<code>` or `<code>: <detail>`). */
function refusalCode(reason: string | undefined): string {
  if (reason === undefined) return 'refused'
  return reason.split(': ')[0]!
}
