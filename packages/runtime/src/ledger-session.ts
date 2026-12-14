/**
 * The ledger on a Chronolog page log: a thin layer over `LogSession`. Chronolog orders the facts,
 * authenticates authors, folds, decides finality from anchors and checkpoints the log; the ledger
 * contributes one pinned program (the bundled transition kernel, `@chronolog-ledger/ledger-program`)
 * on its domain's `ledger` topic, and the closed `chronolog/effects` program on the same domain for
 * payouts. Predicates run on the reference CRL evaluator (`predicates: 'reference'`): the pinned CRL
 * interpreter through `chronolog:wasm` exceeds the per-fact fuel cap (see the fuel TODO on
 * `LedgerProgramConfig.predicates`).
 *
 * Writes apply provisionally at once (`submit` returns the provisional outcome); finality is opt-in
 * (`status`, `readFinal`, `finalRelease`). Replicas sync peer to peer (`reconcilePeerSessions`).
 */
import { readFile } from 'node:fs/promises'
import {
  buildLogGenesis, createBuiltinRuntime, encodeCheckpointBundle, LogService, LogSession, signCheckpointClaim, sqliteProvider,
  type BindRegister, type DomainLogGenesis, type DomainSpec, type LogServiceApi, type SettlementPolicy,
} from '@chronolog/peer-session'
import { ContentAddressedStore, MemoryBytesStore, QuickJsSandbox } from '@chronolog/peer-session/kernel'
import { EFFECTS_PROGRAM_REF, EFFECTS_PROGRAM_SOURCE, effectPayloadDigest } from '@chronolog/peer-session/effects'
import {
  domainRecordProblem, settlementPoliciesEqual, encodeLedgerCbor, encodeSignedBilateralAgreement, encodeTransitionIntent,
  equalBytes, fromHex, PUBLIC_DOMAIN, registryEntryProblem, sha256, sigPayload, toHex, txId,
  type DomainPrivacy, type DomainRecord, type IntentBody, type RegistryEntry, type SignedBilateralAgreement,
  type TransitionIntent,
} from '@chronolog-ledger/core'
import { encodeProgram, type Program } from '@chronolog-ledger/crl-ref'
import {
  genesisState, LEDGER_PROGRAM_FORMAT, signedMessage,
  type LedgerGenesis, type LedgerProgramConfig, type LedgerStateJson, type TransitionPayload,
} from '@chronolog-ledger/ledger-program'
import { bundleLedgerReducer } from '../../ledger-program/src/bundle.js'
import { CRL_INTERPRETER_SHA256 } from './wasm-interpreter.js'

// Chronolog's peer API the ledger's callers use with a session, re-exported from the pinned build.
export {
  checkpointStateRoot, createLogIdentity, decodeCheckpointBundle, encodeCheckpointBundle, reconcilePeerSessions, signCheckpointClaim,
  verifyCheckpointClaim, type AnchorStatement, type DomainLogGenesis, type DomainSpec, type LogCheckpointBundle, type SettlementPolicy,
} from '@chronolog/peer-session'

/**
 * The gas limit a ledger fact asks for. At a20f857a the page-log fold caps every fact at 1,000,000 fuel
 * whatever it asks (log-session.ts `fuelBudget`); CRL statement fuel (the binding's `maxFuel`) binds first.
 */
export const LEDGER_GAS_LIMIT = 5_000_000

type LogIdentity = ConstructorParameters<typeof LogSession>[0]['identity']
const utf8 = (s: string) => new TextEncoder().encode(s)

/** Builtins the ledger binding enables (versions from Chronolog's runtime manifest at a20f857a). */
export const LEDGER_BUILTINS = Object.freeze({
  'chronolog:wasm': 'wasm@1',
  'chronolog:crypto': 'crypto@5',
  // The ledger tables: one order-keyed prolly tree (state.ts)
  'chronolog:prolly': 'prolly@1#sha256-d5a9b73a3ac4d89843ad3af35a9adf18a6ba4a2c3d200c3f256bc200cd92fad9',
  // The effects program binds with its source's builtins and keeps its releases in SQLite.
  'chronolog:sqlite': 'sqlite-cas@1#sha256-972cd7a37ab329d2fcfd6abfa0db71407b70324b4c79730f69949669420f4e63',
})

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
  /** Who makes the ledger domain final: owners' or a committee's anchors by default, a notary as one option. */
  readonly settlement: SettlementPolicy
  readonly domain?: string
  /** Who makes the ledger domain final when it is not `settlement` (its `DomainSpec.settlement`). */
  readonly ledgerSettlement?: SettlementPolicy
  /** More domains of the same page log, such as an authored-order document domain. */
  readonly domains?: readonly DomainSpec[]
  readonly initialAuthority?: Parameters<typeof buildLogGenesis>[0]['initialAuthority']
}

/** A page log with one authored-order ledger domain holding the `ledger` and `effects` topics, and `domains`. */
export function createLedgerLog(options: LedgerLogOptions) {
  const domain: DomainSpec = { domain: options.domain ?? 'escrow', label: 'public', isDefaultDomain: true, topics: ['ledger', 'effects'],
    ...(options.ledgerSettlement !== undefined ? { settlement: options.ledgerSettlement } : {}) }
  return buildLogGenesis({ creator: options.creator, createdAtMs: options.createdAtMs, settlement: options.settlement,
    domains: [domain, ...(options.domains ?? []).map(d => ({ ...d, isDefaultDomain: false }))],
    initialAuthority: options.initialAuthority ?? [] })
}

// --- Domain records (packages/core/src/domains.ts), kept in the authority domain ---

/** The interpreter registry entry of the pinned CRL interpreter. */
export const CRL_REGISTRY_ENTRY: RegistryEntry = Object.freeze({
  registry: 'interpreter', name: 'crl', ref: fromHex(CRL_INTERPRETER_SHA256), profile: 'chronolog-ledger/crl/v1' })

/**
 * How a domain's record travels at a20f857a: as the `config` of an authority-domain binding of the
 * reserved topic `domain-record:<domain>` in that domain, to the pinned module below, which refuses
 * every write. Binding needs `bind` (the admin role); `seal bind domain-record:<domain>` freezes the
 * record, and Chronolog refuses any later binding of it (`AUTHORITY_SEALED`).
 * TODO(upstream: genesis v2 DomainRecord and the domain_* authority relations, ledger-cr 90c177ed; then read LogAuthorityView.finalityAt/laneAt/privacyAt).
 */
export const DOMAIN_RECORD_TOPIC_PREFIX = 'domain-record:'
export const domainRecordTopic = (domain: string) => DOMAIN_RECORD_TOPIC_PREFIX + domain
/**
 * Registry entries travel the same way (SOVEREIGN_DOMAINS.md `registry_entry`, seal action
 * `registry:<name>`): the config of an authority-domain binding of `registry:<registry>:<name>`, in
 * the authority domain, to the same read-only module; `seal bind registry:<registry>:<name>` freezes
 * the entry. The config is the entry with its `ref` as lowercase hex.
 * TODO(upstream: genesis v2 DomainRecord and the domain_* authority relations, ledger-cr 90c177ed; then read LogAuthorityView.finalityAt/laneAt/privacyAt).
 */
export const REGISTRY_TOPIC_PREFIX = 'registry:'
export const registryTopic = (e: Pick<RegistryEntry, 'registry' | 'name'>) => REGISTRY_TOPIC_PREFIX + e.registry + ':' + e.name
export const DOMAIN_RECORD_MODULE_SOURCE =
  "export default { reduce() { return { ok: false, code: 'domain-record:read_only' } }, query() { return null } }\n"

/**
 * The ledger domain as a page log runs it: authored order (Chronolog's fold), made final by the
 * anchors of `policy`'s signers (owners or a committee by default; a notary is one option), with
 * predicates run by the pinned CRL interpreter. `spec` is the domain as the genesis lists it.
 */
export function ledgerDomainRecord(spec: DomainSpec, policy: SettlementPolicy): DomainRecord {
  return { ...authoredDomainRecord(spec, policy), interpreters: [CRL_REGISTRY_ENTRY.name] }
}
/** Any other authored-order domain of the page log (a document, a chat): final by `policy`'s anchors. */
export function authoredDomainRecord(spec: DomainSpec, policy: SettlementPolicy): DomainRecord {
  return { domain: spec.domain, topics: [...spec.topics], isDefaultDomain: spec.isDefaultDomain, lane: 'authored-order',
    finality: { verifier: 'anchor-quorum', policy }, privacy: genesisPrivacy({ trustAxes: { dataPath: 'default', metadata: 'default' } }, spec) }
}
/** The honest records of every application domain of `genesis` (the ledger domain `ledgerDomain`). */
export function genesisDomainRecords(genesis: DomainLogGenesis, ledgerDomain = 'escrow'): DomainRecord[] {
  return genesis.domains.map(spec => {
    const settlement = spec.settlement ?? genesis.settlement
    const record = spec.domain === ledgerDomain ? ledgerDomainRecord(spec, settlement) : authoredDomainRecord(spec, settlement)
    return { ...record, privacy: genesisPrivacy(genesis, spec) }
  })
}

/**
 * What a20f857a's genesis applies to a domain, in record terms: its label is the content (public or
 * a key group), the log-wide `trustAxes.metadata` the author time and author, `trustAxes.dataPath`
 * the host's view. Disclosure has no genesis counterpart.
 */
function genesisPrivacy(genesis: { readonly trustAxes: Pick<DomainLogGenesis['trustAxes'], 'dataPath' | 'metadata'> }, spec: DomainSpec): DomainPrivacy {
  const hardened = genesis.trustAxes.metadata === 'hardened'
  return { content: spec.label === 'public' ? 'public' : { group: spec.label }, authorTime: hardened ? 'sealed' : 'shown',
    author: hardened ? 'pseudonym' : 'shown', hostView: genesis.trustAxes.dataPath === 'hardened' ? 'opaque' : 'store-and-relay',
    disclosure: PUBLIC_DOMAIN.disclosure }
}

/** The page log's per-fact fold budget at a20f857a (log-session.ts `fuelBudget`), whatever a record asks. */
export const PAGE_LOG_FACT_FUEL = 1_000_000

const sameSet = (a: readonly string[], b: readonly string[]) => a.length === b.length && [...a].sort().join('\n') === [...b].sort().join('\n')

/**
 * Why a replica must not follow the page log under `records`, or null. Every application domain of
 * the genesis must have exactly one record; the record must be valid (`domainRecordProblem`) and
 * state the domain as the genesis does (topics, default domain, privacy, the fact fuel Chronolog
 * applies); its lane must be one a page log runs (authored order) and its verifier one this replica
 * implements: `anchor-quorum` whose policy is the settlement Chronolog applies to the domain
 * (`settlementPoliciesEqual`, `'none'` included). Named interpreters must be registered, and the ledger domain's must include
 * the interpreter this replica runs. Codes: `DOMAIN_UNDECLARED`, `DECLARATION_DUPLICATE`,
 * `DECLARATION_INVALID:<field>`, `LANE_UNSUPPORTED`, `FINALITY_VERIFIER_UNSUPPORTED`,
 * `DECLARATION_MISMATCH`, `INTERPRETER_UNSUPPORTED`.
 */
export function declarationRefusal(input: {
  readonly genesis: DomainLogGenesis
  readonly records: readonly DomainRecord[]
  /** The registry entries in force (`authorityRecordsAt`). */
  readonly registry: readonly RegistryEntry[]
  readonly ledgerDomain: string
  readonly interpreterSha256: string
}): string | null {
  const registry = input.registry
  for (const e of registry) if (registryEntryProblem(e)) return 'DECLARATION_INVALID:registry'
  const byId = new Map<string, DomainRecord>()
  for (const d of input.records) {
    const problem = domainRecordProblem(d)
    if (problem) return 'DECLARATION_INVALID:' + problem
    if (byId.has(d.domain)) return 'DECLARATION_DUPLICATE:' + d.domain
    byId.set(d.domain, d)
  }
  for (const spec of input.genesis.domains) {
    const d = byId.get(spec.domain)
    if (!d) return 'DOMAIN_UNDECLARED:' + spec.domain
    if (d.finality.verifier !== 'anchor-quorum') {
      // `bft-qc` stays evidence on this interface: a weighted committee's QCs are checked offline
      // (`verifySettlementQC`), never as the domain's finality.
      // TODO(upstream: a settled-sequence lane and a pluggable finality verifier; then follow bft-qc, sequencer, optimistic, external-anchor and zk-validity domains).
      return 'FINALITY_VERIFIER_UNSUPPORTED:' + d.finality.verifier
    }
    // TODO(upstream: a settled-sequence lane on page logs; then follow settled-sequence domains).
    if (d.lane !== 'authored-order') return 'LANE_UNSUPPORTED:' + spec.domain
    const settlement = spec.settlement ?? input.genesis.settlement
    const same = settlementPoliciesEqual(d.finality.policy, settlement)
    const privacy = genesisPrivacy(input.genesis, spec)
    const content = (p: DomainPrivacy) => p.content === 'public' ? 'public' : 'group:' + p.content.group
    if (!same || !sameSet(d.topics, spec.topics) || d.isDefaultDomain !== spec.isDefaultDomain ||
        (d.factFuel ?? PAGE_LOG_FACT_FUEL) !== PAGE_LOG_FACT_FUEL || content(d.privacy) !== content(privacy) ||
        d.privacy.authorTime !== privacy.authorTime || d.privacy.author !== privacy.author || d.privacy.hostView !== privacy.hostView)
      return 'DECLARATION_MISMATCH:' + spec.domain
    for (const name of d.interpreters ?? [])
      if (!registry.some(e => e.registry === 'interpreter' && e.name === name)) return 'DECLARATION_INVALID:unregistered'
    if (spec.domain === input.ledgerDomain && !registry.some(e => e.registry === 'interpreter' && (d.interpreters ?? []).includes(e.name) &&
        toHex(e.ref) === input.interpreterSha256)) return 'INTERPRETER_UNSUPPORTED'
  }
  return null
}

/**
 * The domain records and registry entries an authority view holds at a cut: each binding of a
 * `domain-record:<d>` topic in domain `d`, and of a `registry:<registry>:<name>` topic in the
 * authority domain, to the pinned record module, its config the record or entry. A binding of a
 * reserved topic that is not one is `DECLARATION_INVALID:carrier`.
 */
export function authorityRecordsAt(bindings: ReadonlyMap<string, BindRegister> | readonly BindRegister[], moduleRef: string):
    { readonly ok: true; readonly records: DomainRecord[]; readonly registry: RegistryEntry[] } | { readonly ok: false; readonly code: string } {
  const records: DomainRecord[] = [], registry: RegistryEntry[] = []
  const carrier = (b: BindRegister) => b.module === moduleRef && b.exportName === 'default' && !Object.keys(b.imports).length &&
    !Object.keys(b.builtins).length && b.config !== null && typeof b.config === 'object'
  const invalid = { ok: false, code: 'DECLARATION_INVALID:carrier' } as const
  for (const b of bindings.values()) {
    if (b.topic.startsWith(DOMAIN_RECORD_TOPIC_PREFIX)) {
      const domain = b.topic.slice(DOMAIN_RECORD_TOPIC_PREFIX.length), config = b.config as DomainRecord
      if (!carrier(b) || b.domain !== domain || config.domain !== domain) return invalid
      records.push(config)
    } else if (b.topic.startsWith(REGISTRY_TOPIC_PREFIX)) {
      const config = b.config as { registry: RegistryEntry['registry']; name: string; ref: string; profile: string }
      if (!carrier(b) || b.domain !== 'authority' || typeof config.ref !== 'string' || !/^[0-9a-f]{64}$/.test(config.ref) ||
          b.topic !== registryTopic(config)) return invalid
      registry.push({ registry: config.registry, name: config.name, ref: fromHex(config.ref), profile: config.profile })
    }
  }
  return { ok: true, records, registry }
}

export interface LedgerSessionOptions {
  readonly genesis: DomainLogGenesis
  readonly identity: LogIdentity
  readonly now?: () => number
  readonly domain?: string
  readonly content?: LedgerContent
  /** A log service, only where Chronolog a20f857a requires one (`installLedgerCheckpoint`); replicas are hostless otherwise. */
  readonly host?: LogServiceApi
}

/** One signed ledger transition and what it brings with it. */
export interface LedgerTransition {
  readonly intent: TransitionIntent
  /** ML-DSA-65 public keys of the required signers. */
  readonly keys: readonly Uint8Array[]
  readonly agreements?: readonly SignedBilateralAgreement[]
  readonly programs?: readonly Program[]
}

export function transitionPayload(t: LedgerTransition): TransitionPayload {
  return {
    intent: toHex(encodeLedgerCbor(encodeTransitionIntent(t.intent))),
    keys: t.keys.map(toHex),
    ...(t.agreements?.length ? { agreements: t.agreements.map(a => toHex(encodeLedgerCbor(encodeSignedBilateralAgreement(a)))) } : {}),
    ...(t.programs?.length ? { programs: t.programs.map(p => toHex(encodeProgram(p))) } : {}),
  }
}

/** The message a required signer signs for `body` (text: hex of the signature payload). */
export const intentMessage = (body: IntentBody) => utf8(signedMessage(sigPayload(body.logId, body.domainId, txId(body))))
/** The message both agreement parties sign. */
export const agreementMessage = (digest: Uint8Array) => utf8(signedMessage(digest))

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
    readonly cas: ContentAddressedStore, readonly refs: { readonly program: string; readonly interpreter: string; readonly record: string },
    readonly genesis: DomainLogGenesis) {}

  /**
   * Why this replica must not follow the log now, or null: the domain records its authority view
   * holds at `cutMs` (default: everything it holds) must state every application domain of the
   * genesis as it can follow it (`declarationRefusal`). No authority view, or no record, refuses:
   * a replica never follows a domain unchecked.
   */
  declarationRefusal(cutMs?: number): string | null {
    const authority = this.session.authority
    if (!authority) return 'DOMAIN_UNDECLARED:' + this.genesis.domains[0]!.domain
    const found = authorityRecordsAt(cutMs === undefined ? this.session.bindings() : authority.bindings(cutMs), this.refs.record)
    if (!found.ok) return found.code
    return declarationRefusal({ genesis: this.genesis, records: found.records, registry: found.registry, ledgerDomain: this.domain,
      interpreterSha256: toHex(sha256(this.content.interpreter)) })
  }

  /** Throw the refusal unless the domain records let this replica follow the log (at `cutMs`). */
  requireDeclared(cutMs?: number): void {
    const refusal = this.declarationRefusal(cutMs)
    if (refusal) throw new Error(refusal)
  }

  /**
   * State domain records and registry entries in the authority domain (an admin act) and, with
   * `seal`, freeze them: Chronolog then refuses any change. `records` defaults to the honest records
   * of the genesis (`genesisDomainRecords`), `options.registry` to the pinned CRL interpreter's entry.
   */
  async declare(records: readonly DomainRecord[] = genesisDomainRecords(this.genesis, this.domain),
      options: { readonly seal?: boolean; readonly registry?: readonly RegistryEntry[] } = {}) {
    const registry = options.registry ?? [CRL_REGISTRY_ENTRY]
    const topics = [...records.map(r => domainRecordTopic(r.domain)), ...registry.map(registryTopic)]
    const bind = (domain: string, topic: string, config: unknown) => ({ relation: 'bind', domain, topic, module: this.refs.record,
      exportName: 'default', imports: {}, builtins: {}, initialState: null, config })
    const result = await this.session.submitAuthority([
      ...records.map(r => bind(r.domain, domainRecordTopic(r.domain), r)),
      ...registry.map(e => bind('authority', registryTopic(e), { registry: e.registry, name: e.name, ref: toHex(e.ref), profile: e.profile })),
      ...(options.seal ? topics.map(topic => ({ relation: 'seal', action: 'bind', resource: topic })) : []),
    ] as never)
    if (!result.ok) throw new Error('declaration refused: ' + (result as { code?: string }).code)
  }

  /**
   * Open a replica. Its CAS is seeded with the program, interpreter and effects program: the peer
   * fact protocol carries no CAS content.
   * TODO(upstream: peer CAS fetch over the fact protocol; then fetch declared content from peers).
   */
  static async open(options: LedgerSessionOptions): Promise<LedgerSession> {
    const content = options.content ?? await loadLedgerContent()
    const domain = options.domain ?? 'escrow'
    const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
    const sandbox = new QuickJsSandbox({ builtins: createBuiltinRuntime({ providers: [sqliteProvider()] }) })
    const session = new LogSession({ logId: options.genesis.logId, genesis: options.genesis, identity: options.identity,
      domains: options.genesis.domains, modules: { cas, sandbox }, ...(options.now !== undefined ? { now: options.now } : {}),
      ...(options.host !== undefined ? { host: options.host } : {}) })
    const program = await cas.put(content.program, [], 'public')
    const interpreter = await cas.put(content.interpreter, [], 'public')
    if ('cas:sha256-' + await cas.put(utf8(EFFECTS_PROGRAM_SOURCE), [], 'public') !== EFFECTS_PROGRAM_REF)
      throw new Error('effects program ref mismatch')
    const record = await cas.put(utf8(DOMAIN_RECORD_MODULE_SOURCE), [], 'public')
    return new LedgerSession(session, domain, content, cas,
      { program: 'cas:sha256-' + program, interpreter: 'cas:sha256-' + interpreter, record: 'cas:sha256-' + record }, options.genesis)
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
    return { format: LEDGER_PROGRAM_FORMAT, crl: this.refs.interpreter, predicates: 'reference', logId: this.session.logId, domainId: this.domain,
      authorityCutMs: '1', maxFuel: '1000000', revokedPrincipals: [], revokedCaps: [], caps: [], ...overrides }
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
   * Write one transition. The fact applies provisionally at once. If the transition intends payouts,
   * the same fact carries an `effects` release for each (the author computes them by simulating the
   * transition; the effects program refuses a release whose intention or digest does not match, which
   * refuses the whole fact). `commandId` makes the request retryable and names its effect ids.
   */
  async submit(transition: LedgerTransition, options: { commandId: string; authorTimeMs?: number; destination?: string }): Promise<SubmitResult> {
    this.requireDeclared()
    const input = transitionPayload(transition)
    const part = { topic: 'ledger', command: 'transition', input }
    const before = await this.read()
    const sim = await this.session.simulateCommand({ domain: this.domain, parts: [part], commandId: options.commandId, gasLimit: LEDGER_GAS_LIMIT,
      ...(options.authorTimeMs !== undefined ? { authorTimeMs: options.authorTimeMs } : {}) } as never)
    const after = sim.topicStates.ledger as LedgerStateJson | null | undefined
    const effects = after && sim.outcomes[0]?.status === 'accepted'
      ? Object.keys(after.intentions).filter(id => !Object.hasOwn(before.intentions, id)) : []
    const more = effects.map(id => ({ topic: 'effects', command: 'release', input: { command: 'release', arguments: {
      effectId: id, payloadDigest: effectPayloadDigest(after!.intentions[id]!.payload as never), destination: options.destination ?? 'payouts' } } }))
    const res = await this.session.authorCommand({ domain: this.domain, topic: 'ledger', command: 'transition', input, gasLimit: LEDGER_GAS_LIMIT,
      commandId: options.commandId, ...(options.authorTimeMs !== undefined ? { authorTimeMs: options.authorTimeMs } : {}),
      ...(more.length ? { more } : {}) })
    if (res.provisionalOutcomes.every(o => o.status === 'accepted')) return { factId: res.factId, outcome: 'accepted', effects }
    // The refused part's reason (the others report ATOMIC_FACT_ROLLED_BACK)
    const refused = res.provisionalOutcomes.find(o => o.status !== 'accepted' && o.reason !== 'ATOMIC_FACT_ROLLED_BACK') ?? res.provisionalOutcomes[0]
    const reason = refused?.reason
    return { factId: res.factId, outcome: refusalCode(reason), ...(reason !== undefined ? { detail: reason } : {}), effects: [] }
  }

  /** The ledger topic as this replica has folded it (provisional). */
  async read(): Promise<LedgerStateJson> {
    this.requireDeclared()
    return await this.session.query(this.domain, 'ledger', null) as LedgerStateJson
  }

  /** The ids (hex) of the ledger's live objects. */
  async objects(): Promise<string[]> {
    this.requireDeclared()
    return await this.session.query(this.domain, 'ledger', { query: 'objects' }) as string[]
  }

  /** A live object's canonical CBOR (hex), or null. */
  async object(objectId: string): Promise<string | null> {
    this.requireDeclared()
    return await this.session.query(this.domain, 'ledger', { query: 'object', arguments: { objectId } }) as string | null
  }
  /**
   * The ledger topic at the domain's final cut, or `pending`. Final reads check the records and
   * registry entries the authority domain held at that cut too: a cut at which some domain has no
   * record yet is not final for this replica (`pending`, reason `undeclared-at-cut`).
   */
  async readFinal(): Promise<Awaited<ReturnType<LogSession['queryFinal']>> | { readonly kind: 'pending'; readonly reason: 'undeclared-at-cut' }> {
    if (!this.declaredAtFinalCut()) return { kind: 'pending', reason: 'undeclared-at-cut' }
    return await this.session.queryFinal(this.domain, 'ledger', null)
  }
  /** A fact's standing; a decision at a final cut that no record covers yet is only `provisional`. */
  status(factId: string): ReturnType<LogSession['factStatus']> {
    const declared = this.declaredAtFinalCut()
    const status = this.session.factStatus(this.domain, factId)
    return !declared && (status === 'final' || status === 'accepted') ? 'provisional' : status
  }
  /**
   * Whether the domain's final cut is one this replica follows: every check of `requireDeclared`
   * now, then the records in force at the cut. A record that contradicts the genesis at the cut
   * throws; a domain with no record in force at the cut makes the cut not final here (false).
   */
  private declaredAtFinalCut(): boolean {
    this.requireDeclared()
    const cut = this.session.finality(this.domain).finalThroughMs
    if (cut === null) return true
    const refusal = this.declarationRefusal(cut)
    if (refusal === null) return true
    if (refusal.startsWith('DOMAIN_UNDECLARED:')) return false
    throw new Error(refusal)
  }
  /**
   * A ledger fact's outcome on this replica now: `accepted` or the refusal code, final once
   * `status(factId)` is `final`; until then an earlier-authored fact arriving later can change it.
   */
  outcome(factId: string): { readonly outcome: string; readonly detail?: string } | undefined {
    this.requireDeclared()
    const command = this.session.finalCommand(this.domain, factId) ?? this.session.provisionalCommands(this.domain).find(c => c.factId === factId)
    if (!command || command.parts.some(p => p.outcome === undefined)) return undefined
    if (command.parts.every(p => p.outcome === 'accepted')) return { outcome: 'accepted' }
    const refused = command.parts.find(p => p.outcome !== 'accepted' && p.reason !== 'ATOMIC_FACT_ROLLED_BACK') ?? command.parts[0]!
    return { outcome: refusalCode(refused.reason), ...(refused.reason !== undefined ? { detail: refused.reason } : {}) }
  }
  refusal(factId: string) { return this.session.refusalOf(factId) }

  /**
   * A payout's release record once it is final, else null. The read createSessionEffects makes for a
   * LogApplicationSession, on a hostless LogSession.
   * TODO(upstream: createSessionEffects over a hostless LogSession; then return its VerifiedEffectRelease).
   */
  async finalRelease(effectId: string): Promise<unknown> {
    if (!this.declaredAtFinalCut()) return null
    const read = await this.session.queryFinal(this.domain, 'effects', { query: 'release', arguments: { effectId } })
    return read.kind === 'final' && read.binding.module === EFFECTS_PROGRAM_REF ? read.value : null
  }
  async provisionalRelease(effectId: string): Promise<unknown> {
    this.requireDeclared()
    return await this.session.query(this.domain, 'effects', { query: 'release', arguments: { effectId } })
  }

  /** Chronolog's checkpoint of the ledger domain (`chronolog-log-checkpoint/v2`). */
  async exportCheckpoint() {
    if (!this.declaredAtFinalCut()) return null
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
 * At a20f857a `installCheckpoints` refuses a session without a host (it never calls it), so the new
 * replica opens with an in-process `LogService` that holds and relays nothing: `openCheckpointReplica`.
 * TODO(upstream: hostless installCheckpoints and bindTopic).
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
  // The target follows the domain only as the authority domain it just received declares it
  target.requireDeclared()
  target.requireDeclared(claim.throughMs)
  const result = await target.session.installCheckpoints([{ checkpoint: { throughMs: claim.throughMs, stateRoot: claim.stateRoot, claim }, bundle: bytes }])
  return { ...result, claim, bundle: bytes }
}

/** A fresh replica able to install a checkpoint: see `installLedgerCheckpoint` (TODO(upstream: hostless installCheckpoints and bindTopic)). */
export function openCheckpointReplica(options: Omit<LedgerSessionOptions, 'host'>): Promise<LedgerSession> {
  return LedgerSession.open({ ...options, host: new LogService(options.now !== undefined ? { now: options.now } : {}) as unknown as LogServiceApi })
}

/** The program's refusal code from Chronolog's outcome reason (`<code>` or `<code>: <detail>`). */
function refusalCode(reason: string | undefined): string {
  if (reason === undefined) return 'refused'
  return reason.split(': ')[0]!
}
