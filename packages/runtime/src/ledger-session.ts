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
  type DomainLogGenesis, type DomainSpec, type LogServiceApi, type SettlementPolicy,
} from '@chronolog/peer-session'
import { ContentAddressedStore, MemoryBytesStore, QuickJsSandbox } from '@chronolog/peer-session/kernel'
import { EFFECTS_PROGRAM_REF, EFFECTS_PROGRAM_SOURCE, effectPayloadDigest } from '@chronolog/peer-session/effects'
import {
  domainDeclarationProblem, encodeAnchorPolicy, encodeLedgerCbor, encodeSignedBilateralAgreement, encodeTransitionIntent,
  equalBytes, fromHex, PUBLIC_DOMAIN, registryEntryProblem, sha256, sigPayload, toHex, txId,
  type AnchorPolicy, type DomainDeclaration, type IntentBody, type RegistryEntry, type SignedBilateralAgreement,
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

// --- Domain declarations (packages/core/src/domains.ts), enforced when a replica opens ---

/** The interpreter registry entry of the pinned CRL interpreter. */
export const CRL_REGISTRY_ENTRY: RegistryEntry = Object.freeze({
  registry: 'interpreter', name: 'crl', ref: fromHex(CRL_INTERPRETER_SHA256), profile: 'chronolog-ledger/crl/v1' })

/**
 * The ledger domain as a page log runs it: authored order (Chronolog's fold), made final by the
 * anchors of `policy`'s signers (owners or a committee by default; a notary is one option), with
 * predicates run by the pinned CRL interpreter.
 */
export function ledgerDomainDeclaration(domainId: string, policy: AnchorPolicy | 'none'): DomainDeclaration {
  return { ...authoredDomainDeclaration(domainId, policy), interpreters: [CRL_REGISTRY_ENTRY.name] }
}
/** Any other authored-order domain of the page log (a document, a chat): final by `policy`'s anchors. */
export function authoredDomainDeclaration(domainId: string, policy: AnchorPolicy | 'none'): DomainDeclaration {
  return { domainId, lane: 'authored-order', finality: policy === 'none' ? { kind: 'none' } : { kind: 'anchor-quorum', policy },
    privacy: PUBLIC_DOMAIN, interpreters: [], proofVerifiers: [] }
}

/**
 * Why a replica must not follow the page log under `declarations`, or null. Every application domain
 * must be declared; the declaration must be valid (`domainDeclarationProblem`); its lane must be one
 * a page log runs (authored order) and its finality verifier one this replica implements: `none`, or
 * `anchor-quorum` whose policy is exactly the settlement Chronolog applies to the domain. Declared
 * interpreters must be registered, and the ledger domain's must include the interpreter this replica
 * runs. Codes: `DOMAIN_UNDECLARED`, `DECLARATION_DUPLICATE`, `DECLARATION_INVALID:<field>`,
 * `LANE_UNSUPPORTED`, `FINALITY_VERIFIER_UNSUPPORTED`, `DECLARATION_MISMATCH`, `INTERPRETER_UNSUPPORTED`.
 */
export function declarationRefusal(input: {
  readonly genesis: DomainLogGenesis
  readonly declarations: readonly DomainDeclaration[]
  readonly registry?: readonly RegistryEntry[]
  readonly ledgerDomain: string
  readonly interpreterSha256: string
}): string | null {
  const registry = input.registry ?? [CRL_REGISTRY_ENTRY]
  for (const e of registry) if (registryEntryProblem(e)) return 'DECLARATION_INVALID:registry'
  const byId = new Map<string, DomainDeclaration>()
  for (const d of input.declarations) {
    if (byId.has(d.domainId)) return 'DECLARATION_DUPLICATE:' + d.domainId
    byId.set(d.domainId, d)
  }
  for (const spec of input.genesis.domains) {
    const d = byId.get(spec.domain)
    if (!d) return 'DOMAIN_UNDECLARED:' + spec.domain
    const problem = domainDeclarationProblem(d)
    if (problem) return 'DECLARATION_INVALID:' + problem
    if (d.finality.kind !== 'none' && d.finality.kind !== 'anchor-quorum') {
      // `bft-qc` stays evidence on this interface: a weighted committee's QCs are checked offline
      // (`verifySettlementQC`), never as the domain's finality.
      // TODO(upstream: a settled-sequence lane and a pluggable finality verifier; then follow bft-qc, sequencer, optimistic, external-anchor and zk-validity domains).
      return 'FINALITY_VERIFIER_UNSUPPORTED:' + d.finality.kind
    }
    // TODO(upstream: a settled-sequence lane on page logs; then follow settled-sequence domains).
    if (d.lane !== 'authored-order') return 'LANE_UNSUPPORTED:' + spec.domain
    const settlement = spec.settlement ?? input.genesis.settlement
    if (d.finality.kind === 'none') {
      if (settlement !== 'none') return 'DECLARATION_MISMATCH:' + spec.domain
    } else {
      // Signers by key only: a role-based policy cannot be pinned outside the log's authority state.
      let same = false
      try { same = settlement !== 'none' && equalBytes(encodeAnchorPolicy(d.finality.policy), encodeAnchorPolicy(settlement)) } catch { same = false }
      if (!same) return 'DECLARATION_MISMATCH:' + spec.domain
    }
    for (const name of d.interpreters)
      if (!registry.some(e => e.registry === 'interpreter' && e.name === name)) return 'DECLARATION_INVALID:unregistered'
    if (spec.domain === input.ledgerDomain && !registry.some(e => e.registry === 'interpreter' && d.interpreters.includes(e.name) &&
        toHex(e.ref) === input.interpreterSha256)) return 'INTERPRETER_UNSUPPORTED'
  }
  return null
}

export interface LedgerSessionOptions {
  readonly genesis: DomainLogGenesis
  readonly identity: LogIdentity
  readonly now?: () => number
  readonly domain?: string
  readonly content?: LedgerContent
  /**
   * How each domain of the page log is declared. Given, the replica refuses to open unless every
   * domain is declared and followable (`declarationRefusal`).
   * TODO(upstream: domain declarations on the page log's authority domain; then read them from the log and require them).
   */
  readonly declarations?: readonly DomainDeclaration[]
  /** The interpreter and proof-verifier registry the declarations name (default: the CRL interpreter). */
  readonly registry?: readonly RegistryEntry[]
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
    readonly cas: ContentAddressedStore, readonly refs: { readonly program: string; readonly interpreter: string }) {}

  /**
   * Open a replica. Its CAS is seeded with the program, interpreter and effects program: the peer
   * fact protocol carries no CAS content.
   * TODO(upstream: peer CAS fetch over the fact protocol; then fetch declared content from peers).
   */
  static async open(options: LedgerSessionOptions): Promise<LedgerSession> {
    const content = options.content ?? await loadLedgerContent()
    const domain = options.domain ?? 'escrow'
    if (options.declarations) {
      const refusal = declarationRefusal({ genesis: options.genesis, declarations: options.declarations, ledgerDomain: domain,
        interpreterSha256: toHex(sha256(content.interpreter)), ...(options.registry ? { registry: options.registry } : {}) })
      if (refusal) throw new Error(refusal)
    }
    const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
    const sandbox = new QuickJsSandbox({ builtins: createBuiltinRuntime({ providers: [sqliteProvider()] }) })
    const session = new LogSession({ logId: options.genesis.logId, genesis: options.genesis, identity: options.identity,
      domains: options.genesis.domains, modules: { cas, sandbox }, ...(options.now !== undefined ? { now: options.now } : {}),
      ...(options.host !== undefined ? { host: options.host } : {}) })
    const program = await cas.put(content.program, [], 'public')
    const interpreter = await cas.put(content.interpreter, [], 'public')
    if ('cas:sha256-' + await cas.put(utf8(EFFECTS_PROGRAM_SOURCE), [], 'public') !== EFFECTS_PROGRAM_REF)
      throw new Error('effects program ref mismatch')
    return new LedgerSession(session, domain, content, cas,
      { program: 'cas:sha256-' + program, interpreter: 'cas:sha256-' + interpreter })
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
    return await this.session.query(this.domain, 'ledger', null) as LedgerStateJson
  }

  /** The ids (hex) of the ledger's live objects. */
  async objects(): Promise<string[]> {
    return await this.session.query(this.domain, 'ledger', { query: 'objects' }) as string[]
  }

  /** A live object's canonical CBOR (hex), or null. */
  async object(objectId: string): Promise<string | null> {
    return await this.session.query(this.domain, 'ledger', { query: 'object', arguments: { objectId } }) as string | null
  }
  /** The ledger topic at the domain's final cut, or `pending`. */
  readFinal() { return this.session.queryFinal(this.domain, 'ledger', null) }
  status(factId: string): ReturnType<LogSession['factStatus']> { return this.session.factStatus(this.domain, factId) }
  /**
   * A ledger fact's outcome on this replica now: `accepted` or the refusal code, final once
   * `status(factId)` is `final`; until then an earlier-authored fact arriving later can change it.
   */
  outcome(factId: string): { readonly outcome: string; readonly detail?: string } | undefined {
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
    const read = await this.session.queryFinal(this.domain, 'effects', { query: 'release', arguments: { effectId } })
    return read.kind === 'final' && read.binding.module === EFFECTS_PROGRAM_REF ? read.value : null
  }
  async provisionalRelease(effectId: string): Promise<unknown> {
    return await this.session.query(this.domain, 'effects', { query: 'release', arguments: { effectId } })
  }

  /** Chronolog's checkpoint of the ledger domain (`chronolog-log-checkpoint/v2`). */
  exportCheckpoint() { return this.session.exportCheckpoint(this.domain) }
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
