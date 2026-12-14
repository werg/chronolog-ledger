/**
 * The ledger on a Chronolog page log: a thin layer over `LogSession`. Chronolog orders the facts,
 * authenticates authors, folds, decides finality from anchors and checkpoints the log; the ledger
 * contributes one pinned program (the bundled transition kernel, `@chronolog-ledger/ledger-program`)
 * on its domain's `ledger` topic, the pinned CRL interpreter it calls through `chronolog:wasm`, and
 * the closed `chronolog/effects` program on the same domain for payouts.
 *
 * Writes apply provisionally at once (`submit` returns the provisional outcome); finality is opt-in
 * (`status`, `readFinal`, `finalRelease`). Replicas sync peer to peer (`reconcilePeerSessions`).
 */
import { readFile } from 'node:fs/promises'
import {
  buildLogGenesis, createBuiltinRuntime, LogSession, sqliteProvider,
  type DomainLogGenesis, type DomainSpec, type SettlementPolicy,
} from '@chronolog/peer-session'
import { ContentAddressedStore, MemoryBytesStore, QuickJsSandbox } from '@chronolog/peer-session/kernel'
import { EFFECTS_PROGRAM_REF, EFFECTS_PROGRAM_SOURCE, effectPayloadDigest } from '@chronolog/peer-session/effects'
import {
  encodeLedgerCbor, encodeSignedBilateralAgreement, encodeTransitionIntent, equalBytes, fromHex, sha256, sigPayload, toHex,
  txId, type IntentBody, type SignedBilateralAgreement, type TransitionIntent,
} from '@chronolog-ledger/core'
import { encodeProgram, type Program } from '@chronolog-ledger/crl-ref'
import {
  genesisState, LEDGER_PROGRAM_FORMAT, signedMessage,
  type LedgerGenesis, type LedgerProgramConfig, type LedgerStateJson, type TransitionPayload,
} from '@chronolog-ledger/ledger-program'
import { bundleLedgerReducer } from '../../ledger-program/src/bundle.js'
import { CRL_INTERPRETER_SHA256 } from './wasm-interpreter.js'

/** Fuel a ledger fact may spend: Chronolog's per-fact maximum (5,000,000). CRL statement fuel binds first. */
export const LEDGER_GAS_LIMIT = 5_000_000

type LogIdentity = ConstructorParameters<typeof LogSession>[0]['identity']
const utf8 = (s: string) => new TextEncoder().encode(s)

/** Builtins the ledger binding enables (versions from Chronolog's runtime manifest at a20f857a). */
export const LEDGER_BUILTINS = Object.freeze({
  'chronolog:wasm': 'wasm@1',
  'chronolog:crypto': 'crypto@5',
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
  readonly initialAuthority?: Parameters<typeof buildLogGenesis>[0]['initialAuthority']
}

/** A page log with one authored-order ledger domain holding the `ledger` and `effects` topics. */
export function createLedgerLog(options: LedgerLogOptions) {
  const domain: DomainSpec = { domain: options.domain ?? 'escrow', label: 'public', isDefaultDomain: true, topics: ['ledger', 'effects'] }
  return buildLogGenesis({ creator: options.creator, createdAtMs: options.createdAtMs, settlement: options.settlement,
    domains: [domain], initialAuthority: options.initialAuthority ?? [] })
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
    readonly refs: { readonly program: string; readonly interpreter: string }) {}

  /**
   * Open a replica. Its CAS is seeded with the program, interpreter and effects program: the peer
   * fact protocol carries no CAS content.
   * TODO(upstream: peer CAS fetch over the fact protocol; then fetch declared content from peers).
   */
  static async open(options: LedgerSessionOptions): Promise<LedgerSession> {
    const content = options.content ?? await loadLedgerContent()
    const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
    const sandbox = new QuickJsSandbox({ builtins: createBuiltinRuntime({ providers: [sqliteProvider()] }) })
    const session = new LogSession({ logId: options.genesis.logId, genesis: options.genesis, identity: options.identity,
      domains: options.genesis.domains, modules: { cas, sandbox }, ...(options.now !== undefined ? { now: options.now } : {}) })
    const program = await cas.put(content.program, [], 'public')
    const interpreter = await cas.put(content.interpreter, [], 'public')
    if ('cas:sha256-' + await cas.put(utf8(EFFECTS_PROGRAM_SOURCE), [], 'public') !== EFFECTS_PROGRAM_REF)
      throw new Error('effects program ref mismatch')
    return new LedgerSession(session, options.domain ?? 'escrow', content,
      { program: 'cas:sha256-' + program, interpreter: 'cas:sha256-' + interpreter })
  }

  /** The program config a binding signs; `logId` defaults to the page log's id. */
  config(overrides: Partial<Omit<LedgerProgramConfig, 'format' | 'crl'>> = {}): LedgerProgramConfig {
    return { format: LEDGER_PROGRAM_FORMAT, crl: this.refs.interpreter, predicates: 'reference', logId: this.session.logId, domainId: this.domain,
      authorityHeight: '1', maxFuel: '1000000', revokedPrincipals: [], revokedCaps: [], caps: [], ...overrides }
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
    if (process.env.LEDGER_DEBUG) console.log('USAGE', JSON.stringify(sim.outcomes.map(o => [o.status, o.reason, o.usage, o.totalFuel])))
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
  /** The ledger topic at the domain's final cut, or `pending`. */
  readFinal() { return this.session.queryFinal(this.domain, 'ledger', null) }
  status(factId: string): ReturnType<LogSession['factStatus']> { return this.session.factStatus(this.domain, factId) }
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

/** The program's refusal code from Chronolog's outcome reason (`<code>` or `<code>: <detail>`). */
function refusalCode(reason: string | undefined): string {
  if (reason === undefined) return 'refused'
  return reason.split(': ')[0]!
}
