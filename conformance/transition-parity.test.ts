import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { beforeAll, describe, expect, it } from 'vitest'
import {
  encodeLedgerCbor, fromHex, nil, principalId, sha256, toCbor, toHex, txId, utf8,
  type ObjectRef, type OwnershipGuard, type SignedBilateralAgreement, type TransitionIntent, type VersionedObject,
} from '@chronolog-ledger/core'
import { evalProgram, programRef, UnitTy, type Program } from '@chronolog-ledger/crl-ref'
import { escrow_v1 } from '@chronolog-ledger/ledger-program'
import {
  createLedgerReducer, encodeCrlRequest, executeTransition, genesisState, LEDGER_PROGRAM_FORMAT,
  ledgerTopicState, LedgerState, materializeOutputs, predicateContext, readObject,
  type BatchContext, type LedgerProgramConfig, type LedgerStateJson, type TransitionResult,
} from '@chronolog-ledger/ledger-program'
import {
  CRL_INTERPRETER_SHA256, CrlWasmInterpreter, createLedgerLog, LEDGER_GAS_LIMIT, LedgerSession, transitionPayload,
} from '@chronolog-ledger/runtime'
import { bundleLedgerReducer } from '../packages/ledger-program/src/bundle.js'
import * as PeerSession from '@chronolog/peer-session'
import * as PeerKernel from '@chronolog/peer-session/kernel'
import {
  ALICE, ALICE_PK, ALICE_REF, BOB, BOB_PK, fixed, fixtureSign, fixtureTextVerify, LOG_ID, SHARED_ESCROW, batchContext,
  ledgerGenesis, makeAgreement, makeFund, makeGenesis, makeSpend, makeTransfer, signIntent,
} from './ledger-fixtures.js'

/**
 * Three-way parity on ledger transitions: the Lean oracle (formal/lean/Oracle/Main.lean), the kernel
 * (`executeTransition`) with the reference CRL evaluator and with the pinned wasm interpreter, and the
 * production reducer, both in Node (`createLedgerReducer`, `predicates: 'reference'` and `'wasm'`) and
 * bundled in Chronolog's QuickJS sandbox on a hostless LogSession (`predicates: 'reference'`: a
 * page-log fact's 1,000,000 fuel cannot hold a wasm CRL call for escrow, measured below).
 *
 * Signatures are the Lean fixture double; the bundle verifies them through fixture-crypto.mjs.
 */
const ORACLE_BIN = fileURLToPath(new URL('../formal/lean/.lake/build/bin/crl-oracle', import.meta.url))
type LeanRow = { accepted: boolean; code: string; fuel: number; effects?: string[]; objectsRoot?: string; consumedRoot?: string }
const oracle = (...args: string[]): Record<string, any>[] =>
  execFileSync(ORACLE_BIN, args, { encoding: 'utf8' }).trim().split('\n').map(l => JSON.parse(l))
const vectors = new Map(oracle('all-vectors').map(r => [r.id as string, r]))
const leanVector = (id: string) => vectors.get(id) as LeanRow & Record<string, any>
const escrowCheck = (...args: string[]) => oracle('escrow-check', ...args)[0] as LeanRow

const binary = new Uint8Array(readFileSync(new URL('../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)))
const wasm = new CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)

/** `chronolog:wasm` invokeJson on a fresh instance, as Chronolog calls it (unmetered here). */
function nodeInvokeJson(_ref: string, exportName: string, input: unknown): unknown {
  const abi = new WebAssembly.Instance(new WebAssembly.Module(binary)).exports as unknown as
    { memory: WebAssembly.Memory; alloc(n: number): number } & Record<string, (p: number, n: number) => bigint>
  const data = new TextEncoder().encode(JSON.stringify(input))
  const ptr = abi.alloc(data.length)
  new Uint8Array(abi.memory.buffer, ptr, data.length).set(data)
  const out = abi[exportName]!(ptr, data.length)
  return JSON.parse(new TextDecoder().decode(new Uint8Array(abi.memory.buffer, Number(out >> 32n), Number(out & 0xffffffffn))))
}

// ---- Pre-states -------------------------------------------------------------------------------

const agreement = makeAgreement(500n)
const transfer = makeTransfer(false)
const init = makeFund(agreement)
const escrowOutput = materializeOutputs(init.body)[0]!
const escrowRef: ObjectRef = { objectId: escrowOutput.objectId, version: 0n }
const secondRef: ObjectRef = { objectId: fixed(50), version: 0n }
const release = { kind: 'Release', agreementSignedByBoth: false } as const
const toSeller: OwnershipGuard = { kind: 'ownedByPrincipal', principalId: BOB }
const toBuyer: OwnershipGuard = { kind: 'ownedByPrincipal', principalId: ALICE }
const lockedGuard: OwnershipGuard = { kind: 'ownedByPredicate', predicateRef: ['cas', fixed(7)], paramsDigest: fixed(8), checkOnInit: false }
const unitBytes = encodeLedgerCbor(toCbor({ _unit: true }))

/** A non-built-in predicate: accept a spend with exactly one output, else reject with code 7. */
const onePayout: Program = {
  version: 1, datumTy: UnitTy, redeemerTy: UnitTy,
  body: { tag: 'ite', cond: { tag: 'eq', a: { tag: 'vecLen', vecE: { tag: 'ctxOutputs' } }, b: { tag: 'litU64', n: 1n } },
    thenE: { tag: 'accept' }, elseE: { tag: 'reject', code: 7 } },
}
const lockedObject: VersionedObject = {
  objectId: fixed(60), version: 0n, domainId: 'escrow', resources: [], datum: unitBytes, capability: null,
  ownership: { kind: 'ownedByPredicate', predicateRef: programRef(onePayout), paramsDigest: fixed(8), checkOnInit: false },
  provenance: { originLogId: LOG_ID, originDomainId: 'escrow', createdTxId: fixed(0) },
}

const genesis = makeGenesis(agreement)
function accepted(r: TransitionResult): LedgerState {
  if (!r.ok) throw new Error(r.code)
  return r.state
}
const leanCtx = (overrides: Partial<BatchContext> = {}) => batchContext({ agreements: [agreement], ...overrides })
const transferred = accepted(executeTransition(genesis, transfer, batchContext()))
const funded = accepted(executeTransition(genesis, init, leanCtx()))
/** GV-11's pre-state, as the oracle builds it: a second escrow object and the supply it implies. */
const double = funded.fork()
double.objects.set(toHex(secondRef.objectId), { ...double.objects.get(toHex(escrowRef.objectId))!, ...secondRef })
double.supply.set(toHex(agreement.core.resourceId), { resourceId: agreement.core.resourceId, totalMinted: 200n, totalBurned: 0n, circulating: 200n })
const predicateLocked = new LedgerState(LOG_ID, 'escrow', genesisState({
  ...ledgerGenesis(agreement), objects: [...ledgerGenesis(agreement).objects!, lockedObject] }))
const preStates = { genesis, transferred, funded, double, predicateLocked }
type PreKind = keyof typeof preStates

// ---- Vectors ----------------------------------------------------------------------------------

interface Vector {
  id: string
  pre: PreKind
  intent: TransitionIntent
  time: bigint
  /** ML-DSA-65 (here: fixture) keys the transition carries. */
  keys?: Uint8Array[]
  agreements?: SignedBilateralAgreement[]
  programs?: Program[]
  /** Binding config fields other than the parity default (authority height 1, 120,000 fuel). */
  config?: Partial<Pick<LedgerProgramConfig, 'authorityHeight' | 'revokedPrincipals'>>
  expected: { code: string; stage?: number; effects?: string[] }
  /** The oracle's outcome for the same transition, when the Lean model has the vector. */
  lean?: LeanRow
}

function resign(intent: TransitionIntent, edit: (b: TransitionIntent['body']) => void): TransitionIntent {
  const body = structuredClone(intent.body)
  edit(body)
  return signIntent(body)
}
const spend = (redeemer: Parameters<typeof makeSpend>[1], payee: OwnershipGuard, opts?: Parameters<typeof makeSpend>[3]) =>
  makeSpend(escrowRef, redeemer, payee, opts)
/** GV-06's attempt: spend Alice's successor (version 1, 30 USD) to Bob at authority height `height`. */
const successorSpend = (height: bigint) => resign(transfer, b => {
  b.authorityHeight = height
  b.consumedInputs = [{ ...ALICE_REF, version: 1n }]
  b.proposedOutputs = [{ ...b.proposedOutputs[0]!, resources: [{ resourceId: b.proposedOutputs[0]!.resources[0]!.resourceId, fungibleAmount: 30n }] }]
})
const lockedSpend = (outputs: number) => signIntent({
  ...structuredClone(transfer.body), consumedInputs: [{ objectId: lockedObject.objectId, version: 0n }],
  proposedOutputs: Array.from({ length: outputs }, () => ({ identity: { kind: 'fresh' as const }, ownership: toBuyer,
    resources: [], datum: encodeLedgerCbor(nil), capability: null })),
  redeemersByTarget: [{ target: { kind: 'input', index: 0 }, redeemer: unitBytes, fuelLimit: 100n }],
  declaredBounds: { ...transfer.body.declaredBounds, maxFuel: 100n },
})
const ag = [agreement]
const ok = (effects: string[] = []) => ({ code: 'accepted', effects })
const refused = (code: string, stage: number) => ({ code, stage })
const gv13 = leanVector('GV-13').cases as { time: number; release: LeanRow; refund: LeanRow }[]

const VECTORS: Vector[] = [
  // Lean golden vectors and oracle escrow checks
  { id: 'GV-07 transfer', pre: 'genesis', intent: transfer, time: 200n, expected: ok(), lean: leanVector('GV-07') },
  { id: 'GV-08 duplicate consumption', pre: 'transferred', intent: transfer, time: 200n, expected: refused('object:already_consumed', 3), lean: leanVector('GV-08') },
  { id: 'GV-06 key withdrawn at authority height 2', pre: 'transferred', intent: successorSpend(2n), time: 300n, keys: [BOB_PK],
    config: { authorityHeight: '2' }, expected: refused('auth:unknown_principal', 2),
    lean: { accepted: false, code: leanVector('GV-06').second[0], fuel: 0 } },
  { id: 'GV-09 escrow Init', pre: 'genesis', intent: init, time: 200n, agreements: ag, expected: ok(), lean: leanVector('GV-09') },
  { id: 'GV-10 escrow Release', pre: 'funded', intent: spend(release, toSeller), time: 300n, agreements: ag,
    expected: ok(['escrow.released']), lean: leanVector('GV-10') },
  { id: 'GV-11 two escrows, one payout', pre: 'double', intent: spend(release, toSeller, { second: secondRef }), time: 300n, agreements: ag,
    expected: refused('escrow:restricted_shape_violation', 5), lean: leanVector('GV-11') },
  { id: 'GV-12 predicate-locked payout', pre: 'funded', intent: spend(release, lockedGuard), time: 300n, agreements: ag,
    expected: refused('escrow:encumbered_payout_rejected', 5), lean: leanVector('GV-12') },
  { id: 'GV-12 shared-escrow payout', pre: 'funded', intent: spend(release, SHARED_ESCROW), time: 300n, agreements: ag,
    expected: refused('escrow:encumbered_payout_rejected', 5), lean: escrowCheck('Release', '300', '500', 'shared') },
  { id: 'GV-12 immutable payout', pre: 'funded', intent: spend(release, { kind: 'immutable' }), time: 300n, agreements: ag,
    expected: refused('escrow:encumbered_payout_rejected', 5), lean: escrowCheck('Release', '300', '500', 'immutable') },
  ...gv13.flatMap(({ time, release: rel, refund }): Vector[] => [
    { id: `GV-13 Release at ${time}`, pre: 'funded', intent: spend(release, toSeller), time: BigInt(time), agreements: ag,
      expected: time < 500 ? ok(['escrow.released']) : refused('escrow:expired', 5), lean: rel },
    { id: `GV-13 Refund at ${time}`, pre: 'funded', intent: spend({ kind: 'Refund' }, toBuyer), time: BigInt(time), agreements: ag,
      expected: time >= 500 ? ok(['escrow.refunded']) : refused('escrow:refund_unauthorized_or_early', 5), lean: refund },
  ]),
  { id: 'Release signed by the seller', pre: 'funded', intent: spend(release, toSeller, { seller: true }), time: 300n, agreements: ag,
    expected: refused('escrow:release_unauthorized', 5), lean: escrowCheck('Release', '300', '500', 'seller') },
  { id: 'Refund signed by the seller before the deadline', pre: 'funded', intent: spend({ kind: 'Refund' }, toBuyer, { seller: true }),
    time: 300n, agreements: ag, expected: ok(['escrow.refunded']), lean: escrowCheck('Refund', '300', '500', 'seller') },

  // Kernel stages the Lean oracle has no vector for: TypeScript, wasm and both reducers only
  { id: 'stage 1: wrong domain', pre: 'genesis', intent: resign(transfer, b => { b.domainId = 'other' }), time: 200n,
    expected: refused('intent:wrong_domain', 1) },
  { id: 'stage 1: declared fuel at the binding limit', pre: 'genesis', intent: resign(transfer, b => { b.declaredBounds.maxFuel = 120000n }),
    time: 200n, expected: ok() },
  { id: 'stage 1: declared fuel over the binding limit', pre: 'genesis', intent: resign(transfer, b => { b.declaredBounds.maxFuel = 120001n }),
    time: 200n, expected: refused('bounds:exceeded', 1) },
  { id: 'stage 2: signature over another transition', pre: 'genesis',
    intent: { body: transfer.body, signatures: makeTransfer(true).signatures }, time: 200n, expected: refused('auth:invalid_signature', 2) },
  { id: 'stage 2: GV-06 successor spend with the key at authority height 2', pre: 'transferred', intent: successorSpend(2n), time: 300n,
    config: { authorityHeight: '2' }, expected: ok() },
  { id: 'stage 2: GV-06 successor spend by a revoked principal', pre: 'transferred', intent: successorSpend(2n), time: 300n,
    config: { authorityHeight: '2', revokedPrincipals: [toHex(ALICE)] }, expected: refused('auth:revoked', 2) },
  { id: 'stage 2: successor spend pinned to another authority height', pre: 'transferred', intent: successorSpend(2n), time: 300n,
    expected: refused('auth:authority_height_mismatch', 2) },
  { id: 'stage 2: successor spend without the signer\'s key', pre: 'transferred', intent: successorSpend(1n), time: 300n, keys: [BOB_PK],
    expected: refused('auth:unknown_principal', 2) },
  { id: 'stage 2: successor spend with the signer\'s key', pre: 'transferred', intent: successorSpend(1n), time: 300n, expected: ok() },
  { id: 'stage 2: Init with a forged seller signature', pre: 'genesis', intent: init, time: 200n,
    agreements: [{ ...agreement, sellerSig: fixtureSign(BOB_PK, fixed(3)) }], expected: refused('escrow:agreement_unverified', 2) },
  { id: 'stage 3: input version not live', pre: 'genesis', intent: resign(transfer, b => { b.consumedInputs = [{ ...ALICE_REF, version: 1n }] }),
    time: 200n, expected: refused('object:not_found', 3) },
  { id: 'stage 4: outputs exceed inputs', pre: 'genesis',
    intent: resign(transfer, b => { b.proposedOutputs[1]!.resources[0]!.fungibleAmount = 31n }), time: 200n,
    expected: refused('conservation:fungible_mismatch', 4) },
  { id: 'stage 5: predicate program carried by the transition', pre: 'predicateLocked', intent: lockedSpend(1), time: 200n,
    programs: [onePayout], expected: ok() },
  { id: 'stage 5: predicate program missing', pre: 'predicateLocked', intent: lockedSpend(1), time: 200n,
    expected: refused('predicate:missing_program', 5) },
  { id: 'stage 5: carried predicate rejects', pre: 'predicateLocked', intent: lockedSpend(2), time: 200n,
    programs: [onePayout], expected: refused('predicate:rejected(7)', 5) },
  { id: 'stage 5: Release out of fuel', pre: 'funded', time: 300n, agreements: ag,
    intent: resign(spend(release, toSeller), b => { b.redeemersByTarget[0]!.fuelLimit = 1n }),
    expected: refused('predicate:fuel_exhausted', 5) },
]

// ---- Engines ----------------------------------------------------------------------------------

const DEFAULT_KEYS = [ALICE_PK, BOB_PK]
const configFor = (v: Vector, predicates: LedgerProgramConfig['predicates']): LedgerProgramConfig => ({
  format: LEDGER_PROGRAM_FORMAT, crl: 'cas:sha256-' + CRL_INTERPRETER_SHA256, predicates, logId: toHex(LOG_ID), domainId: 'escrow',
  authorityHeight: '1', maxFuel: '120000', revokedPrincipals: [], revokedCaps: [], caps: [], ...v.config,
})
/** The kernel context the reducer builds for `v` (reducer.ts), with the oracle's fact ids 16, 17. */
function kernelContext(v: Vector, wasmInterpreter?: BatchContext['wasmInterpreter']): BatchContext {
  const pre = preStates[v.pre], config = configFor(v, 'reference')
  return batchContext({
    height: BigInt(pre.height + 1), factId: fixed(16 + pre.height), effectiveTimeMs: v.time,
    remainingStatementFuel: BigInt(config.maxFuel), agreements: v.agreements ?? [],
    authority: { authorityHeight: BigInt(config.authorityHeight),
      keys: new Map((v.keys ?? DEFAULT_KEYS).map(k => [toHex(principalId(k)), k])),
      revokedPrincipals: new Set(config.revokedPrincipals), revokedCaps: new Set(), caps: [] },
    programs: new Map((v.programs ?? []).map(p => [toHex(programRef(p)[1]), p])),
    ...(wasmInterpreter ? { wasmInterpreter } : {}),
  })
}
const payloadOf = (v: Vector) => transitionPayload({ intent: v.intent, keys: v.keys ?? DEFAULT_KEYS,
  agreements: v.agreements ?? [], programs: v.programs ?? [] })
const effectIdOf = (slot: string) => toHex(sha256(utf8(slot)))

interface Outcome { code: string; stage?: number; state?: LedgerStateJson; fuel?: bigint }
function kernelOutcome(v: Vector, wasmInterpreter?: BatchContext['wasmInterpreter']): Outcome {
  const r = executeTransition(preStates[v.pre], v.intent, kernelContext(v, wasmInterpreter))
  if (!r.ok) {
    expect(r.state, v.id + ': a refusal leaves the state').toBe(preStates[v.pre])
    return { code: r.code, stage: r.stage, fuel: r.fuelUsed }
  }
  // The reducer writes each effect intention under Chronolog's effect id for its slot
  for (const e of r.effects) r.state.intentions[effectIdOf(e.slot)] = { id: effectIdOf(e.slot), topic: e.topic, payload: e.payload }
  return { code: 'accepted', state: r.state.toJson(), fuel: r.fuelUsed }
}
function reducerOutcome(v: Vector, predicates: LedgerProgramConfig['predicates']): Outcome {
  const reducer = createLedgerReducer({ verifySignature: fixtureTextVerify, invokeJson: nodeInvokeJson })
  const pre = preStates[v.pre]
  const r = reducer.reduce(pre.toJson(), { intent: 'transition', payload: payloadOf(v), factId: toHex(fixed(16 + pre.height)),
    authorTimestampMs: Number(v.time) }, { config: configFor(v, predicates), effectId: effectIdOf })
  if (r.ok) return { code: 'accepted', state: r.state }
  return { code: r.code, stage: Number(/^stage (\d)$/.exec(r.detail ?? '')?.[1]) }
}
const intentionsOf = (s: LedgerStateJson) => Object.values(s.intentions).map(i => ({ topic: i.topic, payload: i.payload }))
const topicsOf = (s: LedgerStateJson | undefined) => s ? intentionsOf(s).map(i => i.topic) : []
/**
 * The ledger tables a replica must agree on whatever Chronolog's fact id and effect ids are:
 * consumed markers name the fact, and effect ids derive from the request identity.
 */
const replicaView = (s: LedgerStateJson) => ({
  height: s.height, objects: s.objects, consumed: Object.keys(s.consumed), definitions: s.definitions, supply: s.supply,
  consumedExports: s.consumedExports, requests: s.requests, receipts: s.receipts, intentions: intentionsOf(s),
})

// ---- The QuickJS sandbox on a page log --------------------------------------------------------

interface SandboxLedger { simulate(v: Vector): Promise<Outcome>; author(v: Vector): Promise<void> }
let bundle: Uint8Array
async function sandboxLedger(objects: readonly VersionedObject[]): Promise<SandboxLedger> {
  const peer = PeerSession
  const clock = { t: 100 }
  const owner = peer.createLogIdentity({ accountId: 'parity' })
  const { genesis: log, facts } = createLedgerLog({ creator: owner, createdAtMs: clock.t,
    settlement: { signers: { roles: ['owner'] }, slackMs: 1000, intervalMs: 0 } })
  const ledger = await LedgerSession.open({ genesis: log, identity: owner, now: () => clock.t,
    content: { program: bundle, interpreter: binary } })
  await ledger.session.ingestPeerFacts('authority', facts)
  // The oracle's log id and domain, though the page log's own id differs
  await ledger.bind({ ...ledgerGenesis(agreement), objects }, { config: ledger.config({ logId: toHex(LOG_ID), domainId: 'escrow',
    predicates: 'reference', maxFuel: '120000' }) })
  let n = 0
  return {
    async simulate(v) {
      clock.t = Number(v.time)
      const part = { topic: 'ledger', command: 'transition', input: payloadOf(v) }
      const sim = await ledger.session.simulateCommand({ domain: 'escrow', parts: [part], commandId: 'parity-' + n++,
        gasLimit: LEDGER_GAS_LIMIT, authorTimeMs: Number(v.time) } as never)
      const [o] = sim.outcomes
      if (o?.status === 'accepted') return { code: 'accepted', state: sim.topicStates.ledger as LedgerStateJson }
      const reason = o?.reason ?? String(o?.status)
      const match = /^(.*?): stage (\d)$/.exec(reason)
      return match ? { code: match[1]!, stage: Number(match[2]) } : { code: reason }
    },
    async author(v) {
      clock.t = Number(v.time)
      const r = await ledger.submit({ intent: v.intent, keys: v.keys ?? DEFAULT_KEYS, agreements: v.agreements ?? [] },
        { commandId: 'author-' + n++, authorTimeMs: Number(v.time) })
      expect(r.outcome, r.detail).toBe('accepted')
    },
  }
}

// ---- Tests ------------------------------------------------------------------------------------

describe('transition parity: Lean oracle, kernel (reference and wasm CRL), reducer (Node and QuickJS)', () => {
  it('runs the fixture signature double identically in the bundle module and the kernel verifier', async () => {
    const { verifyMLDSA65 } = await import(new URL('./fixture-crypto.mjs', import.meta.url).href) as
      { verifyMLDSA65(pk: string, message: string, sig: string): boolean }
    const digest = sha256(utf8('digest')), sig = fixtureSign(ALICE_PK, digest)
    for (const [pk, message, s, expected] of [
      [ALICE_PK, toHex(digest), sig, true], [BOB_PK, toHex(digest), sig, false],
      [ALICE_PK, toHex(sha256(utf8('other'))), sig, false], [ALICE_PK, toHex(digest).toUpperCase(), sig, false],
      [ALICE_PK, toHex(digest), Uint8Array.from(sig, (b, i) => i === 40 ? 1 : b), false],
    ] as const) {
      expect(verifyMLDSA65(toHex(pk), message, toHex(s))).toBe(expected)
      expect(fixtureTextVerify(pk, message, s)).toBe(expected)
    }
  })

  it('agrees with the Lean oracle on every vector it has, in outcome, effects and fuel', () => {
    for (const v of VECTORS.filter(x => x.lean)) {
      const lean = v.lean!, ts = kernelOutcome(v)
      expect({ id: v.id, code: ts.code }).toEqual({ id: v.id, code: lean.code })
      expect(lean.accepted, v.id).toBe(ts.code === 'accepted')
      if (lean.effects) expect(topicsOf(ts.state), v.id).toEqual(lean.effects)
      const escrow = v.intent.body.redeemersByTarget.length > 0 || v.intent.body.proposedOutputs.some(o => o.ownership.kind === 'sharedByPredicate')
      // DIVERGENCE (pre-existing; the deleted crl-ref kernel measured the same 1311 and 222): on escrow
      // transitions the oracle's statement fuel exceeds the kernel's (Init 1328 vs 1311, Release 224 vs
      // 222, Refund 173 vs 171), and on GV-11/GV-12, refused before any predicate runs in the kernel
      // (fuel 0), the oracle charges 69 and 89. Outcomes agree. Pinned so a change shows up here.
      if (!escrow) expect(ts.fuel, v.id).toBe(BigInt(lean.fuel))
    }
    const pinned = (id: string) => [kernelOutcome(VECTORS.find(v => v.id === id)!).fuel, BigInt(VECTORS.find(v => v.id === id)!.lean!.fuel)]
    expect(['GV-09 escrow Init', 'GV-10 escrow Release', 'GV-13 Refund at 500', 'GV-11 two escrows, one payout', 'GV-12 predicate-locked payout']
      .map(pinned)).toEqual([[1311n, 1328n], [222n, 224n], [171n, 173n], [0n, 69n], [0n, 89n]])
    // GV-07 and GV-08: the ledger tables over the topic state hash to the oracle's roots
    for (const [id, state] of [['GV-07', accepted(executeTransition(genesis, transfer, batchContext()))], ['GV-08', transferred]] as const) {
      const roots = ledgerTopicState(state)
      expect([toHex(roots[0]!), toHex(roots[1]!)], id).toEqual([leanVector(id).objectsRoot, leanVector(id).consumedRoot])
    }
  })

  it('decides every vector alike in the kernel with the reference and wasm CRL and in the Node reducer with either', () => {
    for (const v of VECTORS) {
      const reference = kernelOutcome(v)
      expect({ id: v.id, code: reference.code, stage: reference.stage }).toEqual({ id: v.id, code: v.expected.code, stage: v.expected.stage })
      if (v.expected.effects) expect(topicsOf(reference.state), v.id).toEqual(v.expected.effects)
      const viaWasm = kernelOutcome(v, wasm)
      expect(viaWasm, v.id + ' (kernel, wasm CRL)').toEqual(reference)
      for (const predicates of ['reference', 'wasm'] as const) {
        const { fuel: _fuel, ...expected } = reference
        expect(reducerOutcome(v, predicates), `${v.id} (Node reducer, ${predicates})`).toEqual(expected)
      }
    }
  })

  describe('the bundled reducer in Chronolog\'s QuickJS sandbox (predicates: reference)', () => {
    beforeAll(async () => {
      bundle = utf8(await bundleLedgerReducer({ cryptoModule: fileURLToPath(new URL('./fixture-crypto.mjs', import.meta.url)) }))
    }, 60_000)

    /** Simulate each vector on the page log and compare with the kernel on the same pre-state. */
    async function check(ledger: SandboxLedger, pre: PreKind, sameTables: boolean) {
      const run = VECTORS.filter(v => v.pre === pre && !v.config)
      expect(run.length).toBeGreaterThan(0)
      for (const v of run) {
        const got = await ledger.simulate(v), want = kernelOutcome(v)
        expect({ id: v.id, code: got.code, stage: got.stage }).toEqual({ id: v.id, code: want.code, stage: want.stage })
        if (v.lean) expect(got.code, v.id).toBe(v.lean.code)
        if (want.state && sameTables) expect(replicaView(got.state!), v.id).toEqual(replicaView(want.state))
        if (want.state) expect(intentionsOf(got.state!), v.id).toEqual(intentionsOf(want.state))
      }
      return run.length
    }

    it('from the oracle genesis, then after funding the escrow', async () => {
      const ledger = await sandboxLedger(ledgerGenesis(agreement).objects!)
      const genesisRuns = await check(ledger, 'genesis', true)
      await ledger.author(VECTORS.find(v => v.id === 'GV-09 escrow Init')!)
      const fundedRuns = await check(ledger, 'funded', true)
      expect(genesisRuns + fundedRuns).toBeGreaterThanOrEqual(20)
    }, 240_000)

    it('after the GV-07 transfer', async () => {
      const ledger = await sandboxLedger(ledgerGenesis(agreement).objects!)
      await ledger.author(VECTORS.find(v => v.id === 'GV-07 transfer')!)
      await check(ledger, 'transferred', true)
    }, 120_000)

    it('on two escrows and a predicate-locked object held at genesis', async () => {
      // The page log's genesis holds GV-11's objects directly (its tables differ from the kernel's pre-states)
      const second = { ...escrowOutput, ...secondRef }
      const ledger = await sandboxLedger([ledgerGenesis(agreement).objects![1]!, escrowOutput, second, lockedObject])
      await check(ledger, 'double', false)
      await check(ledger, 'predicateLocked', false)
    }, 120_000)
  })

  it('measures the escrow predicates\' wasm instructions against a page-log fact\'s 1,000,000 fuel', async () => {
    const kernel = PeerKernel
    const cas = new kernel.ContentAddressedStore({ store: new kernel.MemoryBytesStore() })
    const hash = await cas.put(binary, [], 'public')
    const sandbox = new kernel.WasmSandbox()
    const invocation = (id: string) => {
      const v = VECTORS.find(x => x.id === id)!, b = v.intent.body, r = b.redeemersByTarget[0]!, pre = preStates[v.pre]
      const view = predicateContext(b, kernelContext(v), txId(b), b.consumedInputs.map(ref => readObject(pre, ref, true)),
        materializeOutputs(b), [], [], r.target, escrow_v1, r.redeemer, true)
      return { view, redeemer: r.redeemer, limit: r.fuelLimit }
    }
    const measured: Record<string, number> = {}
    for (const [label, id] of [['Init', 'GV-09 escrow Init'], ['Release', 'GV-10 escrow Release'], ['Refund', 'GV-13 Refund at 500']]) {
      const c = invocation(id!)
      const fuel = new kernel.FuelMeter(1e9)
      const out = sandbox.invokeJson(hash, 'eval_crl_json', toHex(encodeCrlRequest(escrow_v1, c.view, c.redeemer, c.limit)), {
        cas, readPartition: 'any', writePartition: 'public', readOnly: false, maxMemoryBytes: 256 << 20, fuel,
        onMissingCas: (h: string) => { throw new Error('missing CAS ' + h) },
      })
      // The metered call answers what the reference evaluator answers
      expect(toHex(fromHex(out as string))).toBe(nodeInvokeJson('', 'eval_crl_json', toHex(encodeCrlRequest(escrow_v1, c.view, c.redeemer, c.limit))))
      expect(evalProgram(escrow_v1, c.view, c.redeemer, c.limit).ok, label).toBe(true)
      measured[label!] = fuel.usage().wasmOps
    }
    console.info('escrow predicate wasm instructions (page-log fact cap 1,000,000):', JSON.stringify(measured))
    // Deterministic under the pinned interpreter: every call exceeds the per-fact cap, so a page-log
    // binding runs `predicates: 'reference'` (reducer.ts TODO(upstream: a page-log fact fuel budget that admits a CRL wasm call)).
    expect(measured).toEqual({ Init: 2_456_320, Release: 2_383_994, Refund: 2_369_414 })
    for (const n of Object.values(measured)) expect(n).toBeGreaterThan(1_000_000)
  })
})
