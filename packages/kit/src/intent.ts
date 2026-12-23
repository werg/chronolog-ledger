import {
  compareBytes, encodeEvidence, encodeFinding, equalBytes, FINDING, freshObjectId, importIdOf, principalId, sigPayload, signMLDSA65Sync, statementDigest, txId,
  type Capability, type CapabilityUse, type Evidence, type Finding, type IntentBody, type LedgerImport, type ObjectRef, type OwnershipGuard, type PredicateTarget, type ResourceDescriptor,
  type ResourceEntry, type SignedStatement, type StatementCore, type TransitionIntent, type Withdrawal,
} from '@chronolog-ledger/core'
import { encodeProgram, type Program } from '@chronolog-ledger/crl-ref'
import { bytesBrought, workBound } from '@chronolog-ledger/ledger-program/work'

export interface LedgerId { logId: Uint8Array; domainId: string }
/** The ledger an intent is for, and the authority cut it names. */
export interface LedgerRef extends LedgerId { authorityCutMs: bigint }
/** With the most fuel one transition of it may count (`workBound`), by the binding in force. */
export interface LedgerTerms extends LedgerRef { maxFuel: bigint }
/** What a predicate is given to judge one thing by. */
export interface Judged { redeemer?: Uint8Array; fuel?: bigint }
export interface Guarded { object: ObjectRef; redeemer?: Uint8Array; fuel?: bigint }
export interface NewOutput {
  ownership: OwnershipGuard
  resources?: ResourceEntry[]
  datum?: Uint8Array
  capability?: Capability | null
  /** The consumed object this output continues; a fresh object otherwise. */
  successorOf?: ObjectRef
  /** Pay into the owner's accounts instead of making an object. */
  toAccount?: boolean
  /** The guarded input this output settles. */
  allocatedTo?: ObjectRef
  /** For an output whose predicate runs when it is created. */
  redeemer?: Uint8Array
  fuel?: bigint
  /** For a capability granted in the name of a guarded object (its `accountOf`), which the plan reads or consumes. */
  grant?: Judged
}
export interface Delta { entry: ResourceEntry; direction: 'mint' | 'burn'; capability: ObjectRef | null; redeemer?: Uint8Array; fuel?: bigint }
/** The withdrawal of `resourceId` from the account of `withdraw`. */
export interface From { withdraw: Uint8Array; resourceId: Uint8Array }
/** A withdrawal; one from the account of a guarded object needs a redeemer, and the object as an input or a ref. */
export interface Drawn extends Withdrawal { redeemer?: Uint8Array; fuel?: bigint }
/** An import and whose predicate acts on it: a consumed object's, that of the object whose account pays, or that of a mint's or burn's resource (by its place in `deltas`). */
export interface Imported { from: LedgerImport; to: ObjectRef | From | { delta: number } }
/** A finding and what convinces a ledger of it. */
export interface Shown { finding: Finding; evidence: Evidence }
export type NamedUse =
  | { capability: ObjectRef; spend: ObjectRef; resourceId: Uint8Array }
  /** Act on an object that is consumed, or on a withdrawal from its account. */
  | { capability: ObjectRef; act: ObjectRef | From; amount: bigint }
  /** Take `resourceId` out of `withdraw`'s account. */
  | { capability: ObjectRef; withdraw: Uint8Array; resourceId: Uint8Array }
export interface IntentPlan {
  signers: readonly Uint8Array[]
  inputs?: readonly Guarded[]
  withdrawals?: readonly Drawn[]
  refs?: readonly ObjectRef[]
  statements?: readonly SignedStatement[]
  /** What the ledger is to find itself, with what shows it (Spec 07). */
  findings?: readonly Shown[]
  /** What other ledgers' states show; whoever acts on one can do so once. */
  imports?: readonly Imported[]
  uses?: readonly NamedUse[]
  /** Capabilities to revoke, with everything delegated under them; one that a guarded object granted needs a redeemer, and that object. */
  revoke?: readonly (ObjectRef & Judged)[]
  programs?: readonly Program[]
  definitions?: readonly ResourceDescriptor[]
  outputs?: readonly NewOutput[]
  deltas?: readonly Delta[]
  commandId?: Uint8Array | null
  validFromMs?: bigint | null
  validUntilMs?: bigint | null
}
/** CBOR null: the datum of an object that has none. */
export const NO_DATUM = Uint8Array.of(0xf6)
export const DEFAULT_PREDICATE_FUEL = 200_000n

/** The statements of a plan: those people signed, then its findings, which nobody signs. */
const allStatements = (ledger: LedgerRef, plan: IntentPlan): readonly SignedStatement[] => [...(plan.statements ?? []),
  ...(plan.findings ?? []).map(({ finding }) => ({ core: { ...ledger, typeId: FINDING, signers: [], payload: encodeFinding(finding) }, signatures: [] }))]
/** What a transition made of `plan` brings with it, besides keys. */
export const carriedBy = (ledger: LedgerRef, plan: IntentPlan) => ({ statements: allStatements(ledger, plan), imports: (plan.imports ?? []).map(x => x.from),
  evidence: (plan.findings ?? []).map(x => encodeEvidence(x.evidence)) })

/**
 * The canonical intent of a plan: inputs and signers sorted, objects named by index, a redeemer in
 * its place for every predicate the kernel will require. The kernel decides; this only arranges.
 */
export function buildIntent(ledger: LedgerRef, plan: IntentPlan): IntentBody {
  const inputs = [...(plan.inputs ?? [])].sort((a, b) => compareBytes(a.object.objectId, b.object.objectId))
  const ref = (o: ObjectRef): ObjectRef => ({ objectId: o.objectId, version: o.version })
  const inputIndex = (o: ObjectRef) => {
    const i = inputs.findIndex(x => equalBytes(x.object.objectId, o.objectId))
    if (i < 0) throw new TypeError('intent: not an input')
    return i
  }
  const withdrawals = [...(plan.withdrawals ?? [])].sort((a, b) => compareBytes(a.principalId, b.principalId) || compareBytes(a.resourceId, b.resourceId))
  const withdrawalIndex = (f: From) => {
    const i = withdrawals.findIndex(w => equalBytes(w.principalId, f.withdraw) && equalBytes(w.resourceId, f.resourceId))
    if (i < 0) throw new TypeError('intent: not withdrawn from')
    return i
  }
  const target = (x: Imported['to']): PredicateTarget => 'delta' in x ? { kind: 'resourceDelta', index: x.delta }
    : 'withdraw' in x ? { kind: 'withdrawal', index: withdrawalIndex(x) } : { kind: 'input', index: inputIndex(x) }
  const outputs = plan.outputs ?? [], deltas = plan.deltas ?? []
  const redeemersByTarget: IntentBody['redeemersByTarget'] = []
  const redeem = (kind: PredicateTarget['kind'], index: number, x: Judged) => {
    if (x.redeemer) redeemersByTarget.push({ target: { kind, index }, redeemer: x.redeemer, fuelLimit: x.fuel ?? DEFAULT_PREDICATE_FUEL })
  }
  inputs.forEach((x, i) => redeem('input', i, x))
  outputs.forEach((x, i) => redeem('output', i, x))
  deltas.forEach((x, i) => redeem('resourceDelta', i, x))
  withdrawals.forEach((x, i) => redeem('withdrawal', i, x))
  outputs.forEach((x, i) => redeem('grant', i, x.grant ?? {}))
  const revoke = [...(plan.revoke ?? [])].sort((a, b) => compareBytes(a.objectId, b.objectId))
  revoke.forEach((x, i) => redeem('revocation', i, x))
  return {
    logId: ledger.logId, domainId: ledger.domainId, authorityCutMs: ledger.authorityCutMs, requiredSigners: [...plan.signers].sort(compareBytes), consumedInputs: inputs.map(x => ref(x.object)),
    withdrawals: withdrawals.map(({ principalId, resourceId, amount }) => ({ principalId, resourceId, amount })),
    readOnlyRefs: [...(plan.refs ?? []).map(r => ({ kind: 'object' as const, objectRef: ref(r) })),
      ...allStatements(ledger, plan).map(s => ({ kind: 'statement' as const, digest: statementDigest(s.core) })),
      ...(plan.imports ?? []).map(x => ({ kind: 'import' as const, importId: importIdOf(x.from), target: target(x.to) }))],
    capabilityUses: (plan.uses ?? []).map((u): CapabilityUse => ({ capRef: ref(u.capability), use: 'spend' in u
      ? { kind: 'spend', inputIndex: inputIndex(u.spend), resourceId: u.resourceId }
      : 'withdraw' in u ? { kind: 'withdraw', withdrawalIndex: withdrawalIndex(u) }
      : { kind: 'act', target: target(u.act), amount: u.amount } })),
    revocations: revoke.map(r => r.objectId),
    programs: (plan.programs ?? []).map(encodeProgram), definitions: [...(plan.definitions ?? [])],
    proposedOutputs: outputs.map(o => ({
      identity: o.successorOf ? { kind: 'successor', inputIndex: inputIndex(o.successorOf) } : { kind: o.toAccount ? 'account' : 'fresh' },
      ownership: o.ownership, resources: [...(o.resources ?? [])].sort((a, b) => compareBytes(a.resourceId, b.resourceId)),
      datum: o.datum ?? NO_DATUM, capability: o.capability ?? null, allocatedTo: o.allocatedTo ? inputIndex(o.allocatedTo) : null })),
    resourceDeltas: deltas.map(d => ({ entry: d.entry, direction: d.direction, authorizingCapRef: d.capability && ref(d.capability) })),
    redeemersByTarget,
    declaredBounds: { maxFuel: redeemersByTarget.reduce((n, r) => n + r.fuelLimit, 0n), maxOutputs: outputs.length, maxDatumBytes: 4096,
      validFromMs: plan.validFromMs ?? null, validUntilMs: plan.validUntilMs ?? null },
    commandId: plan.commandId ?? null,
  }
}

/** Who signs, by the key their principal id is the hash of. */
export interface Principal { principalId: Uint8Array; publicKey: Uint8Array }
/** Signs a 32-byte digest for one principal. */
export interface Signer extends Principal { sign(digest: Uint8Array): Uint8Array }
/** The signer of an ML-DSA-65 key pair, such as a page-log identity: one key signs facts and intents. */
export const keySigner = (key: { publicKey: Uint8Array; signingSeed: Uint8Array }): Signer => ({ publicKey: key.publicKey,
  principalId: principalId(key.publicKey), sign: digest => signMLDSA65Sync(key.signingSeed, digest) })
/** The object a transition creates as its output `index`, when that output is a fresh one. */
export const freshOutput = (body: IntentBody, index: number): ObjectRef => ({ objectId: freshObjectId(txId(body), index), version: 0n })
const signerFor = (signers: readonly Signer[], who: Uint8Array) => {
  const s = signers.find(x => equalBytes(x.principalId, who))
  if (!s) throw new TypeError('intent: missing signer')
  return s
}
export function signIntent(body: IntentBody, signers: readonly Signer[]): TransitionIntent {
  const payload = sigPayload(body.logId, body.domainId, txId(body))
  return { body, signatures: body.requiredSigners.map(who => signerFor(signers, who).sign(payload)) }
}
/** Everybody whose key a transition brings: who signs it, and who signed its statements. */
const signersOf = (body: IntentBody, statements: readonly SignedStatement[]) =>
  [...body.requiredSigners, ...statements.flatMap(s => s.core.signers)].filter((x, i, all) => all.findIndex(y => equalBytes(x, y)) === i)
/** One that counts more than the ledger allows is an error here, before anybody is asked to sign it. */
export function requireWork(ledger: LedgerTerms, plan: IntentPlan, body: IntentBody): void {
  // Signatures and keys count by their size, which is always the same
  const carried = carriedBy(ledger, plan), signed = { body, signatures: body.requiredSigners.map(() => new Uint8Array(3309)) }
  const work = workBound(body, bytesBrought({ intent: signed, keys: signersOf(body, carried.statements).map(() => new Uint8Array(1952)), ...carried }), carried.evidence)
  if (work > ledger.maxFuel) throw new RangeError(`LEDGER_WORK_TOO_LARGE:${work}>${ledger.maxFuel}`)
}
/** A signed transition ready to submit: the intent, its statements and every key a replica needs to check them. */
export function signTransition(ledger: LedgerTerms, plan: IntentPlan, signers: readonly Signer[], others: readonly Principal[] = []) {
  const body = buildIntent(ledger, plan), carried = carriedBy(ledger, plan)
  requireWork(ledger, plan, body)
  const intent = signIntent(body, signers), keys = signersOf(body, carried.statements).map(who => {
    const p = [...signers, ...others].find(x => equalBytes(x.principalId, who))
    if (!p) throw new TypeError('intent: missing key')
    return p.publicKey
  })
  return { intent, keys, ...carried }
}
export function signStatement(ledger: LedgerRef, typeId: Uint8Array, payload: Uint8Array, signers: readonly Signer[]): SignedStatement {
  const core: StatementCore = { logId: ledger.logId, domainId: ledger.domainId, authorityCutMs: ledger.authorityCutMs, typeId, payload, signers: signers.map(s => s.principalId).sort(compareBytes) }
  const digest = statementDigest(core)
  return { core, signatures: core.signers.map(who => signerFor(signers, who).sign(digest)) }
}
