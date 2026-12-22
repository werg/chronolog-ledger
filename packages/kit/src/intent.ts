import {
  compareBytes, equalBytes, freshObjectId, importIdOf, principalId, sigPayload, signMLDSA65Sync, statementDigest, txId,
  type Capability, type CapabilityUse, type IntentBody, type ObjectImport, type ObjectRef, type OwnershipGuard, type PredicateTarget, type ResourceDescriptor,
  type ResourceEntry, type SignedStatement, type StatementCore, type TransitionIntent, type Withdrawal,
} from '@chronolog-ledger/core'
import { encodeProgram, type Program } from '@chronolog-ledger/crl-ref'

/** The ledger an intent is for, and the authority cut it names. */
export interface LedgerRef { logId: Uint8Array; domainId: string; authorityCutMs: bigint }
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
}
export interface Delta { entry: ResourceEntry; direction: 'mint' | 'burn'; capability: ObjectRef | null; redeemer?: Uint8Array; fuel?: bigint }
export type NamedUse =
  | { capability: ObjectRef; spend: ObjectRef; resourceId: Uint8Array }
  | { capability: ObjectRef; act: ObjectRef; amount: bigint }
  /** Take `resourceId` out of `withdraw`'s account. */
  | { capability: ObjectRef; withdraw: Uint8Array; resourceId: Uint8Array }
export interface IntentPlan {
  signers: readonly Uint8Array[]
  inputs?: readonly Guarded[]
  withdrawals?: readonly Withdrawal[]
  refs?: readonly ObjectRef[]
  statements?: readonly SignedStatement[]
  /** Objects of other ledgers to act on; each can be used once. */
  imports?: readonly ObjectImport[]
  uses?: readonly NamedUse[]
  /** Capabilities to revoke, with everything delegated under them. */
  revoke?: readonly ObjectRef[]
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
  const outputs = plan.outputs ?? [], deltas = plan.deltas ?? []
  const redeemersByTarget: IntentBody['redeemersByTarget'] = []
  const redeem = (kind: PredicateTarget['kind'], index: number, x: { redeemer?: Uint8Array; fuel?: bigint }) => {
    if (x.redeemer) redeemersByTarget.push({ target: { kind, index }, redeemer: x.redeemer, fuelLimit: x.fuel ?? DEFAULT_PREDICATE_FUEL })
  }
  inputs.forEach((x, i) => redeem('input', i, x))
  outputs.forEach((x, i) => redeem('output', i, x))
  deltas.forEach((x, i) => redeem('resourceDelta', i, x))
  return {
    ...ledger, requiredSigners: [...plan.signers].sort(compareBytes), consumedInputs: inputs.map(x => ref(x.object)), withdrawals,
    readOnlyRefs: [...(plan.refs ?? []).map(r => ({ kind: 'object' as const, objectRef: ref(r) })),
      ...(plan.statements ?? []).map(s => ({ kind: 'statement' as const, digest: statementDigest(s.core) })),
      ...(plan.imports ?? []).map(x => ({ kind: 'import' as const, importId: importIdOf(x) }))],
    capabilityUses: (plan.uses ?? []).map((u): CapabilityUse => ({ capRef: ref(u.capability), use: 'spend' in u
      ? { kind: 'spend', inputIndex: inputIndex(u.spend), resourceId: u.resourceId }
      : 'withdraw' in u ? { kind: 'withdraw',
        withdrawalIndex: withdrawals.findIndex(w => equalBytes(w.principalId, u.withdraw) && equalBytes(w.resourceId, u.resourceId)) }
      : { kind: 'act', target: { kind: 'input', index: inputIndex(u.act) }, amount: u.amount } })),
    revocations: (plan.revoke ?? []).map(r => r.objectId).sort(compareBytes),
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
/** A signed transition ready to submit: the intent, its statements and every key a replica needs to check them. */
export function signTransition(ledger: LedgerRef, plan: IntentPlan, signers: readonly Signer[], others: readonly Principal[] = []) {
  const intent = signIntent(buildIntent(ledger, plan), signers), statements = plan.statements ?? []
  const need = [...intent.body.requiredSigners, ...statements.flatMap(s => s.core.signers)].filter((x, i, all) => all.findIndex(y => equalBytes(x, y)) === i)
  const keys = need.map(who => {
    const p = [...signers, ...others].find(x => equalBytes(x.principalId, who))
    if (!p) throw new TypeError('intent: missing key')
    return p.publicKey
  })
  return { intent, keys, statements, imports: plan.imports ?? [] }
}
export function signStatement(ledger: LedgerRef, typeId: Uint8Array, payload: Uint8Array, signers: readonly Signer[]): SignedStatement {
  const core: StatementCore = { ...ledger, typeId, payload, signers: signers.map(s => s.principalId).sort(compareBytes) }
  const digest = statementDigest(core)
  return { core, signatures: core.signers.map(who => signerFor(signers, who).sign(digest)) }
}
