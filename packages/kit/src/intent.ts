import {
  compareBytes, encodeEvidence, encodeFinding, encodePayload, encodeTransaction, equalBytes, FINDING, freshObjectId, heldRef, importIdOf, objectPrincipal, onceUntil, principalId, sigPayload, signMLDSA65Sync, statementDigest, toHex, txId,
  type Capability, type CapabilityUse, type CapRef, type Evidence, type Finding, type IntentBody, type Laying, type LedgerImport, type ObjectRef, type Once, type OwnershipGuard, type PredicateTarget, type ResourceDescriptor,
  type ResourceEntry, type RowSource, type RowWant, type SignedStatement, type StatementCore, type TransitionIntent, type VersionedObject, type Withdrawal,
} from '@chronolog-ledger/core'
import { encodeProgram, type Program } from '@chronolog-ledger/crl-ref'

export interface LedgerId { logId: Uint8Array; domainId: string }
/** The ledger an intent is for, and the authority cut it names. */
export interface LedgerRef extends LedgerId { authorityCutMs: bigint }
/** With the most fuel one transition of it may count (`WalletLedger.bound`), by the binding in force. */
export interface LedgerTerms extends LedgerRef { maxFuel: bigint }
/** What a predicate is given to judge one thing by. */
export interface Judged { redeemer?: Uint8Array; fuel?: bigint }
/** An object as far as a plan has to know it: whose it is tells where it lies. */
export type Held = Pick<VersionedObject, 'objectId' | 'version' | 'ownership'>
/** An object with a capability: what is left of that lies with whoever gave the first of its line. */
export type Cap = Pick<VersionedObject, 'objectId' | 'version' | 'capability'>
export interface Guarded { object: Held; redeemer?: Uint8Array; fuel?: bigint }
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
export interface Delta { entry: ResourceEntry; direction: 'mint' | 'burn'; capability: Cap | null; redeemer?: Uint8Array; fuel?: bigint }
/** The withdrawal of `resourceId` from the account of `withdraw`. */
export interface From { withdraw: Uint8Array; resourceId: Uint8Array }
/** A withdrawal; one from the account of a guarded object needs a redeemer, and the object as an input or a ref. */
export interface Drawn extends Withdrawal { redeemer?: Uint8Array; fuel?: bigint }
/** An import and whose predicate acts on it: a consumed object's, that of the object whose account pays, or that of a mint's or burn's resource (by its place in `deltas`). */
export interface Imported { from: LedgerImport; to: ObjectRef | From | { delta: number } }
/** A finding and what convinces a ledger of it. */
export interface Shown { finding: Finding; evidence: Evidence }
export type NamedUse =
  | { capability: Cap; spend: ObjectRef; resourceId: Uint8Array }
  /** Act on an object that is consumed, or on a withdrawal from its account. */
  | { capability: Cap; act: ObjectRef | From; amount: bigint }
  /** Take `resourceId` out of `withdraw`'s account. */
  | { capability: Cap; withdraw: Uint8Array; resourceId: Uint8Array }
/** What somebody has free of an asset, or a row that was laid. */
export type RowFrom = { owner: Uint8Array; resourceId: Uint8Array } | { rowId: Uint8Array }
/** So much of it goes to somebody (`RowTake`). By default on the word of whoever is named in `from` or signs alone. */
export interface Taking { from: RowFrom; amount: bigint; to: Uint8Array; by?: Uint8Array; laid?: Laying | null }
export interface IntentPlan {
  signers: readonly Uint8Array[]
  takes?: readonly Taking[]
  wants?: readonly RowWant[]
  inputs?: readonly Guarded[]
  withdrawals?: readonly Drawn[]
  refs?: readonly Held[]
  statements?: readonly SignedStatement[]
  /** What the ledger is to find itself, with what shows it (Spec 07). */
  findings?: readonly Shown[]
  /** What other ledgers' states show; whoever acts on one can do so once. */
  imports?: readonly Imported[]
  uses?: readonly NamedUse[]
  /** Capabilities to revoke, with everything delegated under them; one that a guarded object granted needs a redeemer, and that object. */
  revoke?: readonly (Cap & Judged)[]
  programs?: readonly Program[]
  definitions?: readonly ResourceDescriptor[]
  outputs?: readonly NewOutput[]
  deltas?: readonly Delta[]
  /**
   * The programs of the assets minted or burned, by hash (`policyOf`). They decide here, and stand nowhere else in the plan.
   */
  guards?: readonly Uint8Array[]
  /**
   * What this carries out at most once, and until when it can be tried (`onceId`). The wallet makes one up for a plan that has none. Its mark lies with
   * `at`: an account that signs, or that of a contract that decides here. By default the first signer, and for what is done in a contract's name
   * (`OnBehalf`) the contract, so that whoever carries it out does the same thing.
   */
  once?: { id?: Uint8Array; at?: Uint8Array }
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

const capRef = ({ objectId, version, capability }: Cap): CapRef => {
  if (!capability) throw new TypeError('intent: no capability')
  return { giver: capability.giver, objectId, version }
}
function onceOf(plan: IntentPlan): Once {
  const at = plan.once?.at ?? plan.signers[0]
  if (!plan.once?.id || !at) throw new TypeError('intent: nothing says what it carries out once')
  return { at, id: plan.once.id }
}
/** The programs that decide over what is there already: of what is consumed, and of what is read while something is done in its name. */
function guardsOf(plan: IntentPlan): Uint8Array[] {
  const names = new Set([...(plan.withdrawals ?? []).map(w => w.principalId), ...(plan.outputs ?? []).flatMap(o => o.capability ? [o.capability.giver] : []),
    ...(plan.revoke ?? []).flatMap(c => c.capability ? [c.capability.giver] : [])].map(toHex))
  // Anybody up the line can revoke, and only the ledger knows who that is
  const revokes = (plan.revoke ?? []).some(c => c.redeemer)
  const asked = [...(plan.inputs ?? []).map(x => x.object), ...(plan.refs ?? []).filter(o => revokes || names.has(toHex(objectPrincipal(o.objectId))))]
  const all = [...asked.flatMap(o => 'predicateRef' in o.ownership ? [o.ownership.predicateRef[1]] : []), ...(plan.guards ?? [])]
  return all.sort(compareBytes).filter((x, i) => !i || !equalBytes(x, all[i - 1]!))
}

/**
 * The canonical intent of a plan: inputs and signers sorted, objects named by index, a redeemer in
 * its place for every predicate the kernel will require. The kernel decides; this only arranges.
 */
export function buildIntent(ledger: LedgerRef, plan: IntentPlan): IntentBody {
  const once = onceOf(plan), until = onceUntil(once.id)
  const inputs = [...(plan.inputs ?? [])].sort((a, b) => compareBytes(a.object.objectId, b.object.objectId))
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
  const takes = plan.takes ?? [], source = ({ from }: Taking): RowSource => 'rowId' in from ? { kind: 'row', rowId: from.rowId } : { kind: 'balance', ...from }
  const nameOf = (r: RowSource) => r.kind === 'row' ? toHex(r.rowId) : toHex(r.owner) + toHex(r.resourceId)
  const rows = [...new Map(takes.map(source).map(r => [nameOf(r), r])).values()], names = rows.map(nameOf)
  const word = ({ from, by }: Taking) => {
    const who = by ?? ('owner' in from ? from.owner : plan.signers.length === 1 ? plan.signers[0] : undefined)
    if (!who) throw new TypeError('intent: nobody says who takes')
    return who
  }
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
    once, logId: ledger.logId, domainId: ledger.domainId, authorityCutMs: ledger.authorityCutMs, requiredSigners: [...plan.signers].sort(compareBytes),
    rows, takes: takes.map(t => ({ row: names.indexOf(nameOf(source(t))), amount: t.amount, by: word(t), to: t.to, laid: t.laid ?? null })), wants: [...(plan.wants ?? [])],
    consumedInputs: inputs.map(x => heldRef(x.object)), guards: guardsOf(plan),
    withdrawals: withdrawals.map(({ principalId, resourceId, amount }) => ({ principalId, resourceId, amount })),
    readOnlyRefs: [...(plan.refs ?? []).map(r => ({ kind: 'object' as const, objectRef: heldRef(r) })),
      ...allStatements(ledger, plan).map(s => ({ kind: 'statement' as const, digest: statementDigest(s.core) })),
      ...(plan.imports ?? []).map(x => ({ kind: 'import' as const, importId: importIdOf(x.from), target: target(x.to) }))],
    capabilityUses: (plan.uses ?? []).map((u): CapabilityUse => ({ capRef: capRef(u.capability), use: 'spend' in u
      ? { kind: 'spend', inputIndex: inputIndex(u.spend), resourceId: u.resourceId }
      : 'withdraw' in u ? { kind: 'withdraw', withdrawalIndex: withdrawalIndex(u) }
      : { kind: 'act', target: target(u.act), amount: u.amount } })),
    revocations: revoke.map(r => { const { objectId, giver } = capRef(r); return { id: objectId, giver } }),
    programs: (plan.programs ?? []).map(encodeProgram), definitions: [...(plan.definitions ?? [])],
    proposedOutputs: outputs.map(o => ({
      identity: o.successorOf ? { kind: 'successor', inputIndex: inputIndex(o.successorOf) } : { kind: o.toAccount ? 'account' : 'fresh' },
      ownership: o.ownership, resources: [...(o.resources ?? [])].sort((a, b) => compareBytes(a.resourceId, b.resourceId)),
      datum: o.datum ?? NO_DATUM, capability: o.capability ?? null, allocatedTo: o.allocatedTo ? inputIndex(o.allocatedTo) : null })),
    resourceDeltas: deltas.map(d => ({ entry: d.entry, direction: d.direction, authorizingCapRef: d.capability && capRef(d.capability) })),
    redeemersByTarget,
    declaredBounds: { maxFuel: redeemersByTarget.reduce((n, r) => n + r.fuelLimit, 0n), maxOutputs: outputs.length, maxDatumBytes: 4096,
      validFromMs: plan.validFromMs ?? null, validUntilMs: plan.validUntilMs ?? (until === null ? null : BigInt(until) * 60_000n) },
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
export function freshOutput(body: IntentBody, index: number): Held & Cap {
  const { ownership, capability } = body.proposedOutputs[index]!
  return { objectId: freshObjectId(txId(body), index), version: 0n, ownership, capability }
}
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
/** Their keys, among those of `people`. */
export const keysOf = (body: IntentBody, statements: readonly SignedStatement[], people: readonly Principal[]): Uint8Array[] => signersOf(body, statements).map(who => {
  const p = people.find(x => equalBytes(x.principalId, who))
  if (!p) throw new TypeError('intent: missing key')
  return p.publicKey
})
/** A signed transition ready to submit: the intent, its statements and every key a replica needs to check them. */
export function signTransition(ledger: LedgerTerms, plan: IntentPlan, signers: readonly Signer[], others: readonly Principal[] = []) {
  const body = buildIntent(ledger, plan), carried = carriedBy(ledger, plan)
  return { intent: signIntent(body, signers), keys: keysOf(body, carried.statements, [...signers, ...others]), ...carried }
}
/** The bytes of the fact that a plan makes, with room for everybody's signature: what is still missing then is as long as this. */
export function unsignedPayload(ledger: LedgerRef, plan: IntentPlan, body: IntentBody): Uint8Array {
  const { evidence, ...carried } = carriedBy(ledger, plan), intent = { body, signatures: body.requiredSigners.map(() => new Uint8Array(3309)) }
  return encodePayload(encodeTransaction({ intent, keys: signersOf(body, carried.statements).map(() => new Uint8Array(1952)), ...carried }), evidence)
}
export function signStatement(ledger: LedgerRef, typeId: Uint8Array, payload: Uint8Array, signers: readonly Signer[]): SignedStatement {
  const core: StatementCore = { logId: ledger.logId, domainId: ledger.domainId, authorityCutMs: ledger.authorityCutMs, typeId, payload, signers: signers.map(s => s.principalId).sort(compareBytes) }
  const digest = statementDigest(core)
  return { core, signatures: core.signers.map(who => signerFor(signers, who).sign(digest)) }
}
