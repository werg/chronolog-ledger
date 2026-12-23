import {
  assetPrincipal, compareBytes, encodeEvidence, encodeFinding, encodePayload, encodeTransaction, equalBytes, FINDING, freshObjectId, heldRef, importIdOf, objectPrincipal, onceUntil, principalId, sigPayload, signMLDSA65Sync, statementDigest, toHex, txId,
  type Capability, type CapabilityUse, type CapRef, type Evidence, type Finding, type Goes, type IntentBody, type Laying, type LedgerImport, type ObjectRef, type Once, type Ownership, type PredicateTarget, type Redeemer, type ResourceDescriptor,
  type RowSource, type RowWant, type SignedStatement, type StatementCore, type SupplyOf, type TransitionIntent, type VersionedObject,
} from '@chronolog-ledger/core'
import { encodeProgram, type Program } from '@chronolog-ledger/crl-ref'

export interface LedgerId { logId: Uint8Array; domainId: string }
/** The ledger an intent is for, and the authority cut it names. */
export interface LedgerRef extends LedgerId { authorityCutMs: bigint }
export interface LedgerTerms extends LedgerRef {
  /** The most fuel one transition of it may count (`WalletLedger.bound`), by the binding in force. */
  maxFuel: bigint
  /**
   * The principal who signs the entries of this device, where that signature counts for what an entry holds. Left out
   * where it does not: the entry goes in for somebody else, or the ledger's steps are checked by others (Spec 11 §2).
   */
  author?: Uint8Array | null
}
/** What a predicate is given to judge one thing by. */
export interface Judged { redeemer?: Uint8Array; fuel?: bigint }
/** An object as far as a plan has to know it: whose it is tells where it lies. */
export type Held = Pick<VersionedObject, 'objectId' | 'version' | 'ownership'>
/** An object with a capability: what is left of that lies with whoever gave the first of its line. */
export type Cap = Pick<VersionedObject, 'objectId' | 'version' | 'capability'>
export interface Guarded { object: Held; redeemer?: Uint8Array; fuel?: bigint }
export interface NewOutput {
  ownership: Ownership
  datum?: Uint8Array
  capability?: Capability | null
  /** The consumed object this output continues; a fresh object otherwise. */
  successorOf?: ObjectRef
  /** For the program that is to have it. */
  redeemer?: Uint8Array
  fuel?: bigint
  /** For a capability granted in the name of a guarded object (its `accountOf`), which the plan reads or consumes. */
  grant?: Judged
}
/** What there is of an asset, or of one unit of a collection. */
export interface Supplied { supply: Uint8Array; unit?: Uint8Array }
/** What somebody has free of an asset, a row that was laid, or what there isn't yet of an asset. */
export type RowFrom = { owner: Uint8Array; resourceId: Uint8Array } | { rowId: Uint8Array } | Supplied
/** To somebody, to the contract that an output of the plan makes (by its place), or back to the supply. */
export type RowTo = Uint8Array | { output: number } | Supplied
/**
 * So much of it goes there (`RowTake`). By default on the word of whoever is named in `from` or signs alone; what is made, on that of the asset.
 * One that is taken in the name of a guarded object needs a redeemer, and the object as an input or a ref.
 */
export interface Taking extends Judged {
  from: RowFrom; amount: bigint; to: RowTo; by?: Uint8Array; laid?: Laying | null
  /** The capability that lets the asset say so, for what is made of one that is there already. */
  mint?: Cap
  /** For the asset's program, where some of it is made or destroyed. */
  policy?: Judged
}
/** What a predicate judges by: a take of the plan, or that take's asset's program. */
export type Judging = { take: number } | { supply: number }
/** An import and whose predicate acts on it: a consumed object's, that of the object that takes, or that of an asset. */
export interface Imported { from: LedgerImport; to: ObjectRef | Judging }
/** A finding and what convinces a ledger of it. */
export interface Shown { finding: Finding; evidence: Evidence }
/** Act on an object that is consumed, or on a take in the name of one, or of an asset. */
export interface NamedUse { capability: Cap; act: ObjectRef | Judging; amount: bigint }
export interface IntentPlan {
  signers: readonly Uint8Array[]
  takes?: readonly Taking[]
  wants?: readonly RowWant[]
  inputs?: readonly Guarded[]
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
  /**
   * The programs of the assets made or destroyed, by hash (`policyOf`). They decide here, and stand nowhere else in the plan.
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
const supplyOf = ({ supply, unit }: Supplied): { kind: 'supply' } & SupplyOf => ({ kind: 'supply', resourceId: supply, unit: unit ?? null })
const sourceOf = (from: RowFrom): RowSource => 'supply' in from ? supplyOf(from) : 'rowId' in from ? { kind: 'row', rowId: from.rowId } : { kind: 'balance', owner: from.owner, resourceId: from.resourceId }
const nameOf = (from: RowFrom) => 'supply' in from ? 'supply' + toHex(from.supply) + toHex(from.unit ?? new Uint8Array()) : 'rowId' in from ? toHex(from.rowId) : toHex(from.owner) + toHex(from.resourceId)
const goesTo = (to: RowTo): Goes => 'supply' in to ? supplyOf(to) : 'output' in to ? { kind: 'output', index: to.output } : { kind: 'one', principalId: to }
/** Whose word a take needs, unless it is that of whoever signs alone. */
const wordOf = ({ from, by }: Taking) => by ?? ('owner' in from ? from.owner : 'supply' in from ? assetPrincipal(from.supply) : undefined)
/** The programs that decide over what is there already: of what is consumed, and of what is read while something is done in its name. */
function guardsOf(plan: IntentPlan): Uint8Array[] {
  const names = new Set([...(plan.takes ?? []).flatMap(t => wordOf(t) ?? []), ...(plan.outputs ?? []).flatMap(o => o.capability ? [o.capability.giver] : []),
    ...(plan.revoke ?? []).flatMap(c => c.capability ? [c.capability.giver] : [])].map(toHex))
  // Anybody up the line can revoke, and only the ledger knows who that is
  const revokes = (plan.revoke ?? []).some(c => c.redeemer)
  const asked = [...(plan.inputs ?? []).map(x => x.object), ...(plan.refs ?? []).filter(o => revokes || names.has(toHex(objectPrincipal(o.objectId))))]
  const all = [...asked.flatMap(o => o.ownership.kind === 'program' ? [o.ownership.programId] : []), ...(plan.guards ?? [])]
  return all.sort(compareBytes).filter((x, i) => !i || !equalBytes(x, all[i - 1]!))
}

/**
 * The canonical intent of a plan: inputs and signers sorted, objects named by index. The kernel decides; this only arranges.
 */
export function buildIntent(ledger: LedgerRef, plan: IntentPlan): IntentBody {
  const once = onceOf(plan), until = onceUntil(once.id)
  const inputs = [...(plan.inputs ?? [])].sort((a, b) => compareBytes(a.object.objectId, b.object.objectId))
  const inputIndex = (o: ObjectRef) => {
    const i = inputs.findIndex(x => equalBytes(x.object.objectId, o.objectId))
    if (i < 0) throw new TypeError('intent: not an input')
    return i
  }
  const target = (x: Imported['to']): PredicateTarget => 'take' in x ? { kind: 'take', index: x.take } : 'supply' in x ? { kind: 'supply', index: x.supply }
    : { kind: 'input', index: inputIndex(x) }
  const outputs = plan.outputs ?? [], takes = plan.takes ?? []
  const rows = [...new Map(takes.map(t => [nameOf(t.from), sourceOf(t.from)])).values()], names = [...new Set(takes.map(t => nameOf(t.from)))]
  const word = (t: Taking) => {
    const who = wordOf(t) ?? (plan.signers.length === 1 ? plan.signers[0] : undefined)
    if (!who) throw new TypeError('intent: nobody says who takes')
    return who
  }
  const judged = (x: Judged | undefined): Redeemer | null => x?.redeemer ? { value: x.redeemer, fuelLimit: x.fuel ?? DEFAULT_PREDICATE_FUEL } : null
  const revoke = [...(plan.revoke ?? [])].sort((a, b) => compareBytes(a.objectId, b.objectId))
  return {
    once, logId: ledger.logId, domainId: ledger.domainId, authorityCutMs: ledger.authorityCutMs,
    validFromMs: plan.validFromMs ?? null, validUntilMs: plan.validUntilMs ?? (until === null ? null : BigInt(until) * 60_000n), requiredSigners: [...plan.signers].sort(compareBytes),
    rows, takes: takes.map(t => ({ row: names.indexOf(nameOf(t.from)), amount: t.amount, by: word(t), to: goesTo(t.to), laid: t.laid ?? null, redeemer: judged(t), supply: judged(t.policy) })), wants: [...(plan.wants ?? [])],
    consumedInputs: inputs.map(x => ({ object: heldRef(x.object), redeemer: judged(x) })), guards: guardsOf(plan),
    readOnlyRefs: [...(plan.refs ?? []).map(r => ({ kind: 'object' as const, objectRef: heldRef(r) })),
      ...allStatements(ledger, plan).map(s => ({ kind: 'statement' as const, digest: statementDigest(s.core) })),
      ...(plan.imports ?? []).map(x => ({ kind: 'import' as const, importId: importIdOf(x.from), target: target(x.to) }))],
    capabilityUses: [...takes.flatMap((t, takeIndex): CapabilityUse[] => t.mint ? [{ capRef: capRef(t.mint), use: { kind: 'mint', takeIndex } }] : []),
      ...(plan.uses ?? []).map((u): CapabilityUse => ({ capRef: capRef(u.capability), use: { kind: 'act', target: target(u.act), amount: u.amount } }))],
    revocations: revoke.map(r => { const { objectId, giver } = capRef(r); return { id: objectId, giver, redeemer: judged(r) } }),
    programs: (plan.programs ?? []).map(encodeProgram), definitions: [...(plan.definitions ?? [])],
    proposedOutputs: outputs.map(o => ({
      identity: o.successorOf ? { kind: 'successor', inputIndex: inputIndex(o.successorOf) } : { kind: 'fresh' },
      ownership: o.ownership, datum: o.datum ?? NO_DATUM, capability: o.capability ?? null, redeemer: judged(o), grant: judged(o.grant) })),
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
const is = (a: Uint8Array | null | undefined, b: Uint8Array) => !!a && equalBytes(a, b)
/** `author` signs the entry, and with it the body: their place stays empty. */
export function signIntent(body: IntentBody, signers: readonly Signer[], author?: Uint8Array | null): TransitionIntent {
  const payload = sigPayload(body.logId, body.domainId, txId(body))
  return { body, signatures: body.requiredSigners.map(who => is(author, who) ? null : signerFor(signers, who).sign(payload)) }
}
/** Everybody whose key a transition brings: who signs it, and who signed its statements, but for the entry's author, whose key comes with that. */
const signersOf = (body: IntentBody, statements: readonly SignedStatement[], author?: Uint8Array | null) =>
  [...body.requiredSigners, ...statements.flatMap(s => s.core.signers)].filter((x, i, all) => !is(author, x) && all.findIndex(y => equalBytes(x, y)) === i)
/** Their keys, among those of `people`. */
export const keysOf = (body: IntentBody, statements: readonly SignedStatement[], people: readonly Principal[], author?: Uint8Array | null): Uint8Array[] => signersOf(body, statements, author).map(who => {
  const p = people.find(x => equalBytes(x.principalId, who))
  if (!p) throw new TypeError('intent: missing key')
  return p.publicKey
})
/** A signed transition ready to submit: the intent, its statements and every key a replica needs to check them. `body`: the plan's, if it was made and looked at before. */
export function signTransition(ledger: LedgerTerms, plan: IntentPlan, signers: readonly Signer[], others: readonly Principal[] = [], body = buildIntent(ledger, plan)) {
  const carried = carriedBy(ledger, plan)
  return { intent: signIntent(body, signers, ledger.author), keys: keysOf(body, carried.statements, [...signers, ...others], ledger.author), ...carried }
}
/** The bytes of the fact that a plan makes, with room for everybody's signature: what is still missing then is as long as this. */
export function unsignedPayload(ledger: LedgerTerms, plan: IntentPlan, body: IntentBody): Uint8Array {
  const { evidence, ...carried } = carriedBy(ledger, plan), intent = { body, signatures: body.requiredSigners.map(who => is(ledger.author, who) ? null : new Uint8Array(3309)) }
  return encodePayload(encodeTransaction({ intent, keys: signersOf(body, carried.statements, ledger.author).map(() => new Uint8Array(1952)), ...carried }), evidence)
}
export function signStatement(ledger: LedgerRef, typeId: Uint8Array, payload: Uint8Array, signers: readonly Signer[]): SignedStatement {
  const core: StatementCore = { logId: ledger.logId, domainId: ledger.domainId, authorityCutMs: ledger.authorityCutMs, typeId, payload, signers: signers.map(s => s.principalId).sort(compareBytes) }
  const digest = statementDigest(core)
  return { core, signatures: core.signers.map(who => signerFor(signers, who).sign(digest)) }
}
