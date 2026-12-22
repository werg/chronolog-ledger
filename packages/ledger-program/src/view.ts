import {
  quantity, isUnits, record, sha256, bytes, bool, text, toCbor, uint, u256ToBytes, utf8,
  type CborVal, type ImportedRow, type IntentBody, type LedgerImport, type OwnershipGuard, type PredicateTarget, type ProposedObject,
  type ResourceEntry, type SignedStatement, type VersionedObject,
} from '@chronolog-ledger/core'
import {
  ActView, decodeDatum, decodeVal, ImportView, ObjectView, OutputView, ResourceDeltaView, StatementView, AccountView,
  type Program, type TransitionContext, type Val,
} from '@chronolog-ledger/crl-ref'
import type { Touched } from './accounts.js'
import type { Act } from './capabilities.js'
import { encode, requireRule } from './rules.js'

/** What a predicate sees of a transition (Spec 04): everything the kernel has checked, nothing it has not. */
export interface Checked {
  body: IntentBody
  txId: Uint8Array
  planId: Uint8Array
  effectiveTimeMs: bigint
  inputs: readonly VersionedObject[]
  outputs: readonly VersionedObject[]
  refs: readonly VersionedObject[]
  statements: readonly { digest: Uint8Array; statement: SignedStatement }[]
  imports: readonly { importId: Uint8Array; target: PredicateTarget; from: LedgerImport; configured: boolean }[]
  acts: readonly Act[]
  accounts: readonly Touched[]
  /** Roles the log's authority grants: `[principal, tag]`. */
  caps: TransitionContext['caps']
  /** The guarded object in whose name output `i`'s capability is granted, and revocation `i` made. */
  grantors: readonly (VersionedObject | null)[]
  revokers: readonly (VersionedObject | null)[]
}

const UNIT = record({ _unit: bool(true) })
const hashText = (s: string) => sha256(utf8(s))
const some = (v: unknown) => v === null ? null : [1, v]
const TARGET = { input: 'Input', output: 'OutputInit', resourceDelta: 'ResourceDelta', withdrawal: 'Withdrawal', grant: 'Grant', revocation: 'Revocation' } as const
const wireTarget = (t: PredicateTarget) => [TARGET[t.kind], t.index]
const entry = (r: ResourceEntry) => ({ amount: u256ToBytes(quantity(r)), resourceId: r.resourceId, units: isUnits(r) ? r.units : [] })
function ownership(g: OwnershipGuard): CborVal {
  switch (g.kind) {
    case 'immutable': return { tag: 'array', items: [text('Immutable'), UNIT] }
    case 'ownedByPrincipal': return toCbor(['OwnedByPrincipal', g.principalId])
    case 'sharedByPredicate': return toCbor(['SharedByPredicate',
      { domainIdHash: hashText(g.domainId), paramsDigest: g.paramsDigest, predicateRef: g.predicateRef[1] }])
    case 'ownedByPredicate': return toCbor(['OwnedByPredicate',
      { checkOnInit: g.checkOnInit, paramsDigest: g.paramsDigest, predicateRef: g.predicateRef[1] }])
  }
}
function common(o: VersionedObject): Record<string, CborVal> {
  return { datumBytes: bytes(o.datum), datumHash: bytes(sha256(o.datum)), hasCapability: bool(o.capability !== null), objectId: bytes(o.objectId),
    ownership: ownership(o.ownership), resources: toCbor(o.resources.map(entry)), version: uint(o.version) }
}
const objectView = (o: VersionedObject): Val => decodeVal(ObjectView, record({ ...common(o), provenance: toCbor({
  createdTxId: o.provenance.createdTxId, originDomainIdHash: hashText(o.provenance.originDomainId), originLogId: o.provenance.originLogId }) }))
const outputView = (o: VersionedObject, p: ProposedObject): Val => decodeVal(OutputView, record({ ...common(o),
  allocatedTo: toCbor(some(p.allocatedTo)),
  identity: toCbor(p.identity.kind === 'successor' ? ['Successor', p.identity.inputIndex] : ['Fresh', { _unit: true }]) }))

function rowView(row: ImportedRow): CborVal {
  switch (row.kind) {
    case 'object': return { tag: 'array', items: [text('Object'), record(common(row.object))] }
    case 'account': return toCbor(['Account', { balance: u256ToBytes(row.balance), owner: row.principalId, resourceId: row.resourceId }])
    case 'unused': return toCbor(['Unused', { actor: row.actor, importId: row.importId }])
  }
}

/** The context one predicate invocation runs on. A datum or redeemer that is not of the program's types is refused. */
export function predicateContext(t: Checked, target: PredicateTarget, program: Program, ref: Uint8Array, redeemer: Uint8Array): TransitionContext {
  const { body: b } = t
  const guarded = { input: t.inputs, output: t.outputs, resourceDelta: [], withdrawal: t.accounts.map(a => a.object), grant: t.grantors, revocation: t.revokers }[target.kind][target.index]
  const datum = guarded ? guarded.datum : encode({ _unit: true })
  const targetDatumVal = decodeDatum(program.datumTy, datum)
  requireRule(targetDatumVal, 'predicate:bad_datum')
  const redeemerVal = decodeDatum(program.redeemerTy, redeemer)
  requireRule(redeemerVal, 'predicate:bad_redeemer')
  return {
    target: { tag: target.kind === 'output' ? 'outputInit' : target.kind, idx: BigInt(target.index) },
    targetDatumVal, redeemerVal, txId: t.txId, planId: t.planId, programRef: ref, logId: b.logId, domainIdHash: hashText(b.domainId),
    authorityCutMs: b.authorityCutMs, effectiveTimeMs: t.effectiveTimeMs, caps: t.caps, signers: b.requiredSigners,
    inputs: t.inputs.map(objectView), refInputs: t.refs.map(objectView), outputs: t.outputs.map((o, i) => outputView(o, b.proposedOutputs[i]!)),
    resourceDeltas: b.resourceDeltas.map(d => decodeVal(ResourceDeltaView, toCbor({
      authorizingCapObjectId: some(d.authorizingCapRef && d.authorizingCapRef.objectId),
      direction: [d.direction === 'mint' ? 'Mint' : 'Burn', { _unit: true }], entry: entry(d.entry) }))),
    imports: t.imports.map(({ importId, target, configured, from: { attestation: a, row } }) => decodeVal(ImportView, record({
      committee: bytes(a.committeeConfigHash), configured: bool(configured), importId: bytes(importId), row: rowView(row), sourceDomainIdHash: bytes(hashText(a.domainId)),
      sourceLogId: bytes(a.logId), stateRoot: bytes(a.domainStateRoot), target: toCbor(wireTarget(target)), throughMs: uint(a.executedThroughMs) }))),
    statements: t.statements.map(({ digest, statement: { core } }) =>
      decodeVal(StatementView, toCbor({ digest, payload: core.payload, signers: core.signers, typeId: core.typeId }))),
    acts: t.acts.map(a => {
      const s = a.capability.spec
      if (s.kind !== 'ActCap') throw new TypeError('act')
      return decodeVal(ActView, toCbor({ amount: u256ToBytes(a.amount), boundDigest: some(s.boundDigest), grantor: s.grantor,
        holder: some(a.holder), scope: utf8(s.scope), target: wireTarget(a.target), targetObjectId: some(s.targetObjectId) }))
    }),
    accounts: t.accounts.map(a => decodeVal(AccountView, toCbor({ balance: u256ToBytes(a.balance), object: some(a.object && a.object.objectId),
      owner: a.owner, paidIn: u256ToBytes(a.paidIn), resourceId: a.resourceId, takenOut: u256ToBytes(a.takenOut) }))),
  }
}
