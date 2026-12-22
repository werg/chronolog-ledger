import {
  planId, quantity, isUnits, record, sha256, bytes, bool, text, toCbor, uint, u256ToBytes, utf8,
  type CborVal, type CertifiedExport, type IntentBody, type OwnershipGuard, type PredicateTarget, type ProposedObject,
  type ResourceEntry, type SignedStatement, type VersionedObject,
} from '@chronolog-ledger/core'
import {
  ActView, decodeDatum, decodeVal, ExportView, ObjectView, OutputView, ResourceDeltaView, StatementView, WithdrawalView,
  type Program, type TransitionContext, type Val,
} from '@chronolog-ledger/crl-ref'
import type { Drawn } from './accounts.js'
import type { Act } from './capabilities.js'
import { encode, requireRule } from './rules.js'

/** What a predicate sees of a transition (Spec 04): everything the kernel has checked, nothing it has not. */
export interface Checked {
  body: IntentBody
  txId: Uint8Array
  effectiveTimeMs: bigint
  inputs: readonly VersionedObject[]
  outputs: readonly VersionedObject[]
  refs: readonly VersionedObject[]
  statements: readonly { digest: Uint8Array; statement: SignedStatement }[]
  exports: readonly CertifiedExport[]
  acts: readonly Act[]
  drawn: readonly Drawn[]
  /** Roles the log's authority grants: `[principal, tag]`. */
  caps: TransitionContext['caps']
}

const UNIT = record({ _unit: bool(true) })
const hashText = (s: string) => sha256(utf8(s))
const some = (v: unknown) => v === null ? null : [1, v]
const TARGET = { input: 'Input', output: 'OutputInit', resourceDelta: 'ResourceDelta' } as const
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

/** The context one predicate invocation runs on. A datum or redeemer that is not of the program's types is refused. */
export function predicateContext(t: Checked, target: PredicateTarget, program: Program, redeemer: Uint8Array): TransitionContext {
  const { body: b } = t
  const datum = target.kind === 'input' ? t.inputs[target.index]!.datum : target.kind === 'output' ? t.outputs[target.index]!.datum : encode({ _unit: true })
  const targetDatumVal = decodeDatum(program.datumTy, datum)
  requireRule(targetDatumVal, 'predicate:bad_datum')
  const redeemerVal = decodeDatum(program.redeemerTy, redeemer)
  requireRule(redeemerVal, 'predicate:bad_redeemer')
  return {
    target: { tag: target.kind === 'output' ? 'outputInit' : target.kind, idx: BigInt(target.index) },
    targetDatumVal, redeemerVal, txId: t.txId, planId: planId(b), logId: b.logId, domainIdHash: hashText(b.domainId),
    authorityCutMs: b.authorityCutMs, effectiveTimeMs: t.effectiveTimeMs, caps: t.caps, signers: b.requiredSigners,
    inputs: t.inputs.map(objectView), refInputs: t.refs.map(objectView), outputs: t.outputs.map((o, i) => outputView(o, b.proposedOutputs[i]!)),
    resourceDeltas: b.resourceDeltas.map(d => decodeVal(ResourceDeltaView, toCbor({
      authorizingCapObjectId: some(d.authorizingCapRef && d.authorizingCapRef.objectId),
      direction: [d.direction === 'mint' ? 'Mint' : 'Burn', { _unit: true }], entry: entry(d.entry) }))),
    certifiedExports: t.exports.map(x => {
      const c = x.claimBundle.coverage
      requireRule(c.kind === 'final-cut' && c.certificate.cut.lane === 'authored-order', 'export:invalid_ref')
      return decodeVal(ExportView, toCbor({ certifiedThroughMs: BigInt(c.certificate.cut.finalThroughMs), claimTypeHash: hashText(x.core.claimType),
        exportId: x.exportId, payloadDigest: x.core.payloadDigest, sourceDomainIdHash: hashText(x.core.sourceDomainId), sourceLogId: x.core.sourceLogId }))
    }),
    statements: t.statements.map(({ digest, statement: { core } }) =>
      decodeVal(StatementView, toCbor({ digest, payload: core.payload, signers: core.signers, typeId: core.typeId }))),
    acts: t.acts.map(a => {
      const s = a.capability.spec
      if (s.kind !== 'ActCap') throw new TypeError('act')
      return decodeVal(ActView, toCbor({ amount: u256ToBytes(a.amount), boundDigest: some(s.boundDigest), grantor: s.grantor,
        holder: some(a.holder), scope: utf8(s.scope), target: [TARGET[a.target.kind], a.target.index], targetObjectId: some(s.targetObjectId) }))
    }),
    withdrawals: t.drawn.map(({ withdrawal: w, input, balance }) => decodeVal(WithdrawalView, toCbor({ amount: u256ToBytes(w.amount),
      balance: u256ToBytes(balance), input: some(input), owner: w.principalId, resourceId: w.resourceId }))),
  }
}
