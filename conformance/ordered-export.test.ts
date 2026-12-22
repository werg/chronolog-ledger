import { describe, expect, it } from 'vitest'
import {
  certificateRefBytes, encodeLedgerCbor, exportId, exportPayloadDigest, finalCutOf, fromHex, inputFrontierHash, settlementCommitPreimage, settlementQC,
  committeeConfigHash, equalBytes, principalId, sha256, signMLDSA65Sync, toCbor, toHex, utf8, verifyCertifiedExport, verifyFinalCuts, verifyMLDSA65Sync,
  type AcceptancePolicy, type CertifiedExport, type ExecutionFrontier, type FinalCutInput, type VersionedObject,
} from '@chronolog-ledger/core'
import { ledgerStateRoot } from '@chronolog-ledger/ledger-program'
import { finalState, LEDGER_DOMAIN, sequenceCommittee } from '@chronolog-ledger/runtime'
import { AUTHORITY_DOMAIN, certifyDomain, proveProllyLookup, readFinalityCertificate } from '@chronolog/peer-session'
import { ContentAddressedStore, MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { KINDS, setup } from '../packages/runtime/src/ordered.fixture.js'

/** What concerns the lane; the claim about the authority domain it also takes is the golden vectors' GV-18. */
const ORDERED: AcceptancePolicy = { kind: 'allOf', policies: [
  { kind: 'requireOrdering', allowedModes: ['settled-sequence'], minStability: 'prefix', requireClosedEnvironment: true }, { kind: 'requireComputation', allowed: ['local-replay'] }] }

/**
 * An export from a ledger whose members agree on its order: Chronolog's certificate of the
 * `settled-sequence` lane holds a height and a head, and the export's final cut is that with the batch's time.
 */
describe.each(KINDS)('an export from a ledger ordered by $name', kind => {
  it('verifies against the batch certificates, and with another time or lane it does not', async () => {
    const { net, a, m, send, genesis, members } = await setup(kind)
    await send(a, 7n)
    await net.settle()
    const { session } = m[0]!, { policy, height, head, atMs } = session.finality(LEDGER_DOMAIN).sequence!, committee = sequenceCommittee(policy!)
    const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
    const { certificate } = await certifyDomain(cas, { genesis, domain: LEDGER_DOMAIN, authorityFacts: session.heldFacts(AUTHORITY_DOMAIN)!, facts: session.heldFacts(LEDGER_DOMAIN)!,
      authorityStatements: session.anchorStatements(AUTHORITY_DOMAIN), statements: [], certificates: session.sequenceCertificates(LEDGER_DOMAIN) })
    expect(certificate.cut).toEqual({ lane: 'settled-sequence', height, head })
    const authority = (await readFinalityCertificate(cas, certificate.authority!))!
    if (authority.cut.lane !== 'authored-order') throw new Error('the authority domain folds in authored order')

    const logId = fromHex(genesis.logId), { state: final, attestation } = (await finalState(m[0]!, committee))!, contractHash = attestation.contractHash
    const link = { authorityCutMs: BigInt(authority.cut.finalThroughMs), authorityRoot: certificateRefBytes(authority) }
    const input: FinalCutInput = { kind: 'final-cut', logId, domainId: LEDGER_DOMAIN, orderingMode: 'settled-sequence', contractHash, certificate, settledAtMs: BigInt(atMs!),
      authorityLink: link, dependencies: {}, closedEnvironment: true }
    expect(finalCutOf(input)).toMatchObject({ finalThroughMs: BigInt(atMs!), statementHash: certificateRefBytes(certificate) })
    expect(() => finalCutOf({ ...input, orderingMode: 'authored-crdt' })).toThrow('final-cut:lane')
    const { settledAtMs: _, ...untimed } = input
    expect(() => finalCutOf(untimed)).toThrow('final-cut:lane')
    const finalCuts = await verifyFinalCuts([input], cas)

    // The record the export names, written into the settled tables
    const payload = toCbor({ paid: 7n }), stateKey = sha256(utf8('record')), genesisRoot = sha256(utf8('genesis')), pinned = { programHash: contractHash, configHash: sha256(utf8('config')) }
    const core = { format: 'chronolog-certified-export/v1' as const, sourceLogId: logId, sourceDomainId: LEDGER_DOMAIN, sourceTopic: 'ledger', sourceTable: 'objects' as const, stateKey,
      claimType: 'paid', documentDigest: null, documentRef: null, payloadDigest: exportPayloadDigest(payload), targetAudience: null, expiresAtMs: null, singleUse: true }
    const id = exportId(core), state = final.fork()
    state.objects.set(toHex(stateKey), { objectId: stateKey, version: 0n, domainId: LEDGER_DOMAIN, ownership: { kind: 'immutable' }, resources: [], capability: null,
      datum: encodeLedgerCbor(toCbor({ exportId: id })), provenance: { originLogId: logId, originDomainId: LEDGER_DOMAIN, createdTxId: stateKey } } satisfies VersionedObject)
    const root = ledgerStateRoot(state), tables = (state.backend as unknown as { cas: ContentAddressedStore }).cas
    const opening = { stateProof: await proveProllyLookup(tables, toHex(root), utf8('objects/' + toHex(stateKey))) }

    /** The export over `f` as its final cut, signed by the members, and checked by someone who replays the source. */
    const check = (f: FinalCutInput) => {
      const cutMs = f.settledAtMs ?? 0n, statementHash = certificateRefBytes(f.certificate), execution: ExecutionFrontier = { inputFrontierHash: inputFrontierHash(f), domainStateRoot: root, statementFuelUsed: 0n }
      const preimage = settlementCommitPreimage({ logId, domainId: f.domainId, contractHash, finalThroughMs: cutMs, committeeConfigHash: committeeConfigHash(committee), statementHash,
        inputFrontierHash: inputFrontierHash(f), predecessorHash: null })
      const quorumCertCbor = encodeLedgerCbor(toCbor(settlementQC(committee, 'commit', x => {
        const key = members.find(k => equalBytes(principalId(k.publicKey), x.principalId))
        return key && signMLDSA65Sync(key.signingSeed, preimage)
      })))
      const cert = { kind: 'committee-quorum' as const, statementCbor: encodeLedgerCbor(toCbor(statementHash)), quorumCertCbor }
      const exported: CertifiedExport = { core, exportId: id, payload: encodeLedgerCbor(payload), opening, claimBundle: {
        schema: 'chronolog-claim-bundle/v1-draft', coverage: f, execution, requiredDependencies: [], dependencyCommitments: [],
        subject: { logId, domainId: LEDGER_DOMAIN, contractHash, ...pinned, bindingSealed: true, ...link,
          stateOrValueRef: { kind: 'certified-export', exportId: id, claimedOutputDigest: core.payloadDigest, domainStateRoot: root } },
        artifacts: { certifiedFrontier: { inputFrontier: f, inputCert: cert,
          execution: { executedInputFrontier: f, executedInputCert: cert, executionFrontier: execution, executionCert: { kind: 'none' } } } } } }
      return verifyCertifiedExport(exported, ORDERED, { committee, finalCuts, contractHash, ...pinned, genesisRoot, verifySignature: verifyMLDSA65Sync, targetLogId: sha256(utf8('target')),
        targetDomainId: 'target', closedEnvironment: true, replay: () => ({ executionFrontier: execution, computation: 'local-replay', genesisRoot }),
        policyContext: { expectedSubject: { logId, domainId: LEDGER_DOMAIN, contractHash, ...pinned }, committedTimeMs: BigInt(atMs!), maxDependencyDepth: 8,
          trustAnchors: { recognizedLogs: new Map([[genesis.logId, { logId, pinnedAuthorityRoot: link.authorityRoot, pinnedCommitteeKeys: committee.members.map(x => x.pubKey) }]]), qualifiedProofBackends: new Map() } } })
    }
    expect(check(input)).toMatchObject({ ok: true, computation: 'local-replay' })
    // All members signed for another time than the certificate's evidence has
    expect(check({ ...input, settledAtMs: BigInt(atMs!) + 1n })).toEqual({ ok: false, code: 'export:invalid_claim_bundle' })
    expect(check({ ...input, orderingMode: 'authored-crdt' })).toMatchObject({ ok: false })
    // Without the last batch's certificate there is no such cut
    await expect(verifyFinalCuts([{ ...input, certificate: { ...certificate, evidence: certificate.evidence.slice(0, -1) } }], cas)).rejects.toThrow('FINALITY_CERTIFICATE_INVALID')
  }, 120_000)
})
