import {
  array, committeeConfigHash, committeeOf, decideAnchorFinality, encodeLedgerCbor, equalBytes, executionAttestationPreimage, fromHex, prefixedHash, principalId,
  settlementQC, signMLDSA65Sync, text, uint, type AnchorPolicy, type Bytes32, type CommitteeConfig, type ExecutionSignable,
} from '@chronolog-ledger/core'
import { ledgerStateRoot, type CertifiedState, type LedgerState, type LedgerStateJson } from '@chronolog-ledger/ledger-program'
import { encodeCheckpointBundle, sequenceMembers, type SequencePolicy } from '@chronolog/peer-session'
import { type LedgerSession } from './ledger-session.js'

/** A fact of the final cut as anchors list it. */
export interface CutFact { readonly id: string; readonly authorTime: number }
/** The final cut as one hash: log, domain, cut time and the accepted facts at or before it, in authored order. */
export function cutHash(logId: string, domain: string, throughMs: number, facts: readonly CutFact[]): Bytes32 {
  return prefixedHash('chronolog-ledger/page-log-cut/v1', encodeLedgerCbor(array([text(logId), text(domain), uint(BigInt(throughMs)),
    array(facts.map(f => array([text(f.id), uint(BigInt(f.authorTime))])))])))
}

/** The members who order a `settled-sequence` domain, as the committee that attests its states. */
export const sequenceCommittee = (policy: SequencePolicy): CommitteeConfig =>
  committeeOf(sequenceMembers(policy).map(m => ({ publicKey: fromHex(m.key), weight: BigInt(m.weight) })))

/** What a committee member may sign about its ledger, and what it derived that from. */
export interface FinalState {
  readonly attestation: ExecutionSignable
  /** The tables at the cut. */
  readonly state: LedgerState
  readonly checkpoint: Uint8Array
  /** The facts at the cut; on the `settled-sequence` lane empty, since the batch certificates name them. */
  readonly facts: readonly CutFact[]
}
/**
 * The final state of `replica`'s ledger as `committee` attests it, from the member's own fold alone,
 * or null while there is none. Members at the same final cut derive the same attestation, so each
 * compares what it is asked to sign with its own.
 *
 * A domain final by anchors is decided again under `policy`; its cut is hashed (`cutHash`). On the
 * `settled-sequence` lane the certificates already say what is settled: the attestation names the last
 * batch's digest, which commits to every batch before it, and that batch's time.
 */
export async function finalState(replica: LedgerSession, committee: CommitteeConfig, policy?: AnchorPolicy): Promise<FinalState | null> {
  const bundle = await replica.exportCheckpoint(), final = await replica.readFinal()
  if (!bundle || final.kind !== 'final' || final.cut.throughMs !== bundle.header.throughMs) return null
  const { session, domain } = replica, { logId } = session, { sequence } = bundle.header
  let cut: { readonly throughMs: number; readonly hash: Bytes32; readonly facts: readonly CutFact[] }
  if (sequence) {
    // Nothing is settled before the first batch, and a batch may have come between the two reads
    if (sequence.atMs === null || final.cut.sequence?.head !== sequence.head) return null
    cut = { throughMs: sequence.atMs, hash: fromHex(sequence.head), facts: [] }
  } else {
    if (!policy) throw new TypeError('a domain final by anchors needs its policy')
    const { throughMs } = final.cut, facts = session.peerItems(domain).map(i => ({ id: i.id, authorTime: i.timestamp }))
    const decided = decideAnchorFinality({ logId, domain, policy, statements: session.anchorStatements(domain), facts })
    if (!decided.ok || decided.value.finalThroughMs !== throughMs) return null
    cut = { throughMs, hash: cutHash(logId, domain, throughMs, decided.value.finalFacts), facts }
  }
  const state = replica.tables(final.value as LedgerStateJson)
  return { state, facts: cut.facts, checkpoint: encodeCheckpointBundle(bundle), attestation: {
    logId: fromHex(logId), domainId: domain, contractHash: fromHex(final.binding.programHash), committeeConfigHash: committeeConfigHash(committee),
    executedThroughMs: BigInt(cut.throughMs), executedInputFrontierHash: cut.hash,
    executionFrontierHash: fromHex(bundle.stateRoot), domainStateRoot: ledgerStateRoot(state) } }
}

export interface AttestationSignature { readonly signer: Uint8Array; readonly signature: Uint8Array }
export const signAttestation = (key: { readonly publicKey: Uint8Array; readonly signingSeed: Uint8Array }, attestation: ExecutionSignable): AttestationSignature =>
  ({ signer: key.publicKey, signature: signMLDSA65Sync(key.signingSeed, executionAttestationPreimage(attestation)) })
/** The attestation with the signatures collected so far; whoever relies on it checks that their weight suffices. */
export const certifyState = (committee: CommitteeConfig, attestation: ExecutionSignable, signatures: readonly AttestationSignature[]): CertifiedState =>
  ({ attestation, committee, certificate: settlementQC(committee, 'execution', m => signatures.find(s => equalBytes(principalId(s.signer), m.principalId))?.signature) })
