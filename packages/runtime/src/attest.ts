import {
  committeeConfigHash, committeeOf, equalBytes, executionAttestationPreimage, fromHex, importedKey, principalId, settlementQC, signMLDSA65Sync, statePath,
  type CertifiedState, type CommitteeConfig, type ExecutionSignable, type ImportedRow, type LedgerImport,
} from '@chronolog-ledger/core'
import { sequenceMembers, type SequencePolicy, type StateRef } from '@chronolog/peer-session'
import type { LedgerSession } from './ledger-session.js'

/** The members who order a `settled-sequence` domain, as the committee that attests its states. */
export const sequenceCommittee = (policy: SequencePolicy): CommitteeConfig =>
  committeeOf(sequenceMembers(policy).map(m => ({ publicKey: fromHex(m.key), weight: BigInt(m.weight) })))

export interface FinalState {
  readonly attestation: ExecutionSignable
  /** Where this replica finds that state again (`importOf`). It is only this device's own, and never signed. */
  readonly state: StateRef
}
/**
 * What a member of `committee` may sign about the ledger: its final state as this replica came to it by itself,
 * or null while there is none. Members at the same final cut come to the same, so each compares what it is asked
 * to sign with its own. `contractHash`: the program that was in force there.
 */
export async function finalState(ledger: LedgerSession, committee: CommitteeConfig): Promise<FinalState | null> {
  const { session, domain } = ledger, final = ledger.dispute() ? null : await session.finalState(domain).catch(error => { if (/^SESSION_NOT_FINAL:/.test((error as Error).message)) return null; throw error })
  if (!final) return null
  const { state, topicsRoot, cut, binding } = final
  return { state, attestation: { logId: fromHex(session.logId), domainId: domain, contractHash: fromHex(binding.programHash), committeeConfigHash: committeeConfigHash(committee),
    executedThroughMs: BigInt(cut.throughMs), domainStateRoot: topicsRoot } }
}

export interface AttestationSignature { readonly signer: Uint8Array; readonly signature: Uint8Array }
export const signAttestation = (key: { readonly publicKey: Uint8Array; readonly signingSeed: Uint8Array }, attestation: ExecutionSignable): AttestationSignature =>
  ({ signer: key.publicKey, signature: signMLDSA65Sync(key.signingSeed, executionAttestationPreimage(attestation)) })
/** The attestation with the signatures collected so far; whoever relies on it checks that their weight suffices. */
export const certifyState = (committee: CommitteeConfig, attestation: ExecutionSignable, signatures: readonly AttestationSignature[]): CertifiedState =>
  ({ attestation, committee, certificate: settlementQC(committee, m => signatures.find(s => equalBytes(principalId(s.signer), m.principalId))?.signature) })

/**
 * A row of a certified state, or that nothing is there, ready to use on another ledger. `state`: where this replica has the state that was
 * signed (`FinalState.state`), since the ledger goes on while members sign. It throws once parts of that are gone: then a newer one has to be signed.
 */
export async function importOf(ledger: LedgerSession, certified: CertifiedState, state: StateRef, row: ImportedRow): Promise<LedgerImport> {
  const { root, witness } = await ledger.session.prove(ledger.domain, statePath(importedKey(row)), state)
  if (!equalBytes(root, certified.attestation.domainStateRoot)) throw new TypeError('the certificate is over another state')
  return { ...certified, row, proof: witness }
}
