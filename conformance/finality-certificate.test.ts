import { describe, expect, it } from 'vitest'
import { ContentAddressedStore, MemoryBytesStore } from '@chronolog/peer-session/kernel'
import {
  decodeFinalityCertificate, encodeFinalityCertificate, putDecidedSet, readDecidedSet,
  verifyFinalityCertificate, type FinalityCertificate,
} from '@chronolog-ledger/core/finality'
import { certify, finalLog } from './finality-fixture.js'

/**
 * The vendored finality certificate (542bbc31) over the vendored runtime (a20f857a): a hostless log
 * whose owner and admin sign anchors; the certificate one replica makes from its held facts and
 * statements verifies from its CAS alone and decides what the replica decided, and a tampered
 * decided set is refused.
 */
describe('the vendored finality certificate', () => {
  it('verifies a certificate made from a replica, with the replica\'s decisions; a tampered decided set is refused', async () => {
    const { genesis, replica, written } = await finalLog()
    const cas = new ContentAddressedStore({ store: new MemoryBytesStore() })
    const { certificate, accepted } = await certify(genesis, replica, cas)
    expect(certificate.cut.lane).toBe('authored-order')
    for (const id of written) expect(accepted.has(id)).toBe(true)
    expect(decodeFinalityCertificate(encodeFinalityCertificate(certificate))).toEqual(certificate)
    const verdict = await verifyFinalityCertificate(certificate, cas)
    expect(verdict.cut).toEqual(certificate.cut)
    expect(new Set(verdict.decided.accepted)).toEqual(accepted)

    // Drop one accepted fact from the decided set (count adjusted): the replay decides it, so refused
    const fewer = (await readDecidedSet(cas, certificate.decided.accepted)).filter(id => id !== written[0])
    const tampered: FinalityCertificate = { ...certificate, decided: { ...certificate.decided,
      accepted: await putDecidedSet(cas, fewer), count: { ...certificate.decided.count, accepted: fewer.length } } }
    await expect(verifyFinalityCertificate(tampered, cas)).rejects.toThrow('FINALITY_CERTIFICATE_INVALID:decided-mismatch')
    // A count that does not match its set is refused too
    await expect(verifyFinalityCertificate({ ...certificate, decided: { ...certificate.decided,
      count: { ...certificate.decided.count, accepted: certificate.decided.count.accepted + 1 } } }, cas))
      .rejects.toThrow('FINALITY_CERTIFICATE_INVALID:decided-count')
  })
})
