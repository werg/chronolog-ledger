import { describe, expect, it } from 'vitest'
import {
  AUTHORITY_DOMAIN, buildLogGenesis, createLogIdentity, LogSession, reconcilePeerSessions,
  type DomainLogGenesis, type DomainProgram, type SettlementPolicy,
} from '@chronolog/peer-session'
import { ContentAddressedStore, MemoryBytesStore } from '@chronolog/peer-session/kernel'
import { sha256, toHex, utf8 } from '@chronolog-ledger/core'
import {
  certifyDomain, decodeFinalityCertificate, encodeFinalityCertificate, putDecidedSet, readDecidedSet,
  verifyFinalityCertificate, type FinalityCertificate,
} from '@chronolog-ledger/core/finality'

/**
 * The vendored finality certificate (542bbc31) over the vendored runtime (a20f857a): a hostless log
 * whose owner and admin sign anchors; the certificate one replica makes from its held facts and
 * statements verifies from its CAS alone and decides what the replica decided, and a tampered
 * decided set is refused.
 */
const LIST: DomainProgram = {
  hash: toHex(sha256(utf8('test/list/v1'))),
  reduce(state, _command, input) { return { state: [...(Array.isArray(state) ? state : []), input] } },
}
const SLACK = 1_000
const POLICY = { signers: { roles: ['owner', 'admin'] }, slackMs: SLACK, intervalMs: 0 } as const satisfies SettlementPolicy

async function finalLog() {
  const clock = { t: 10_000 }
  const owner = createLogIdentity({ accountId: 'owner' }), admin = createLogIdentity({ accountId: 'admin' })
  const { genesis, facts } = buildLogGenesis({
    creator: owner, createdAtMs: clock.t, settlement: POLICY,
    domains: [{ domain: 'escrow', label: 'public', isDefaultDomain: true, topics: ['list'] }],
    initialAuthority: [{ relation: 'admit', principalHex: admin.publicKeyHex, role: 'admin' }],
  })
  const open = (identity: ReturnType<typeof createLogIdentity>) => new LogSession({
    logId: genesis.logId, genesis, identity, domains: genesis.domains, programs: [LIST],
    initialBindings: [{ domain: 'escrow', topic: 'list', programHash: LIST.hash, initialState: [] }], now: () => clock.t,
  })
  const a = open(owner), b = open(admin)
  await a.ingestPeerFacts('authority', facts)
  await reconcilePeerSessions(a, b)
  clock.t += 10
  const written: string[] = []
  for (const [s, text] of [[a, 'a1'], [b, 'b1']] as const)
    written.push((await s.authorCommand({ domain: 'escrow', topic: 'list', command: 'add', input: text, authorTimeMs: clock.t + 1 })).factId)
  for (const dt of [0, SLACK + 10]) {
    clock.t += dt
    for (const s of [a, b]) await s.publishAnchors()
    await reconcilePeerSessions(a, b)
  }
  for (const id of written) expect(b.factStatus('escrow', id)).toBe('final')
  return { genesis, replica: b, written }
}

async function certify(genesis: DomainLogGenesis, replica: LogSession, cas: ContentAddressedStore) {
  return certifyDomain(cas, {
    genesis, domain: 'escrow', authorityFacts: replica.heldFacts(AUTHORITY_DOMAIN)!, facts: replica.heldFacts('escrow')!,
    authorityStatements: replica.anchorStatements(AUTHORITY_DOMAIN), statements: replica.anchorStatements('escrow'),
  })
}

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
