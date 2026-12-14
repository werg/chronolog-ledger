import { expect } from 'vitest'
import {
  AUTHORITY_DOMAIN, buildLogGenesis, createLogIdentity, LogSession, reconcilePeerSessions,
  type DomainLogGenesis, type DomainProgram, type SettlementPolicy,
} from '@chronolog/peer-session'
import type { ContentAddressedStore } from '@chronolog/peer-session/kernel'
import { sha256, toHex, utf8 } from '@chronolog-ledger/core'
import { certifyDomain } from '@chronolog-ledger/core/finality'

/**
 * A hostless page log whose owner and admin sign anchors, with two facts on domain `escrow` final
 * at both replicas, and the finality certificate (chronolog-finality-certificate/v1) a replica makes
 * from its held facts and anchor statements.
 */
const LIST: DomainProgram = {
  hash: toHex(sha256(utf8('test/list/v1'))),
  reduce(state, _command, input) { return { state: [...(Array.isArray(state) ? state : []), input] } },
}
const SLACK = 1_000
const POLICY = { signers: { roles: ['owner', 'admin'] }, slackMs: SLACK, intervalMs: 0 } as const satisfies SettlementPolicy

export async function finalLog() {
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

export async function certify(genesis: DomainLogGenesis, replica: LogSession, cas: ContentAddressedStore) {
  return certifyDomain(cas, {
    genesis, domain: 'escrow', authorityFacts: replica.heldFacts(AUTHORITY_DOMAIN)!, facts: replica.heldFacts('escrow')!,
    authorityStatements: replica.anchorStatements(AUTHORITY_DOMAIN), statements: replica.anchorStatements('escrow'),
  })
}
