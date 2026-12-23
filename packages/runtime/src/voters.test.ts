import { expect, it } from 'vitest'
import { bftPolicy, deviceSubjectOf, inviteIdOf, signInviteRedeem, type AuthorityAssertion } from '@chronolog/peer-session'
import { keySigner, pay, signTransition } from '@chronolog-ledger/kit'
import { changeVoters, createLedgerLog, consensus, createLogIdentity, LEDGER_DOMAIN, openLedger, VOTERS, votersNeeded, type LedgerSession } from './index.js'
import { BFT, openLog, setup, TIMES } from './ordered.fixture.js'

const committee = (keys: readonly string[]): AuthorityAssertion => ({ relation: 'domain_finality', domain: LEDGER_DOMAIN, verifier: { verifier: 'bft-qc', policy: bftPolicy(keys, { intervalMs: 0 }) } })
const registers = (r: LedgerSession) => r.session.authority!.latest().registers
const ordering = (r: LedgerSession) => r.session.finality(LEDGER_DOMAIN).sequence!.policy!.members

it('takes more than two thirds', () => expect([1, 3, 4, 6, 7, 10].map(votersNeeded)).toEqual([1, 3, 3, 5, 5, 7]))

it('refuses a voter listed twice', () => {
  const [creator, ...rest] = Array.from({ length: 5 }, () => createLogIdentity()), keys = rest.map(k => k.publicKeyHex)
  expect(() => createLedgerLog({ creator: creator!, createdAtMs: 1, ...consensus(keys.map(key => ({ key })), TIMES), voters: [...keys, keys[0]!] })).toThrow('VOTERS_INVALID')
})

it('leaves an owner nothing to govern alone once the ledger is bound, and no payment to stop', async () => {
  const { a, b, alice, bob, members, more, net, clock, send, says } = await setup(BFT, undefined, 4), keys = more.map(k => k.publicKeyHex)
  await net.settle()
  clock.t += 10
  expect(registers(a).quorum).toEqual({ gated: ['admit', 'bind', 'govern', 'moderate', 'seal', 'write'], threshold: 3, approvers: VOTERS })
  const ledger = registers(a).bindings.get('ledger')!
  const own = { bind: { relation: 'bind', domain: LEDGER_DOMAIN, topic: 'ledger', module: ledger.module, exportName: 'default', imports: {}, builtins: ledger.builtins, initialState: {}, config: ledger.config } as AuthorityAssertion }
  const takes = (key: string, role: string, target = 'page'): AuthorityAssertion => ({ relation: 'revoke_grant', subject: deviceSubjectOf(key), role, target })
  const waiting = await send(a, 5n)
  const acts: readonly [string, AuthorityAssertion][] = [
    ['another committee', committee(keys)],
    ['another program', own.bind],
    ['no more voters', { relation: 'quorum', quorum: null }],
    ['itself as a voter', { relation: 'group_member', group: VOTERS, member: deviceSubjectOf(alice.publicKeyHex) }],
    ['fewer voters', { relation: 'group_member', group: VOTERS, member: deviceSubjectOf(members[0]!.publicKeyHex), remove: true }],
    ['a voter out of the log', { relation: 'revoke_device', principalHex: members[0]!.publicKeyHex }],
    ['a member who pays out of the log', { relation: 'revoke_device', principalHex: bob.publicKeyHex }],
    ['a payer banned', { relation: 'ban', subject: bob.publicKeyHex, banned: true }],
    ['a voter banned', { relation: 'ban', subject: members[0]!.publicKeyHex, banned: true }],
    ['a payer who may not write', takes(bob.publicKeyHex, 'writer')],
    ['a voter who may not write', takes(members[0]!.publicKeyHex, 'writer')],
    ['a payment withdrawn', { relation: 'withdraw', factIds: [waiting.factId] }],
    ['a newcomer who writes', { relation: 'grant', subject: deviceSubjectOf(keys[0]!), role: 'admin', target: `domain:${LEDGER_DOMAIN}` }],
    ['a role with more in it', { relation: 'role', name: 'writer', label: 'Can edit', caps: ['read'] }],
    ['writing cut off below the page', { relation: 'target_policy', target: `domain:${LEDGER_DOMAIN}`, inherit: false }],
    ['the rules frozen', { relation: 'seal', action: 'govern', resource: 'page' }],
    ['who may write frozen', { relation: 'seal', action: 'grants', resource: 'page' }],
    ['the program frozen', { relation: 'seal', action: 'bind', resource: 'ledger' }],
    ['rights from another log', { relation: 'delegate', alias: 'mine', delegation: { map: { owner: 'owner' }, max: 'owner' } }],
    ['who reads a branch', { relation: 'branch_policy', branch: 'main', policy: null }],
    ['limits on guests', { relation: 'guest_limits', limits: null }],
    ['recovery of a key', { relation: 'guardians', guardians: null }],
    ['the default role', { relation: 'default_role', role: 'reader' }],
  ]
  const refused: Record<string, string> = {}
  for (const [name, act] of acts) {
    const r = await a.session.submitAuthority([act])
    refused[name] = r.ok ? 'done' : r.code === 'AUTHORITY_QUORUM_REQUIRED' ? r.code : `${r.code}: ${r.reason}`
  }
  expect(refused).toEqual(Object.fromEntries(acts.map(([name]) => [name, 'AUTHORITY_QUORUM_REQUIRED'])))
  for (let i = 0; i < 3; i++) await net.settle()
  expect(says(b, waiting.factId)).toEqual([['final', 'accepted']])
})

it('takes in a newcomer by an invitation the voters agreed to, and the newcomer pays', async () => {
  const { a, b, m, net, clock, send, coin, ref, genesis, balance, to } = await setup(BFT)
  await net.settle()
  clock.t += 10
  const seed = crypto.getRandomValues(new Uint8Array(32)), publicKeyHex = createLogIdentity({ signingSeed: seed }).publicKeyHex
  const invite = { relation: 'invite', publicKeyHex, role: 'writer', maxUses: 100, expiresAtMs: clock.t + 1_000_000 } as const
  expect(await a.session.submitAuthority([invite])).toMatchObject({ ok: false, code: 'AUTHORITY_QUORUM_REQUIRED' })
  const id = await m[0]!.propose([invite])
  for (const r of m.slice(1, 3)) { await net.settle(); await r.endorse(id) }
  await net.settle()
  clock.t += 10

  const carol = createLogIdentity(), key = keySigner(carol), c = await openLedger({ genesis, identity: carol, now: clock.now })
  net.linkAll(c, a, b, ...m)
  await net.exchange()
  const inviteId = inviteIdOf(publicKeyHex)
  expect(await c.session.submitAuthority([{ relation: 'redeem', inviteId, signatureHex: signInviteRedeem(seed, { logId: genesis.logId, inviteId, deviceHex: carol.publicKeyHex }) }])).toMatchObject({ ok: true })
  await net.settle()
  await send(a, 10n, key.principalId)
  for (let i = 0; i < 2; i++) await net.settle()
  clock.t += 10
  const paid = await c.submit(signTransition(ref, pay({ from: key.principalId, to, resourceId: coin.resourceId, amount: 4n }), [key]), { commandId: 'carol-1', authorTimeMs: ++clock.t })
  for (let i = 0; i < 3; i++) await net.settle()
  expect([a, b, c, ...m].map(r => [r.status(paid.factId), r.outcome(paid.factId)?.outcome])).toEqual(Array(7).fill(['final', 'accepted']))
  expect(await balance(b, to)).toBe(4n)
  // The one thing about newcomers an owner still does alone (Spec 00 §5.1, ask 12). Who is in stays in
  expect(await a.session.submitAuthority([{ relation: 'revoke_invite', inviteId }])).toMatchObject({ ok: true })
  expect(c.session.authority!.latest().registers.devices.has(deviceSubjectOf(carol.publicKeyHex))).toBe(true)
})

it('gives the ledger other voters and their committee when three of four agree, and not before', async () => {
  const { a, b, m, members, more, others, seat, start, net, clock } = await openLog(BFT, 4), keys = more.map(k => k.publicKeyHex)
  await start({})
  for (const [i, r] of others.entries()) await seat(r, more[i]!)
  await net.settle()
  clock.t += 10
  const next = [...changeVoters(registers(a), keys), committee(keys)]
  await expect(a.propose(next)).rejects.toThrow('AUTHORITY_UNAUTHORIZED')
  const id = await m[0]!.propose(next)
  await net.settle()
  await expect(b.endorse(id)).rejects.toThrow('AUTHORITY_UNAUTHORIZED')
  await m[1]!.endorse(id)
  for (let i = 0; i < 2; i++) await net.settle()
  expect(ordering(a)).toEqual(members.map(k => k.publicKeyHex))
  clock.t += 10
  await m[2]!.endorse(id)
  for (let i = 0; i < 3; i++) await net.settle()
  for (const r of [a, b, ...m, ...others]) expect(ordering(r)).toEqual(keys)
  // The voters of before have no say any more, and the new ones do
  const back = [...changeVoters(registers(a), members.map(k => k.publicKeyHex))]
  await expect(m[0]!.propose(back)).rejects.toThrow('AUTHORITY_UNAUTHORIZED')
  await expect(others[0]!.propose(back)).resolves.toMatch(/^[0-9a-f]{64}$/)
})

/** The ledger's program bound again, with this changed in its config. */
const rebound = (l: LedgerSession, config: object) => { const b = registers(l).bindings.get('ledger')!
  return { relation: 'rebind', topic: 'ledger', module: b.module, exportName: b.exportName, imports: {}, builtins: b.builtins, config: { ...b.config as object, ...config }, from: { programHash: b.programHash, revision: b.revision } } as AuthorityAssertion }
const maxFuel = (l: LedgerSession) => (registers(l).bindings.get('ledger')!.config as { maxFuel: string }).maxFuel
const checkable = { holders: [], home: { logId: 'ab'.repeat(32), domainId: 'ledger' } }

it('lets no voter change unawares the rules by which vaults know the ledger, whatever else is in the proposal', async () => {
  const { a, m, members, start, net, clock } = await openLog(BFT, 4), same = committee(members.map(k => k.publicKeyHex))
  await start({}, m, [], { checkable })
  await net.settle()
  clock.t += 10
  const other = [same, rebound(a, { maxFuel: '5' })]
  expect([a.strandsVault(other), a.strandsVault([same, rebound(a, {})])]).toEqual([checkable.home, null])
  await expect(m[0]!.propose(other)).rejects.toThrow('VAULT_WOULD_CLOSE')
  const id = await m[0]!.propose(other, { closesVault: true })
  await net.settle()
  // Whoever is asked to agree is told as well
  await expect(m[1]!.endorse(id)).rejects.toThrow('VAULT_WOULD_CLOSE')
  for (const i of [1, 2]) { await m[i]!.endorse(id, { closesVault: true }); await net.settle(); clock.t += 10 }
  expect(maxFuel(a)).toBe('5')
})

it('does not carry out a change of rules proposed before vaults could know the ledger', async () => {
  const { a, m, start, net, clock } = await openLog(BFT)
  await start({})
  await net.settle()
  clock.t += 10
  const before = await m[0]!.propose([rebound(a, { maxFuel: '5' })]), opens = await m[0]!.propose([rebound(a, { checkable, maxFuel: '4000000' })])
  await net.settle()
  for (const i of [1, 2]) { await m[i]!.endorse(opens); await net.settle(); clock.t += 10 }
  await expect(m[1]!.endorse(before)).rejects.toThrow('VAULT_WOULD_CLOSE')
  await m[1]!.endorse(before, { closesVault: true })
  await net.settle()
  await expect(m[2]!.endorse(before, { closesVault: true })).rejects.toThrow('AUTHORITY_REBIND_STALE')
  expect(maxFuel(a)).toBe('4000000')
})
