import { expect, it } from 'vitest'
import { bftPolicy, deviceSubjectOf, type AuthorityAssertion } from '@chronolog/peer-session'
import { changeVoters, createLedgerLog, consensus, createLogIdentity, LEDGER_DOMAIN, VOTERS, votersNeeded, type LedgerSession } from './index.js'
import { BFT, openLog, TIMES } from './ordered.fixture.js'

const committee = (keys: readonly string[]): AuthorityAssertion => ({ relation: 'domain_finality', domain: LEDGER_DOMAIN, verifier: { verifier: 'bft-qc', policy: bftPolicy(keys, { intervalMs: 0 }) } })
const registers = (r: LedgerSession) => r.session.authority!.latest().registers
const ordering = (r: LedgerSession) => r.session.finality(LEDGER_DOMAIN).sequence!.policy!.members

it('takes more than two thirds', () => expect([1, 3, 4, 6, 7, 10].map(votersNeeded)).toEqual([1, 3, 3, 5, 5, 7]))

it('refuses a voter listed twice', () => {
  const [creator, ...rest] = Array.from({ length: 5 }, () => createLogIdentity()), keys = rest.map(k => k.publicKeyHex)
  expect(() => createLedgerLog({ creator: creator!, createdAtMs: 1, ...consensus(keys.map(key => ({ key })), TIMES), voters: [...keys, keys[0]!] })).toThrow('VOTERS_INVALID')
})

it('leaves an owner nothing to govern alone once the ledger is bound', async () => {
  const { a, alice, bob, members, more, start, net, clock } = await openLog(BFT, 4), keys = more.map(k => k.publicKeyHex)
  await start({})
  await net.settle()
  clock.t += 10
  expect(registers(a).quorum).toEqual({ gated: ['admit', 'bind', 'govern'], threshold: 3, approvers: VOTERS })
  const ledger = registers(a).bindings.get('ledger')!
  const own = { bind: { relation: 'bind', domain: LEDGER_DOMAIN, topic: 'ledger', module: ledger.module, exportName: 'default', imports: {}, builtins: ledger.builtins, initialState: {}, config: ledger.config } as AuthorityAssertion }
  const acts: readonly [string, AuthorityAssertion][] = [
    ['another committee', committee(keys)],
    ['another program', own.bind],
    ['no more voters', { relation: 'quorum', quorum: null }],
    ['itself as a voter', { relation: 'group_member', group: VOTERS, member: deviceSubjectOf(alice.publicKeyHex) }],
    ['fewer voters', { relation: 'group_member', group: VOTERS, member: deviceSubjectOf(members[0]!.publicKeyHex), remove: true }],
    ['a voter out of the log', { relation: 'revoke_device', principalHex: members[0]!.publicKeyHex }],
    ['a member who pays out of the log', { relation: 'revoke_device', principalHex: bob.publicKeyHex }],
  ]
  const refused: Record<string, string> = {}
  for (const [name, act] of acts) {
    const r = await a.session.submitAuthority([act])
    refused[name] = r.ok ? 'done' : r.code
  }
  expect(refused).toEqual(Object.fromEntries(acts.map(([name]) => [name, 'AUTHORITY_QUORUM_REQUIRED'])))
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
