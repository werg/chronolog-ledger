import { expect, it } from 'vitest'
import { agree, bftPolicy, deviceSubjectOf, inviteIdOf, onlyHere, signInviteRedeem, type AuthorityAssertion } from '@chronolog/peer-session'
import { BookConfig, rulesHash } from '@chronolog-ledger/core'
import { asset, keySigner, pay, type IntentPlan } from '@chronolog-ledger/kit'
import { changeVoters, createLedgerLog, createLogIdentity, governedBy, handToVoters, LEDGER_DOMAIN, NOTICE_MS, NoticeWatch, openLedger, members, runMember, type LedgerSession } from './index.js'
import { compare } from './foretell.js'
import { BFT, onceNo, openLog, setup, type Member } from './ordered.fixture.js'
import { enter, genesisOf, signed } from './testing.js'

const committee = (who: readonly Member[]) => ({ [LEDGER_DOMAIN]: bftPolicy(who.map(k => k.orders.publicKeyHex), { intervalMs: 0 }) })
const ids = (who: readonly { readonly id: string }[]) => who.map(k => k.id)
const registers = (r: LedgerSession) => r.session.authority!.latest().registers
const ordering = (r: LedgerSession) => r.session.finality(LEDGER_DOMAIN).sequence!.policy!.members
const keys = (who: readonly Member[]) => who.map(k => k.orders.publicKeyHex)

it('refuses a voter listed twice', async () => {
  const four = Array.from({ length: 4 }, () => createLogIdentity()), creator = four[0]!, twice = [...ids(four), creator.id]
  expect(() => createLedgerLog({ creator, createdAtMs: 1, ...members({ one: creator.publicKeyHex }), signers: governedBy(twice) })).toThrow('VOTERS_INVALID')
  const { a } = await openLog(BFT)
  expect(() => changeVoters(registers(a), twice)).toThrow('VOTERS_INVALID')
})

it('leaves an owner nothing to govern alone once the ledger is bound, and no payment to stop', async () => {
  const { a, b, alice, bob, members, more, net, clock, send, says } = await setup(BFT, undefined, 4)
  await net.settle()
  clock.t += 10
  const voters = agree({ of: ['@signers'], need: 'signers' })
  expect([...registers(a).rules.values()].map(({ at, may, ways }) => ({ at, may, ways }))).toEqual([{ at: '/', may: ['bind', 'govern', 'seal'], ways: [voters] }, { at: '/', may: ['admit', 'moderate'], ways: [voters] }])
  const [rules, people] = [...registers(a).rules.keys()]
  expect(registers(a).signers).toMatchObject({ need: 3, devices: Object.fromEntries(ids(members).map(id => [id, 0])) })
  const takes = (key: string, role: string, target = 'page'): AuthorityAssertion => ({ relation: 'revoke_grant', subject: deviceSubjectOf(key), role, target })
  const waiting = await send(a, 5n)
  const acts: readonly [string, AuthorityAssertion][] = [
    ['another program', await a.change({})],
    ['no more voters for the rules', { relation: 'end', id: rules! }],
    ['no more voters for who is here', { relation: 'end', id: people! }],
    ['the owner beside the voters', { relation: 'rule', at: '/', may: ['govern'], ways: ['here'], instead: rules! }],
    ['a voter out of the log', { relation: 'revoke_device', principalHex: members[0]!.id }],
    ['a member who pays out of the log', { relation: 'revoke_device', principalHex: bob.id }],
    ['a payer banned', { relation: 'ban', subject: deviceSubjectOf(bob.id), banned: true }],
    ['a voter banned', { relation: 'ban', subject: deviceSubjectOf(members[0]!.id), banned: true }],
    ['a payer who may not write', takes(bob.id, 'writer')],
    ['a voter who may not write', takes(members[0]!.id, 'writer')],
    ['a newcomer who writes', { relation: 'grant', subject: deviceSubjectOf(more[0]!.id), role: 'admin', target: `topic:${LEDGER_DOMAIN}` }],
    ['a role with more in it', { relation: 'role', name: 'writer', label: 'Can edit', caps: ['read'] }],
    ['writing cut off below the page', { relation: 'rule', ...onlyHere(LEDGER_DOMAIN) }],
    ['the rules frozen', { relation: 'rule', at: '/', may: ['govern'], ways: [] }],
    ['who may write frozen', { relation: 'rule', at: '/', may: ['admit'], ways: [] }],
    ['the program frozen', { relation: 'rule', at: LEDGER_DOMAIN, may: ['rebind'], ways: [] }],
    ['rights from another log', { relation: 'source', name: 'home', rule: { of: [new Uint8Array(32).fill(1), 'authority'], at: [['seats'], ['audience']], need: null, who: null, sample: null, old: null, age: null, stronger: 'follow', from: null } }],
    ['whose word a vault goes by', a.sourceAct('away', { logId: '01'.repeat(32) })],
    ['who reads a branch', { relation: 'branch_policy', branch: 'main', policy: null }],
    ['limits on guests', { relation: 'settings', topic: LEDGER_DOMAIN, limits: { guests: null } }],
    ['recovery of a key', { relation: 'guardians', guardians: null }],
    ['the default role', { relation: 'default_role', role: 'reader' }],
  ]
  const refused: Record<string, string> = {}
  for (const [name, act] of acts) {
    const r = await a.session.submitAuthority([act])
    refused[name] = r.ok ? 'done' : r.code === 'AUTHORITY_RULE_ASKS' ? r.code : `${r.code}: ${r.reason}`
  }
  expect(refused).toEqual(Object.fromEntries(acts.map(([name]) => [name, 'AUTHORITY_RULE_ASKS'])))
  // Nor does it get another committee, itself among the voters, or fewer of them
  for (const step of [changeVoters(registers(a), ids(members), committee(more)), changeVoters(registers(a), [alice.id, ...ids(members)]), changeVoters(registers(a), ids(members.slice(1)))])
    await expect(a.proposeStep(step)).rejects.toMatchObject({ code: 'SIGNERS_UNAUTHORIZED' })
  for (let i = 0; i < 3; i++) await net.settle()
  expect(says(b, waiting.factId)).toEqual([['final', 'accepted']])
})

it('has the voters say whose word a vault goes by, and no one of them alone', async () => {
  const { a, b, m, net, clock } = await setup(BFT)
  await net.settle()
  const from = { logId: '01'.repeat(32) }, goesBy = () => [a, b, ...m].map(r => registers(r).domainSources.size)
  for (const r of [a, b, m[0]!]) {
    clock.t += 10
    await expect(r.setSource('away', from)).rejects.toMatchObject({ code: expect.stringMatching(r === a ? /^AUTHORITY_RULE_ASKS$/u : /^AUTHORITY_/u) })
  }
  const id = await m[0]!.propose([m[0]!.sourceAct('away', from)])
  for (const r of m.slice(1, 3)) {
    await net.settle()
    expect(goesBy().every(n => n === 0)).toBe(true)
    clock.t += 10
    await r.endorse(id)
  }
  await net.settle()
  expect(goesBy().every(n => n === 1)).toBe(true)
  // Nor can the owner take it back, or put another in its place
  for (const to of [null, { logId: '02'.repeat(32) }]) { clock.t += 10; await expect(a.setSource('away', to)).rejects.toMatchObject({ code: 'AUTHORITY_RULE_ASKS' }) }
})

it('takes in a newcomer by an invitation the voters agreed to, and the newcomer pays', async () => {
  const { a, b, m, net, clock, send, coin, ref, genesis, balance, to } = await setup(BFT)
  await net.settle()
  clock.t += 10
  const seed = crypto.getRandomValues(new Uint8Array(32)), publicKeyHex = createLogIdentity({ signingSeed: seed }).publicKeyHex
  const invite = { relation: 'invite', publicKeyHex, role: 'writer', maxUses: 100, expiresAtMs: clock.t + 1_000_000 } as const
  expect(await a.session.submitAuthority([invite])).toMatchObject({ ok: false, code: 'AUTHORITY_RULE_ASKS' })
  const id = await m[0]!.propose([invite])
  for (const r of m.slice(1, 3)) { await net.settle(); await r.endorse(id) }
  await net.settle()
  clock.t += 10

  const carol = createLogIdentity(), key = keySigner(carol), c = await openLedger({ genesis, identity: carol, now: clock.now })
  net.linkAll(c, a, b, ...m)
  await net.exchange()
  const inviteId = inviteIdOf(publicKeyHex)
  expect(await c.session.submitAuthority([{ relation: 'redeem', inviteId, signatureHex: signInviteRedeem(seed, { logId: genesis.logId, inviteId, deviceHex: carol.id }) }])).toMatchObject({ ok: true })
  await net.settle()
  await send(a, 10n, key.principalId)
  for (let i = 0; i < 2; i++) await net.settle()
  clock.t += 10
  const paid = await enter(c, await signed(c, { ...pay({ from: key.principalId, to, resourceId: coin.resourceId, amount: 4n }), once: { id: onceNo(900) } }, [key]), { commandId: 'carol-1', authorTimeMs: ++clock.t })
  for (let i = 0; i < 3; i++) await net.settle()
  expect([a, b, c, ...m].map(r => [r.status(paid.factId), r.outcome(paid.factId)])).toEqual(Array(7).fill(['final', 'accepted']))
  expect(await balance(b, to)).toBe(4n)
  // Nor does an owner alone keep the next ones out
  expect(await a.session.submitAuthority([{ relation: 'revoke_invite', inviteId }])).toMatchObject({ ok: false, code: 'AUTHORITY_RULE_ASKS' })
  expect(c.session.authority!.latest().registers.devices.has(carol.id)).toBe(true)
})

it('gives the ledger other voters and their committee in one step when three of four agree, and not before', async () => {
  const { a, b, m, members, more, others, start, net, clock } = await openLog(BFT, 4)
  await start({})
  await net.settle()
  clock.t += 10
  const next = changeVoters(registers(a), ids(more), committee(more))
  await expect(a.proposeStep(next)).rejects.toMatchObject({ code: 'SIGNERS_UNAUTHORIZED' })
  const id = await m[0]!.proposeStep(next)
  await net.settle()
  await expect(b.endorse(id)).rejects.toMatchObject({ code: 'SIGNERS_UNAUTHORIZED' })
  await m[1]!.endorse(id)
  for (let i = 0; i < 2; i++) await net.settle()
  expect([ordering(a), Object.keys(registers(a).signers.devices).sort()]).toEqual([keys(members), ids(members).sort()])
  clock.t += 10
  await m[2]!.endorse(id)
  for (const r of others) await net.seat(r)
  for (let i = 0; i < 3; i++) await net.settle()
  for (const r of [a, b, ...m, ...others]) expect([ordering(r), Object.keys(registers(r).signers.devices).sort()]).toEqual([keys(more), ids(more).sort()])
  // Whoever signs the state's roots and closes the authority went with them. What else is on the log is its owners' to close (`members`)
  const theirs = [...registers(a).signerLists].filter(([name]) => name !== 'closings:/')
  expect(theirs.map(([name]) => name)).toEqual(expect.arrayContaining(['closings', 'roots']))
  for (const [, list] of theirs) expect([list.need, Object.keys(list.signers).sort()]).toEqual([3, ids(more).sort()])
  // The voters of before have no say any more, and the new ones do
  const back = changeVoters(registers(a), ids(members)), reader: AuthorityAssertion = { relation: 'default_role', role: 'reader' }
  await expect(m[0]!.proposeStep(back)).rejects.toMatchObject({ code: 'SIGNERS_UNAUTHORIZED' })
  // Anybody here may propose, and it is theirs alone who vote now
  const asked = await m[0]!.propose([reader])
  for (const r of m.slice(1, 4)) { await net.settle(); await expect(r.endorse(asked)).rejects.toMatchObject({ code: 'AUTHORITY_UNAUTHORIZED' }) }
  expect(Object.keys(registers(m[0]!).proposals.get(asked)!.voices)).toEqual([])
  await expect(others[0]!.proposeStep(back)).resolves.toMatch(/^[0-9a-f]{64}$/)
  for (const r of others.slice(0, 3)) { await net.settle(); await r.endorse(asked) }
  expect(registers(others[2]!).proposals.has(asked)).toBe(false)
})

/** The ledger's rules changed in this. */
const rebound = (l: LedgerSession, config: Parameters<LedgerSession['change']>[0]['config']) => l.change({ config: config! })
const maxFuel = (l: LedgerSession) => l.config.maxFuel
const home = { logId: new Uint8Array(32).fill(0xab), domainId: 'ledger', source: null }

it('lets no voter change unawares the rules by which vaults know the ledger, whatever else is in the proposal', async () => {
  const { a, m, start, net, clock } = await openLog(BFT, 4), same: AuthorityAssertion = { relation: 'default_role', role: 'reader' }
  await start({}, m, { home })
  await net.settle()
  clock.t += 10
  const other = [same, await rebound(a, { bookMaxFuel: 5n })]
  // The rules above the money book are no concern of a vault
  expect([a.strandsVault(other), a.strandsVault([same, await rebound(a, { maxFuel: 5n })])]).toEqual([home, null])
  await expect(m[0]!.propose(other)).rejects.toThrow('VAULT_WOULD_CLOSE')
  const id = await m[0]!.propose(other, { closesVault: true })
  await net.settle()
  // Whoever is asked to agree is told as well
  await expect(m[1]!.endorse(id)).rejects.toThrow('VAULT_WOULD_CLOSE')
  for (const i of [1, 2]) { await m[i]!.endorse(id, { closesVault: true }); await net.settle(); clock.t += 10 }
  expect(BookConfig.decode(a.config.bookConfig).maxFuel).toBe(5n)
})

it('does not carry out a change of rules proposed before vaults could know the ledger', async () => {
  const { a, m, start, net, clock } = await openLog(BFT)
  await start({})
  await net.settle()
  clock.t += 10
  const before = await m[0]!.propose([await rebound(a, { maxFuel: 5n })]), opens = await m[0]!.propose([await rebound(a, { home, maxFuel: 200_000n })])
  await net.settle()
  for (const i of [1, 2]) { await m[i]!.endorse(opens); await net.settle(); clock.t += 10 }
  await expect(m[1]!.endorse(before)).rejects.toThrow('VAULT_WOULD_CLOSE')
  await m[1]!.endorse(before, { closesVault: true })
  await net.settle()
  await expect(m[2]!.endorse(before, { closesVault: true })).rejects.toThrow('AUTHORITY_REBIND_STALE')
  expect(maxFuel(a)).toBe(200_000n)
})

/** Three of four voters agree to these acts. */
const decide = async (m: readonly LedgerSession[], net: { settle(): Promise<unknown> }, acts: readonly AuthorityAssertion[]) => {
  const id = await m[0]!.propose(acts)
  for (const r of m.slice(1, 3)) { await net.settle(); await r.endorse(id) }
  await net.settle()
  return id
}
const DAY = 86_400_000

it('has a change of the rules wait where voters govern, 14 days if nothing else was said, and a member\'s device carry it out', async () => {
  const { a, b, m, start, net, clock } = await openLog(BFT)
  expect(handToVoters(registers(a)).map(act => act.relation === 'rule' && [act.may, act.ways])).toEqual([
    [['bind', 'govern', 'seal'], [agree({ of: ['@signers'], need: 'signers', waitMs: NOTICE_MS })]], [['admit', 'moderate'], [agree({ of: ['@signers'], need: 'signers' })]]])
  await start({}, m, {}, 3 * DAY)
  await net.settle()
  clock.t += 10
  expect(b.rulesStand).toEqual({ decides: 'voters', noticeMs: 3 * DAY, waiting: [] })
  const was = maxFuel(b), name = b.rulesName, id = await decide(m, net, [await rebound(a, { maxFuel: 5n })]), [waits] = b.rulesStand.waiting
  expect([waits!.id, waits!.dueMs - waits!.decidedMs, maxFuel(b), b.rulesName === name]).toEqual([id, 3 * DAY, was, true])
  // Not a moment sooner, whoever asks
  clock.t = waits!.dueMs - 1
  await expect(b.carryOut(id)).rejects.toMatchObject({ code: 'AUTHORITY_PROPOSAL_WAITS' })
  const stop = runMember(m[3]!, { now: clock.now })
  clock.t = waits!.dueMs + 1
  await net.settle()
  await expect.poll(async () => { await net.settle(); return [maxFuel(b), b.rulesStand.waiting.length] }, { timeout: 10_000 }).toEqual([5n, 0])
  await stop()
  expect(b.rulesName).not.toBe(name)
})

it('has a shorter notice wait for the longer one, and a change decided no longer once too few agree', async () => {
  const { a, b, m, start, net, clock } = await openLog(BFT)
  await start({}, m, {}, 3 * DAY)
  await net.settle()
  clock.t += 10
  const [rules] = [...registers(a).rules.keys()], hasty: AuthorityAssertion = { relation: 'rule', at: '/', may: ['bind', 'govern', 'seal'], ways: [agree({ of: ['@signers'], need: 'signers' })], instead: rules! }
  const shorter = await decide(m, net, [hasty]), other = await decide(m, net, [await rebound(a, { maxFuel: 5n })])
  expect(b.rulesStand.waiting.map(c => [c.id, c.noticeMs])).toEqual([[shorter, 0], [other, undefined]])
  // Whoever made a proposal can't take back alone what the voters decided
  expect(await m[0]!.session.submitAuthority([{ relation: 'withdraw_proposal', proposalId: shorter }])).toMatchObject({ ok: false })
  clock.t = b.rulesStand.waiting[0]!.dueMs - 1_000
  await m[1]!.withdraw(shorter)
  await net.settle()
  expect([b.rulesStand.waiting.map(c => c.id), b.rulesStand.noticeMs]).toEqual([[other], 3 * DAY])
  // One that is only proposed goes at the word of whoever proposed it
  const only = await m[0]!.propose([hasty])
  await m[0]!.withdraw(only)
  expect(registers(m[0]!).proposals.has(only)).toBe(false)
  // Whoever takes their place has the whole notice again
  await net.settle()
  await m[3]!.endorse(shorter)
  await net.settle()
  const [, anew] = b.rulesStand.waiting
  expect([anew!.id, anew!.decidedMs > clock.t - DAY, anew!.dueMs - anew!.decidedMs]).toEqual([shorter, true, 3 * DAY])
})

it('tells what a change that waits makes of what is still open here, by trying it under both rules', async () => {
  const { a, b, m, alice, bob, start, net, clock, ref } = await openLog(BFT), [from, to] = [keySigner(alice), keySigner(bob)], coin = asset(ref, from.principalId, { name: 'coin', supply: 'fixed' })
  await start(genesisOf({ assets: [coin], accounts: [{ owner: from.principalId, resourceId: coin.resourceId, amount: 100n }] }), m, {}, 3 * DAY)
  await net.settle()
  clock.t += 10
  let n = 0
  /** Signed by Alice, and entered by Bob whenever he likes. */
  const open = (more: Partial<IntentPlan> = {}, amount = 7n) =>
    signed(b, { ...pay({ from: from.principalId, to: to.principalId, resourceId: coin.resourceId, amount }), once: { id: onceNo(++n) }, ...more }, [from])
  const decided = async (config: NonNullable<Parameters<LedgerSession['change']>[0]['config']>) => { const id = await decide(m, net, [await rebound(a, config)]); clock.t += 10; return b.rulesStand.waiting.find(c => c.id === id)! }
  const closed = await decided({ maxFuel: 700_000n }), tight = await decided({ maxFuel: 5n }), named = rulesHash(b.rules)
  const all = [await open(), await open({ validUntilMs: BigInt(clock.t) + 60_000n }), await open({ rules: named }), await open({}, 101n)]
  const [plain, short, bound, much] = [{ kind: 'same' }, { kind: 'over' }, { kind: 'refused', code: 'intent:other_rules' }, { kind: 'untried', code: 'deal:too_little' }]
  // Room for less work, but enough: nothing changes for a payment, unless it named the rules it is good under
  expect(await b.foretell(closed, all, [from.publicKey])).toEqual([plain, short, bound, much])
  // No room for the work of any transaction
  expect(await b.foretell(tight, all, [from.publicKey])).toEqual([{ kind: 'refused', code: expect.stringMatching(/^[a-z]+:[a-z_]+$/u) }, short, bound, much])
  // What else voters decide is no change of what a transaction does
  expect(await b.foretell({ ...closed, assertions: [{ relation: 'default_role', role: 'reader' }] }, all.slice(0, 2))).toEqual([plain, short])
  // It was only tried: nothing was entered, and once the change holds it comes as it said
  expect(await b.balances(to.principalId)).toEqual(new Map())
  clock.t = tight.dueMs + 1
  await b.carryOut(closed.id)
  await net.settle()
  expect([(await enter(b, all[0]!, { commandId: 'plain', keys: [from.publicKey] })).outcome, (await enter(b, all[2]!, { commandId: 'bound', keys: [from.publicKey] })).outcome]).toEqual(['accepted', 'intent:other_rules'])
})

it('says that rules make something else of it when somebody would end up with something else', async () => {
  const was = { code: 'accepted', found: ['7n', 'null'] }, then = (code: string, ...found: string[]) => compare(was, async () => ({ code, found }))
  expect([await then('accepted', '7n', 'null'), await then('accepted', '6n', 'null'), await then('accepted', '7n'), await then('no:4')]).toEqual([{ kind: 'same' }, { kind: 'other' }, { kind: 'other' }, { kind: 'refused', code: 'no:4' }])
})

it('tells by its own clock when rules hold that it saw wait for less than was promised', () => {
  const change = { id: 'c', assertions: [], decidedMs: 1_000, dueMs: 1_000 + DAY }, stand = (...waiting: (typeof change)[]) => ({ decides: 'voters' as const, noticeMs: DAY, waiting })
  /** What a device open since `since` says, if it sees the change from `seen` on and the new rules at `holds`. */
  const says = (since: number, seen: number | null, holds: number, rules = 'new') => {
    const watch = new NoticeWatch(since)
    expect(watch.look('old', stand(), since)).toBeNull()
    if (seen !== null) expect(watch.look('old', stand(change), seen)).toBeNull()
    return watch.look(rules, stand(), holds)
  }
  expect(says(0, 1_500, 1_000 + DAY)).toBeNull()
  // Kept back for half a day, and never shown at all
  expect(says(0, DAY / 2, 1_000 + DAY)).toEqual({ promisedMs: DAY, seenMs: DAY / 2 + 1_000, open: true })
  expect(says(0, null, 1_000 + DAY)).toEqual({ promisedMs: DAY, seenMs: 0, open: true })
  // Whoever was away blames nobody, and a change that was withdrawn is none
  expect(says(DAY / 2, DAY / 2 + 5, 1_000 + DAY)).toMatchObject({ open: false })
  expect(says(0, DAY / 2, 1_000 + DAY, 'old')).toBeNull()
})
