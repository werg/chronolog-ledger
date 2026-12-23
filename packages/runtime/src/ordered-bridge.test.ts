import { expect, it } from 'vitest'
import { committeeConfigHash, committeeOf, equalBytes, toHex, type CommitteeConfig, type LedgerImport, type VersionedObject } from '@chronolog-ledger/core'
import { accountOf, asset, beginVault, Bridge, followHandover, freshOutput, keySigner, openPeer, openVault, payExit, signHandover, signTransition, vault as guard, type IntentPlan } from '@chronolog-ledger/kit'
import { bftPolicy, certificateSigners } from '@chronolog/peer-session'
import { certifyState, finalState, importOf, LEDGER_DOMAIN, signAttestation, type LedgerSession } from './index.js'
import { head, ONE, onceNo, openLog, OWNED, type Identity, type Member } from './ordered.fixture.js'
import { enter, genesisOf } from './testing.js'

type Log = Awaited<ReturnType<typeof openLog>>
let count = 0
/** `who` writes a plan on their replica of `log`; the outcome, and output 0 once it is accepted. */
async function write({ clock, ref, alice, a, b }: Log, who: Identity, plan: IntentPlan, others: readonly Identity[] = []) {
  const on = who === alice ? a : b, transition = signTransition({ ...ref, author: on.author }, { ...plan, once: { id: onceNo(++count), ...plan.once } }, [keySigner(who)], others.map(keySigner))
  const { outcome } = await enter(on, transition, { commandId: `w-${count}`, authorTimeMs: ++clock.t })
  return { outcome, made: () => freshOutput(transition.intent.body, 0) }
}
type Ref = Parameters<LedgerSession['object']>[0]
/** The keys that members attest with: those they order with. */
const keys = (members: readonly Member[]) => members.map(m => m.orders)
/** An object of the final state that `signers` sign, each what its own replica derived. */
async function prove(replicas: readonly LedgerSession[], signers: readonly Member[], ref: Ref): Promise<LedgerImport> {
  const committee = committeeOf(keys(signers)), views = await Promise.all(replicas.map(r => finalState(r, committee)))
  for (const v of views) expect(equalBytes(v!.attestation.domainStateRoot, views[0]!.attestation.domainStateRoot)).toBe(true)
  return importOf(replicas[0]!, certifyState(committee, views[0]!.attestation, signers.map((s, i) => signAttestation(s.orders, views[i]!.attestation))), views[0]!.state,
    { kind: 'object', object: (await replicas[0]!.object(ref))! })
}
const trust = (c: CommitteeConfig) => committeeConfigHash(c)

it('changes its committee on the log and for a vault on another ledger, which then pays on the word of the new one alone', async () => {
  const home = await openLog(ONE), away = await openLog(OWNED, 4), next = away.more, successors = away.others
  const [mine, bob] = [keySigner(home.alice).principalId, keySigner(away.bob).principalId], admin = keySigner(away.alice).principalId
  const usd = asset(home.ref, mine, { name: 'usd', supply: 'fixed' }), there = { ...away.ref, issuer: admin, name: 'usd from home' }
  await home.start(genesisOf({ programs: [guard], resources: [usd], accounts: [{ owner: mine, resourceId: usd.resourceId, amount: 1000n }] }))
  await away.start(genesisOf({ programs: [guard] }))
  const old = committeeOf(keys(away.members)), young = committeeOf(keys(next))
  const done = async (...of: Parameters<typeof write>) => { const w = await write(...of); expect(w.outcome).toBe('accepted'); return w.made() }
  const opened = await done(home, home.alice, openVault({ resourceId: usd.resourceId, away: there, trust: trust(old), limit: 500n, waitMs: 3_600_000n }, mine))
  const met = await done(away, away.alice, openPeer({ home: home.ref, trust: trust(committeeOf(keys(home.members))) }, admin))
  const vault = async (): Promise<VersionedObject> => (await home.a.object(opened))!, kept = async () => (await home.a.balances(accountOf(opened))).get(toHex(usd.resourceId))
  const bridge = new Bridge({ home: { ...home.ref, resourceId: usd.resourceId, vault: opened.objectId }, away: there, peer: met.objectId })
  await write(home, home.alice, beginVault(await vault(), bridge.claim.resourceId))
  await write(away, away.alice, { signers: [admin], programs: [bridge.policy.program] })
  await write(away, away.alice, { signers: [admin], definitions: [bridge.claim] })
  await away.net.settle()

  const sent = await write(home, home.alice, bridge.deposit(await vault(), { from: mine, to: bob, amount: 100n }))
  await home.net.settle()
  const arrival = await prove(home.m, home.members, sent.made())
  expect((await write(away, away.bob, bridge.receive((await away.b.object(met))!, arrival, bob))).outcome).toBe('accepted')

  // 1. The old committee settles, and signs who follows it, for this vault, with the last state it stands by. It signs no state after that
  await away.net.settle()
  const final = await finalState(away.a, old), { domainStateRoot: root, executedThroughMs: throughMs } = final!.attestation
  const hands = (era: bigint, by: readonly Identity[]) => signHandover(home.ref, { contract: opened.objectId, era, from: old, last: { root, throughMs }, to: young }, by.map(keySigner))
  // 2. That goes to the vault. The administrator of the other log, whom it orders by, can say no such thing
  expect((await write(home, home.alice, followHandover(await vault(), hands(0n, [away.alice]), mine), [away.alice])).outcome).toBe('predicate:rejected(1512)')
  expect((await write(home, home.alice, followHandover(await vault(), hands(0n, keys(away.members)), mine), keys(away.members))).outcome).toBe('accepted')
  // 3. The log names who orders the ledger from now on. The new members are seated before that
  for (const r of successors) await away.net.seat(r)
  const named = keys(next).map(k => k.publicKeyHex)
  expect(await away.nameOrderers(bftPolicy(named, { intervalMs: 0 }))).toMatchObject({ ok: true })
  for (let i = 0; i < 3; i++) await away.net.settle()
  for (const r of away.all) expect(r.session.finality(LEDGER_DOMAIN).sequence!.policy!.members).toEqual(named)

  // The old members leave. The new ones order an exit and sign the state with it
  for (const r of away.m) { await away.net.stop(r); away.net.cut(r) }
  const before = away.a.session.finality(LEDGER_DOMAIN).sequence!.height
  const exit = await write(away, away.bob, bridge.exit({ from: bob, to: mine, amount: 30n }))
  await away.net.settle()
  await away.net.run(60_000, () => away.a.session.finality(LEDGER_DOMAIN).sequence!.height > before)
  const { policy, height } = away.a.session.finality(LEDGER_DOMAIN).sequence!, last = away.a.session.sequenceCertificates(LEDGER_DOMAIN).find(c => c.batch.height === height)!
  expect(certificateSigners(policy!, last.proof).every(k => (named as readonly string[]).includes(k))).toBe(true)
  expect(new Set([away.a, away.b, ...successors].map(head)).size).toBe(1)
  // The same true state, signed by the old committee and by the new one
  expect((await write(home, home.alice, payExit(await vault(), await prove(successors, away.members, exit.made()), mine))).outcome).toBe('predicate:rejected(1508)')
  expect((await write(home, home.alice, payExit(await vault(), await prove(successors, next, exit.made()), mine))).outcome).toBe('accepted')
  await home.net.settle()
  expect(await kept()).toBe(70n)
}, 240_000)
