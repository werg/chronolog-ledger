import { expect, it } from 'vitest'
import { committeeConfigHash, committeeOf, equalBytes, toHex, type CommitteeConfig, type LedgerImport } from '@chronolog-ledger/core'
import { accountOf, announceHandover, asset, Bridge, followHandover, freshOutput, HANDOVER_ROLE, keySigner, openVault, payExit, signTransition, vault as guard, type IntentPlan } from '@chronolog-ledger/kit'
import { proveObject } from '@chronolog-ledger/ledger-program'
import { bftPolicy, certificateSigners } from '@chronolog/peer-session'
import { certifyState, finalState, LEDGER_DOMAIN, signAttestation, type LedgerSession } from './index.js'
import { head, ONE, openLog, OWNED, type Identity } from './ordered.fixture.js'

type Log = Awaited<ReturnType<typeof openLog>>
let count = 0
/** `who` writes a plan on their replica of `log`; the outcome, and output 0 once it is accepted. */
async function write({ clock, ref, alice, a, b }: Log, who: Identity, plan: IntentPlan) {
  const transition = signTransition(ref, plan, [keySigner(who)])
  const { outcome } = await (who === alice ? a : b).submit(transition, { commandId: `w-${++count}`, authorTimeMs: ++clock.t })
  return { outcome, id: outcome === 'accepted' && plan.outputs?.length ? freshOutput(transition.intent.body, 0).objectId : new Uint8Array() }
}
/** The object `id` of the final state that `signers` sign, each what its own replica derived. */
async function prove(replicas: readonly LedgerSession[], signers: readonly Identity[], id: Uint8Array): Promise<LedgerImport> {
  const committee = committeeOf(signers), views = await Promise.all(replicas.map(r => finalState(r, committee)))
  for (const v of views) expect(equalBytes(v!.attestation.domainStateRoot, views[0]!.attestation.domainStateRoot)).toBe(true)
  return proveObject(views[0]!.state, certifyState(committee, views[0]!.attestation, signers.map((s, i) => signAttestation(s, views[i]!.attestation))), id)
}
const trust = (c: CommitteeConfig) => committeeConfigHash(c)

it('changes its committee on the log and for a vault on another ledger, which then pays on the word of the new one alone', async () => {
  const home = await openLog(ONE), away = await openLog(OWNED, 4), next = away.more, successors = away.others
  const [mine, bob] = [keySigner(home.alice).principalId, keySigner(away.bob).principalId], admin = keySigner(away.alice).principalId
  const usd = asset(home.ref, mine, { name: 'usd', supply: 'fixed' }), there = { ...away.ref, issuer: admin, name: 'usd from home' }
  await home.start({ programs: [guard], resources: [usd], accounts: [{ principalId: mine, resourceId: usd.resourceId, amount: 1000n }] })
  const old = committeeOf(away.members), young = committeeOf(next)
  const opened = await write(home, home.alice, openVault({ resourceId: usd.resourceId, away: there, trust: trust(old), limit: 500n, waitMs: 3_600_000n }, mine))
  const vault = async () => (await home.a.object(toHex(opened.id)))!, kept = async () => (await home.a.balances(toHex(accountOf(await vault())))).get(toHex(usd.resourceId))
  const bridge = new Bridge({ home: { ...home.ref, resourceId: usd.resourceId, vault: opened.id }, away: there, trust: trust(committeeOf(home.members)) })
  await away.start({ programs: [guard, bridge.policy.program], resources: [bridge.claim], objects: [bridge.peer] }, away.m, [HANDOVER_ROLE])

  const sent = await write(home, home.alice, bridge.deposit(await vault(), { from: mine, to: bob, amount: 100n }))
  await home.net.settle()
  const arrival = await prove(home.m, home.members, sent.id)
  expect((await write(away, away.bob, bridge.receive((await away.b.object(toHex(bridge.peer.objectId)))!, arrival, bob))).outcome).toBe('accepted')

  // 1. An administrator announces who follows, and the old committee settles and signs that. It signs no state after it
  const announced = await write(away, away.alice, announceHandover({ era: 0n, from: trust(old), to: trust(young) }, admin))
  expect(announced.outcome).toBe('accepted')
  await away.net.settle()
  const handover = await prove(away.m, away.members, announced.id)
  // 2. The proof goes to the vault
  expect((await write(home, home.alice, followHandover(await vault(), handover, mine))).outcome).toBe('accepted')
  // 3. The log names who orders the ledger from now on. The new members are seated before that
  for (const [i, r] of successors.entries()) await away.seat(r, next[i]!)
  const keys = next.map(k => k.publicKeyHex)
  expect(await away.a.session.submitAuthority([
    { relation: 'domain_finality', domain: LEDGER_DOMAIN, verifier: { verifier: 'bft-qc', policy: bftPolicy(keys, { intervalMs: 0 }) } },
  ])).toMatchObject({ ok: true })
  for (let i = 0; i < 3; i++) await away.net.settle()
  for (const r of away.all) expect(r.session.finality(LEDGER_DOMAIN).sequence!.policy!.members).toEqual(keys)

  // The old members leave. The new ones order an exit and sign the state with it
  for (const r of away.m) { await away.net.stop(r); away.net.cut(r) }
  const before = away.a.session.finality(LEDGER_DOMAIN).sequence!.height
  const exit = await write(away, away.bob, bridge.exit({ from: bob, to: mine, amount: 30n }))
  await away.net.settle()
  await away.net.run(60_000, () => away.a.session.finality(LEDGER_DOMAIN).sequence!.height > before)
  const { policy, height } = away.a.session.finality(LEDGER_DOMAIN).sequence!, last = away.a.session.sequenceCertificates(LEDGER_DOMAIN).find(c => c.batch.height === height)!
  expect(certificateSigners(policy!, last.proof).every(k => keys.includes(k))).toBe(true)
  expect(new Set([away.a, away.b, ...successors].map(head)).size).toBe(1)
  // The same true state, signed by the old committee and by the new one
  expect((await write(home, home.alice, payExit(await vault(), await prove(successors, away.members, exit.id), mine))).outcome).toBe('predicate:rejected(1508)')
  expect((await write(home, home.alice, payExit(await vault(), await prove(successors, next, exit.id), mine))).outcome).toBe('accepted')
  await home.net.settle()
  expect(await kept()).toBe(70n)
}, 240_000)
