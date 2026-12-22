/**
 * An asset of one ledger used on another, and brought back. Run with
 * `pnpm exec tsx examples/bridge-demo/bridge-demo.ts`.
 *
 * Trust model. Two page logs, each with its own ledger, its own members and its own committee of four
 * that makes the ledger final. Neither log's replicas hold the other log. Each ledger's signed config
 * names the other's committee (`sources`), and that is all it believes: a state that members of more
 * than two thirds of the weight signed, and an object proven to be in it. The two parties carry the
 * proofs themselves; whoever carries one can neither change nor redirect it, and it works once.
 *
 * Apps on either ledger never wait: writes show at once there. Crossing over waits for the first
 * ledger's finality, since its committee signs only what is final.
 */
import { pathToFileURL } from 'node:url'
import { committeeOf, equalBytes, fromHex, toHex, type AnchorPolicy, type CommitteeConfig, type ObjectImport, type ResourceEntry, type VersionedObject } from '@chronolog-ledger/core'
import { asset, Bridge, freshOutput, keySigner, NO_DATUM, signTransition, transfer, type IntentPlan, type LedgerRef } from '@chronolog-ledger/kit'
import { proveObject, type LedgerGenesis } from '@chronolog-ledger/ledger-program'
import {
  admitAs, certifyState, createLedgerLog, createLogIdentity, finalState, LEDGER_DOMAIN, LedgerSession, openLedger, market, reconcilePeerSessions, signAttestation,
} from '@chronolog-ledger/runtime'

function ensure(condition: unknown, message: string): asserts condition {
  if (!condition) throw new Error(message)
}
type LogIdentity = ReturnType<typeof createLogIdentity>
const identity = (seed: number): LogIdentity => createLogIdentity({ signingSeed: new Uint8Array(32).fill(seed) })
const committeeFrom = (seed: number) => Array.from({ length: 4 }, (_, i) => identity(seed + i))
const SLACK_MS = 1_000

/** One page log with a ledger, a replica for each of `parties` (the first owns the log) and each committee member. */
async function demoLedger(parties: readonly LogIdentity[], members: readonly LogIdentity[]) {
  const clock = { t: 100 }, [owner, ...others] = parties
  const windows = { slackMs: SLACK_MS, intervalMs: 0 }, preset = market(members.map(m => ({ key: m.publicKeyHex })))
  const finality = { ...preset.ledgerFinality as AnchorPolicy, ...windows } as AnchorPolicy
  const { genesis, facts } = createLedgerLog({ creator: owner!, createdAtMs: clock.t, finality: { ...preset.finality as AnchorPolicy, ...windows } as AnchorPolicy,
    ledgerFinality: finality, initialAuthority: others.flatMap(o => admitAs(o.publicKeyHex, 'writer')) })
  const replicas = await Promise.all([...parties, ...members].map(who => openLedger({ genesis, identity: who, now: () => clock.t })))
  const [first] = replicas as [LedgerSession]
  await first.session.ingestPeerFacts('authority', facts)
  const ref: LedgerRef = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 1n }
  const sync = async (among = replicas) => {
    for (let round = 0; round < 2; round++) for (const r of among.slice(1)) await reconcilePeerSessions(first.session, r.session)
  }
  const committee = committeeOf(members)
  return {
    clock, ref, first, committee, replicas, members, sync,
    bind: async (content: Omit<LedgerGenesis, 'logId' | 'domainId'>, source: { ref: LedgerRef; committee: CommitteeConfig }) => {
      await first.bind({ ...ref, ...content }, { config: first.config({ sources: [{ logId: toHex(source.ref.logId), domainId: source.ref.domainId,
        committee: source.committee.members.map(m => ({ key: toHex(m.pubKey), weight: m.weight.toString() })) }] }) })
      await sync()
    },
    /** `who` signs a plan and writes it on their own replica. */
    async write(who: LogIdentity, plan: IntentPlan, commandId: string) {
      const on = replicas[parties.indexOf(who)]!, transition = signTransition(ref, plan, [keySigner(who)])
      clock.t += 10
      const result = await on.submit(transition, { commandId, authorTimeMs: clock.t })
      // The parties see each other's writes at once; the committee only has to when it signs
      await sync(replicas.slice(0, parties.length))
      return { ...result, output: (index: number) => freshOutput(transition.intent.body, index) }
    },
    async object(id: Uint8Array): Promise<VersionedObject> {
      const o = await first.object(toHex(id))
      ensure(o, 'no such object')
      return o
    },
    /** The committee's anchors make everything so far final; each member signs the state it folded itself; one proof opens it. */
    async prove(objectId: Uint8Array): Promise<ObjectImport> {
      await sync()
      for (const ms of [0, SLACK_MS + 10, 0]) {
        clock.t += ms
        for (const r of replicas) await r.session.publishAnchors()
        await sync()
      }
      const views = await Promise.all(replicas.slice(parties.length).map(r => finalState(r, committee, finality)))
      const [view] = views
      ensure(view, 'nothing is final')
      // Three of four signatures are enough; each member signs only what it derived itself
      const signatures = members.slice(0, 3).map((m, i) => {
        ensure(views[i] && equalBytes(views[i].attestation.domainStateRoot, view.attestation.domainStateRoot), 'members disagree')
        return signAttestation(m, views[i].attestation)
      })
      return await proveObject(view.state, certifyState(committee, view.attestation, signatures), objectId)
    },
  }
}

export async function runBridgeDemo() {
  const alice = identity(1), bob = identity(2)
  const home = await demoLedger([alice, bob], committeeFrom(21)), away = await demoLedger([bob, alice], committeeFrom(31))
  const [a, b] = [keySigner(alice).principalId, keySigner(bob).principalId]
  const usd = asset(home.ref, a, { name: 'usd', supply: 'fixed' })
  // Both ledgers' ids are known before either is bound, so each can name the other
  const bridge = new Bridge({ home: { ...home.ref, resourceId: usd.resourceId }, away: { ...away.ref, issuer: b, name: 'usd from home' } })
  const $ = (amount: bigint): ResourceEntry => ({ resourceId: usd.resourceId, amount }), w = (amount: bigint): ResourceEntry => ({ resourceId: bridge.wrapped.resourceId, amount })
  const coin: VersionedObject = { objectId: new Uint8Array(32).fill(5), version: 0n, domainId: LEDGER_DOMAIN, ownership: { kind: 'ownedByPrincipal', principalId: a },
    resources: [$(1000n)], datum: NO_DATUM, capability: null, provenance: { originLogId: home.ref.logId, originDomainId: LEDGER_DOMAIN, createdTxId: new Uint8Array(32) } }
  await home.bind({ programs: [bridge.guard.program], resources: [usd], objects: [coin] }, away)
  await away.bind({ programs: [bridge.guard.program, bridge.policy.program], resources: [bridge.wrapped] }, home)

  // Alice sends 100 to Bob on the other ledger; Bob carries the proof there and has them at once
  const sent = await home.write(alice, bridge.send([coin], a, { to: b, amount: 100n }), 'send-1')
  ensure(sent.outcome === 'accepted', sent.detail ?? sent.outcome)
  const there = await home.prove(sent.output(0).objectId)
  const received = await away.write(bob, bridge.receive(there, b), 'receive-1')
  ensure(received.outcome === 'accepted', received.detail ?? received.outcome)
  const again = await away.write(alice, bridge.receive(there, a), 'receive-2')

  // Bob pays Alice 40 there; she sends them home and is paid out of the reserve
  const paid = await away.write(bob, transfer([await away.object(received.output(0).objectId)], b, a, w(40n)), 'pay-1')
  ensure(paid.outcome === 'accepted', paid.detail ?? paid.outcome)
  const burned = await away.write(alice, bridge.sendBack([await away.object(paid.output(0).objectId)], a, { to: a, amount: 40n }), 'back-1')
  ensure(burned.outcome === 'accepted', burned.detail ?? burned.outcome)
  const back = await away.prove(burned.output(0).objectId)
  const paidOut = await home.write(alice, bridge.payOut(back, [await home.object(sent.output(1).objectId)], a), 'out-1')
  ensure(paidOut.outcome === 'accepted', paidOut.detail ?? paidOut.outcome)

  const supply = async () => {
    const state = away.first.tables(await away.first.read())
    return state.supply.get(toHex(bridge.wrapped.resourceId))!.circulating
  }
  const reserve = bridge.reserveIn(await home.object(paidOut.output(1).objectId))
  return { bridge, home, away, there, back, again: again.outcome, paid: (await home.object(paidOut.output(0).objectId)), reserve, wrapped: await supply(), $ }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const run = await runBridgeDemo()
  console.log('100 sent away, 40 brought back. Reserve at home:', run.reserve, 'wrapped away:', run.wrapped, 'the same proof again:', run.again)
  process.exit(0)
}
