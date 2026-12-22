/**
 * An asset of one ledger used on another, brought back, and taken out when the other goes silent. Run with
 * `pnpm exec tsx examples/bridge-demo/bridge-demo.ts`.
 *
 * Trust model. Two page logs, each with its own ledger, its own members and its own committee of four
 * that makes the ledger final. Neither log's replicas hold the other log. What crosses over is kept in
 * a vault at home. The vault's terms name the other ledger's committee, and the claim's policy there
 * names home's, and that is all either believes: a state that members of more than two thirds of the
 * weight signed, and an object proven to be in it. The two parties carry the proofs themselves;
 * whoever carries one can neither change nor redirect it, and it works once.
 *
 * Apps on either ledger never wait: writes show at once there. Crossing over waits for the first
 * ledger's finality, since its committee signs only what is final.
 *
 * The way out. Bob starts closing the vault with the last state he knows. An hour passes, nobody shows
 * a later state, and he takes what he holds there out of the vault. The other ledger has no part in it.
 */
import { pathToFileURL } from 'node:url'
import { committeeConfigHash, committeeOf, equalBytes, fromHex, toHex, type AnchorPolicy, type LedgerImport, type VersionedObject } from '@chronolog-ledger/core'
import {
  accountOf, asset, Bridge, freshOutput, keySigner, openVault, pay, payExit, signTransition, startClosing, takeClaim, vault as guard, type IntentPlan, type LedgerRef,
} from '@chronolog-ledger/kit'
import { accountKey, proveBalance, proveObject, type CertifiedState, type LedgerGenesis, type LedgerState } from '@chronolog-ledger/ledger-program'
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
    bind: async (content: Omit<LedgerGenesis, 'logId' | 'domainId'>) => {
      await first.bind({ ...ref, ...content })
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
    async balance(principalId: Uint8Array, resourceId: Uint8Array): Promise<bigint> {
      return first.tables(await first.read()).accounts.get(accountKey(principalId, resourceId))?.balance ?? 0n
    },
    /** The committee's anchors make everything so far final; each member signs the state it folded itself; `open` proves one thing of it. */
    async prove(open: (state: LedgerState, certified: CertifiedState) => Promise<LedgerImport>): Promise<LedgerImport> {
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
      return await open(view.state, certifyState(committee, view.attestation, signatures))
    },
  }
}

const HOUR_MS = 3_600_000

export async function runBridgeDemo() {
  const alice = identity(1), bob = identity(2)
  const home = await demoLedger([alice, bob], committeeFrom(21)), away = await demoLedger([bob, alice], committeeFrom(31))
  const [a, b] = [keySigner(alice).principalId, keySigner(bob).principalId]
  const accepted = async (on: typeof home, who: LogIdentity, plan: IntentPlan, commandId: string) => {
    const done = await on.write(who, plan, commandId)
    ensure(done.outcome === 'accepted', done.detail ?? done.outcome)
    return done
  }
  const object = (id: Uint8Array) => (state: LedgerState, certified: CertifiedState) => proveObject(state, certified, id)

  // Home has the money. A vault there names the other ledger, whose log exists but holds no ledger yet
  const usd = asset(home.ref, a, { name: 'usd', supply: 'fixed' }), there = { ...away.ref, issuer: b, name: 'usd from home' }
  await home.bind({ programs: [guard], resources: [usd], accounts: [{ principalId: a, resourceId: usd.resourceId, amount: 1000n }] })
  const opened = await accepted(home, alice, openVault({ resourceId: usd.resourceId, away: there, trust: committeeConfigHash(away.committee), limit: 500n, waitMs: BigInt(HOUR_MS) }, a), 'open-1')
  const vaultId = opened.output(0).objectId, vault = () => home.object(vaultId)
  // The other ledger is then bound with a claim on exactly that vault
  const bridge = new Bridge({ home: { ...home.ref, resourceId: usd.resourceId, vault: vaultId }, away: there, trust: committeeConfigHash(home.committee) }), claim = bridge.claim.resourceId
  await away.bind({ programs: [guard, bridge.policy.program], resources: [bridge.claim] })

  // Alice sends 100 to Bob on the other ledger; Bob carries the proof there and has them at once
  const sent = await accepted(home, alice, bridge.deposit(await vault(), { from: a, to: b, amount: 100n }), 'send-1')
  const arrival = await home.prove(object(sent.output(0).objectId))
  await accepted(away, bob, bridge.receive(arrival, b), 'receive-1')
  const again = await away.write(alice, bridge.receive(arrival, a), 'receive-2')

  // Bob pays Alice 40 there; she sends them home and is paid out of the vault
  await accepted(away, bob, pay({ from: b, to: a, resourceId: claim, amount: 40n }), 'pay-1')
  const burned = await accepted(away, alice, bridge.exit({ from: a, to: a, amount: 40n }), 'exit-1')
  const back = await away.prove(object(burned.output(0).objectId))
  await accepted(home, alice, payExit(await vault(), back, a), 'out-1')
  const kept = await home.balance(accountOf({ objectId: vaultId }), usd.resourceId), claims = await away.balance(b, claim)

  // The other ledger goes silent. Bob has its last signed state, which says he holds 60 there
  const last = await away.prove((state, certified) => proveBalance(state, certified, b, claim))
  await accepted(home, bob, startClosing(await vault(), last, b, BigInt(home.clock.t + 10)), 'close-1')
  const early = await home.write(bob, takeClaim(await vault(), last, b), 'take-1')
  home.clock.t += HOUR_MS
  await accepted(home, bob, takeClaim(await vault(), last, b), 'take-2')

  return { bridge, home, away, vault: await vault(), arrival, back, again: again.outcome, early: early.outcome, kept, claims,
    alice: await home.balance(a, usd.resourceId), bob: await home.balance(b, usd.resourceId), left: await home.balance(accountOf({ objectId: vaultId }), usd.resourceId) }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const run = await runBridgeDemo()
  console.log('100 sent away, 40 brought back. In the vault:', run.kept, 'claims away:', run.claims, 'the same proof again:', run.again)
  console.log('The other ledger went silent. Taken out too early:', run.early, 'after an hour Bob has:', run.bob, 'left in the vault:', run.left)
  process.exit(0)
}
