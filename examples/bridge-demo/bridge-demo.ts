/**
 * An asset of one ledger used on another, brought back, kept while the other changes its committee, and
 * taken out when that one goes silent. Run with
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
 * Another committee. Three of the four who sign for the other ledger sign who follows them, for this
 * vault. Alice carries that there. The vault stays where it is and from then on believes the new committee
 * and not the old one. Bob, who owns the other log, has no say in it. (Who makes that log final is its
 * own authority's to say, and does not change here.)
 *
 * The way out. Bob starts closing the vault with the last state he knows. An hour passes, nobody shows
 * a later state, and he takes what he holds there out of the vault. The other ledger has no part in it.
 */
import { pathToFileURL } from 'node:url'
import { committeeConfigHash, committeeOf, equalBytes, fromHex, toHex, type AnchorPolicy, type GenesisForm, type ImportedRow, type LedgerImport, type VersionedObject } from '@chronolog-ledger/core'
import {
  accountOf, asset, beginVault, Bridge, followHandover, freshOutput, keySigner, newOnce, openPeer, openVault, pay, payExit, signHandover, signTransition, startClosing, takeClaim, vault as guard, type IntentPlan, type LedgerTerms,
} from '@chronolog-ledger/kit'
import {
  admitAs, certifyState, createLedgerLog, createLogIdentity, finalState, importOf, LEDGER_DOMAIN, LedgerSession, loadLedgerProgram, openLedger, market, reconcilePeerSessions, signAttestation,
} from '@chronolog-ledger/runtime'
import { enter, genesisOf } from '@chronolog-ledger/runtime/testing'

function ensure(condition: unknown, message: string): asserts condition {
  if (!condition) throw new Error(message)
}
type LogIdentity = ReturnType<typeof createLogIdentity>
const identity = (seed: number): LogIdentity => createLogIdentity({ signingSeed: new Uint8Array(32).fill(seed) })
const committeeFrom = (seed: number) => Array.from({ length: 4 }, (_, i) => identity(seed + i))
const SLACK_MS = 1_000

/** One page log with a ledger, which goes by `clock` as the other one does, a replica for each of `parties` (the first owns the log), each committee member and each of those who `follow` them. */
async function demoLedger(clock: { t: number }, parties: readonly LogIdentity[], members: readonly LogIdentity[], follow: readonly LogIdentity[] = []) {
  const [owner, ...others] = parties
  const windows = { slackMs: SLACK_MS, intervalMs: 0 }, preset = market(members.map(m => ({ key: m.publicKeyHex })))
  const finality = { ...preset.ledgerFinality as AnchorPolicy, ...windows } as AnchorPolicy
  const { genesis, facts } = createLedgerLog({ creator: owner!, createdAtMs: clock.t, finality: { ...preset.finality as AnchorPolicy, ...windows } as AnchorPolicy,
    ledgerFinality: finality, initialAuthority: others.flatMap(o => admitAs(o.id, 'writer')) })
  const program = await loadLedgerProgram()
  const replicas = await Promise.all([...parties, ...members, ...follow].map(who => openLedger({ genesis, identity: who, now: () => clock.t, content: [program] })))
  const [first] = replicas as [LedgerSession]
  await first.session.ingestPeerFacts('authority', facts)
  const ref: LedgerTerms = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, authorityCutMs: 0n, maxFuel: 10_000_000n }
  const sync = async (among = replicas) => {
    for (let round = 0; round < 2; round++) for (const r of among.slice(1)) await reconcilePeerSessions(first.session, r.session)
  }
  const committee = committeeOf(members)
  return {
    clock, ref, first, committee, replicas, members, follow, sync,
    bind: async (start: GenesisForm) => {
      await first.bind(program, start)
      await sync()
    },
    /** `who` signs a plan and writes it on their own replica. `others` signed statements in it. */
    async write(who: LogIdentity, plan: IntentPlan, commandId: string, others: readonly LogIdentity[] = []) {
      const on = replicas[parties.indexOf(who)]!, transition = signTransition({ ...ref, author: on.author }, { ...plan, once: { id: newOnce(undefined, clock.t), ...plan.once } }, [keySigner(who)], others.map(keySigner))
      clock.t += 10
      const result = await enter(on, transition, { commandId, authorTimeMs: clock.t })
      // The parties see each other's writes at once; the committee only has to when it signs
      await sync(replicas.slice(0, parties.length))
      return { ...result, output: (index: number) => freshOutput(transition.intent.body, index) }
    },
    async object(which: Parameters<LedgerSession['object']>[0]): Promise<VersionedObject> {
      const o = await first.object(which)
      ensure(o, 'no such object')
      return o
    },
    balance: async (owner: Uint8Array, resourceId: Uint8Array): Promise<bigint> => (await first.read({ kind: 'balance', owner, resourceId }))[0],
    /** The committee's anchors make everything so far final; each of `signers` signs the state it folded itself; `row` is proven to be in it. */
    async prove(row: () => Promise<ImportedRow>, signers = members): Promise<LedgerImport> {
      await sync()
      for (const ms of [0, SLACK_MS + 10, 0]) {
        clock.t += ms
        for (const r of replicas) await r.session.publishAnchors()
        await sync()
      }
      const signing = committeeOf(signers), from = parties.length + (signers === follow ? members.length : 0)
      const views = await Promise.all(replicas.slice(from, from + signers.length).map(r => finalState(r, signing)))
      const [view] = views
      ensure(view, 'nothing is final')
      // Three of four signatures are enough; each member signs only what it derived itself
      const signatures = signers.slice(0, 3).map((m, i) => {
        ensure(views[i] && equalBytes(views[i].attestation.domainStateRoot, view.attestation.domainStateRoot), 'members disagree')
        return signAttestation(m, views[i].attestation)
      })
      return importOf(replicas[from]!, certifyState(signing, view.attestation, signatures), view.state, await row())
    },
  }
}

const HOUR_MS = 3_600_000

export async function runBridgeDemo() {
  const alice = identity(1), bob = identity(2)
  const clock = { t: 100 }, home = await demoLedger(clock, [alice, bob], committeeFrom(21)), away = await demoLedger(clock, [bob, alice], committeeFrom(31), committeeFrom(41))
  const [a, b] = [keySigner(alice).principalId, keySigner(bob).principalId]
  const accepted = async (on: typeof home, who: LogIdentity, plan: IntentPlan, commandId: string, others: readonly LogIdentity[] = []) => {
    const done = await on.write(who, plan, commandId, others)
    ensure(done.outcome === 'accepted', done.outcome)
    return done
  }
  /** An object as it lies in a ledger, to prove it. */
  const object = (on: typeof home, which: Parameters<LedgerSession['object']>[0]) => async (): Promise<ImportedRow> => ({ kind: 'object', object: await on.object(which) })

  // Two ledgers that are running, and neither knows of the other. Home has the money
  const usd = asset(home.ref, a, { name: 'usd', supply: 'fixed' }), there = { ...away.ref, issuer: b, name: 'usd from home' }
  await home.bind(genesisOf({ programs: [guard], resources: [usd], accounts: [{ owner: a, resourceId: usd.resourceId, amount: 1000n }] }))
  await away.bind(genesisOf({ programs: [guard] }))
  // Each is told of the other and whom to believe about it: home by the vault, the other ledger by an object that stands for home
  const opened = await accepted(home, alice, openVault({ resourceId: usd.resourceId, away: there, trust: committeeConfigHash(away.committee), limit: 500n, waitMs: BigInt(HOUR_MS) }, a), 'open-1')
  const met = await accepted(away, bob, openPeer({ home: home.ref, trust: committeeConfigHash(home.committee) }, b), 'meet-1')
  const vaultRef = opened.output(0), vaultId = vaultRef.objectId, vault = () => home.object(vaultRef), peer = () => away.object(met.output(0))
  // Both ids make the claim: there is one for exactly this vault, and the other ledger learns it and its rules
  const bridge = new Bridge({ home: { ...home.ref, resourceId: usd.resourceId, vault: vaultId }, away: there, peer: met.output(0).objectId }), claim = bridge.claim.resourceId
  await accepted(home, alice, beginVault(await vault(), claim), 'begin-1')
  await accepted(away, bob, { signers: [b], programs: [bridge.policy.program] }, 'rules-1')
  await accepted(away, bob, { signers: [b], definitions: [bridge.claim] }, 'define-1')

  // Alice sends 100 to Bob on the other ledger; Bob carries the proof there and has them at once
  const sent = await accepted(home, alice, bridge.deposit(await vault(), { from: a, to: b, amount: 100n }), 'send-1')
  const arrival = await home.prove(object(home, sent.output(0)))
  await accepted(away, bob, bridge.receive(await peer(), arrival, b), 'receive-1')
  const again = await away.write(alice, bridge.receive(await peer(), arrival, a), 'receive-2')

  // Bob pays Alice 40 there; she sends them home and is paid out of the vault
  await accepted(away, bob, pay({ from: b, to: a, resourceId: claim, amount: 40n }), 'pay-1')
  const burned = await accepted(away, alice, bridge.exit({ from: a, to: a, amount: 40n }), 'exit-1')
  const back = await away.prove(object(away, burned.output(0)))
  await accepted(home, alice, payExit(await vault(), back, a), 'out-1')
  const kept = await home.balance(accountOf({ objectId: vaultId }), usd.resourceId), claims = await away.balance(b, claim)

  // The other ledger gets a new committee: three of the old one sign that, for this vault, and name the last state they stand by
  const { domainStateRoot: root, executedThroughMs: throughMs } = back.attestation
  const handover = signHandover(home.ref, { contract: vaultId, era: 0n, from: away.committee, last: { root, throughMs }, to: committeeOf(away.follow) }, away.members.slice(0, 3).map(keySigner))
  await accepted(home, alice, followHandover(await vault(), handover, a), 'follow-1', away.members)
  // What the old one signs from now on is worth nothing here, though it is true; the new one's word is
  const more = object(away, (await accepted(away, bob, bridge.exit({ from: b, to: b, amount: 10n }), 'exit-2')).output(0))
  const former = await home.write(bob, payExit(await vault(), await away.prove(more), b), 'out-2')
  await accepted(home, bob, payExit(await vault(), await away.prove(more, away.follow), b), 'out-3')

  // The other ledger goes silent. Bob has its last signed state, which says he holds 50 there
  const last = await away.prove(async () => ({ kind: 'account', principalId: b, resourceId: claim, balance: await away.balance(b, claim) }), away.follow)
  await accepted(home, bob, startClosing(await vault(), last, b, BigInt(home.clock.t + 10)), 'close-1')
  const early = await home.write(bob, takeClaim(await vault(), last, b), 'take-1')
  home.clock.t += HOUR_MS
  await accepted(home, bob, takeClaim(await vault(), last, b), 'take-2')

  return { bridge, home, away, vault: await vault(), arrival, back, again: again.outcome, former: former.outcome, early: early.outcome, kept, claims,
    alice: await home.balance(a, usd.resourceId), bob: await home.balance(b, usd.resourceId), left: await home.balance(accountOf({ objectId: vaultId }), usd.resourceId) }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const run = await runBridgeDemo()
  console.log('100 sent away, 40 brought back. In the vault:', run.kept, 'claims away:', run.claims, 'the same proof again:', run.again)
  console.log('The other ledger changed its committee. An exit on the word of the old one:', run.former)
  console.log('The other ledger went silent. Taken out too early:', run.early, 'after an hour Bob has:', run.bob, 'left in the vault:', run.left)
  process.exit(0)
}
