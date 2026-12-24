/**
 * An asset of one ledger used on another, brought back, kept while the other changes its committee, and
 * taken out when that one goes silent. Run with
 * `pnpm exec tsx examples/bridge-demo/bridge-demo.ts`.
 *
 * Trust model. Two page logs, each with its own ledger, its own members and its own committee of four
 * that makes the ledger final. Neither log's replicas hold the other log. What crosses over is kept in
 * a vault at home, and as much of a claim goes about on the other ledger. The vault names the other ledger's
 * committee, and what holds the claims there names home's, and that is all either believes: a state that members of
 * more than two thirds of the weight signed, and a row proven to be in it. The two parties carry the proofs themselves;
 * whoever carries one can neither change nor redirect it, and it works once.
 *
 * Apps on either ledger never wait: writes show at once there. Crossing over waits for the first
 * ledger's finality, since its committee signs only what is final.
 *
 * Another committee. An account on the other ledger says who signs for it, and its four members decide that, three of
 * them together. Alice carries what it says to the vault, which from then on believes the new committee
 * and not the old one. Bob, who owns the other log, has no say in it. (Who makes that log final is its
 * own authority's to say, and does not change here.)
 *
 * The way out. Bob starts closing the vault. An hour passes, nobody shows it
 * a later state than before, and he takes what he holds there out of the vault. The other ledger has no part in it.
 */
import { pathToFileURL } from 'node:url'
import { committeeOf, equalBytes, fromHex, sha256, utf8, type GenesisForm, type ImportedRow, type LedgerImport } from '@chronolog-ledger/core'
import {
  answerFor, asset, beginClaims, claimAsset, CLAIMS_KEY, ClaimsBook, closeVault, committeeRow, decide, deposit, depositRow, enterClaims, exitRow, followVault, group, handOver, isBridge, keySigner, leaveClaims,
  newAccount, newOnce, newVault, noteKey, pay, payExit, peerOf, rules, showState, signedBy, signTransition, takeClaim, VAULT_KEY, VaultBook, type IntentPlan, type LedgerTerms, type Thing,
} from '@chronolog-ledger/kit'
import {
  admitAs, certifyState, createLedgerLog, createLogIdentity, finalState, importOf, LEDGER_DOMAIN, LedgerSession, loadContract, loadLedgerProgram, openLedger, market, reconcilePeerSessions, signAttestation, type SettlementPolicy,
} from '@chronolog-ledger/runtime'
import { beginning, enter, genesisOf, give } from '@chronolog-ledger/runtime/testing'

function ensure(condition: unknown, message: string): asserts condition {
  if (!condition) throw new Error(message)
}
type LogIdentity = ReturnType<typeof createLogIdentity>
const identity = (seed: number): LogIdentity => createLogIdentity({ signingSeed: new Uint8Array(32).fill(seed) })
const membersFrom = (seed: number) => Array.from({ length: 4 }, (_, i) => identity(seed + i)), committeeFrom = (members: readonly LogIdentity[]) => committeeOf(members.map(keySigner))
const QUIET_MS = 1_000

/** One page log with a ledger, which goes by `clock` as the other one does, a replica for each of `parties` (the first owns the log), each committee member and each of those who `follow` them. */
async function demoLedger(clock: { t: number }, parties: readonly LogIdentity[], members: readonly LogIdentity[], follow: readonly LogIdentity[] = []) {
  const [owner, ...others] = parties
  const windows = { quietMs: QUIET_MS, intervalMs: 0 }, preset = market(members.map(m => ({ key: m.publicKeyHex })))
  const within = (policy: typeof preset.ledgerFinality) => ({ ...policy as SettlementPolicy & object, ...windows })
  const { genesis, entries } = createLedgerLog({ creator: owner!, createdAtMs: clock.t, finality: within(preset.finality), ledgerFinality: within(preset.ledgerFinality), initialAuthority: others.flatMap(o => admitAs(o.id, 'writer')) })
  const program = await loadLedgerProgram()
  const replicas = await Promise.all([...parties, ...members, ...follow].map(who => openLedger({ genesis, identity: who, now: () => clock.t, content: [program] })))
  const [first] = replicas as [LedgerSession]
  await give(first, entries)
  const ref: LedgerTerms = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, maxFuel: 10_000_000n }
  const sync = async (among = replicas) => {
    for (let round = 0; round < 2; round++) for (const r of among.slice(1)) await reconcilePeerSessions(first.session, r.session)
  }
  return {
    clock, ref, first, committee: committeeFrom(members), replicas, members, follow, sync,
    bind: async (start: GenesisForm) => {
      await first.bind(program, start)
      await sync()
    },
    /** `who` signs a plan and writes it on their own replica. `others` sign it, too. `attesting`: whose word on another ledger's state it brings. */
    async write(who: LogIdentity, plan: IntentPlan, commandId: string, others: readonly LogIdentity[] = [], attesting: readonly LogIdentity[] = []) {
      const on = replicas[parties.indexOf(who)]!, transition = signTransition({ ...ref, author: on.author }, { ...plan, once: { id: newOnce(undefined, clock.t), ...plan.once } }, [who, ...others].map(keySigner))
      clock.t += 10
      const { outcome } = await enter(on, transition, { commandId, authorTimeMs: clock.t, keys: [...others, ...attesting].map(o => o.publicKey) })
      // The parties see each other's writes at once; the committee only has to when it signs
      await sync(replicas.slice(0, parties.length))
      return { outcome, begun: () => beginning(transition) }
    },
    async state({ thing }: Thing, key: Uint8Array): Promise<Uint8Array> {
      const value = await first.state(thing, key)
      ensure(value, 'no such row')
      return value
    },
    balance: async (owner: Uint8Array, resourceId: Uint8Array): Promise<bigint> => (await first.read({ kind: 'balance', owner, resourceId }))[0],
    /** The committee's votes make everything so far final, and each of `signers` signs the state it folded itself. What is given back proves any row to be in it. */
    async signed(signers = members): Promise<(row: ImportedRow) => Promise<LedgerImport>> {
      await sync()
      for (const ms of [0, QUIET_MS + 10, 0]) {
        clock.t += ms
        for (const r of replicas) await r.session.publishVotes()
        await sync()
      }
      const signing = committeeFrom(signers), from = parties.length + (signers === follow ? members.length : 0)
      const views = await Promise.all(replicas.slice(from, from + signers.length).map(r => finalState(r, signing)))
      const [view] = views
      ensure(view, 'nothing is final')
      // Three of four signatures are enough; each member signs only what it derived itself
      const signatures = signers.slice(0, 3).map((m, i) => {
        ensure(views[i] && equalBytes(views[i].attestation.domainStateRoot, view.attestation.domainStateRoot), 'members disagree')
        return signAttestation(m, views[i].attestation)
      })
      const certified = certifyState(signing, view.attestation, signatures)
      return row => importOf(replicas[from]!, certified, view.state, row)
    },
    async prove(row: ImportedRow, signers = members): Promise<LedgerImport> { return (await this.signed(signers))(row) },
  }
}

const HOUR_MS = 3_600_000

const name = (what: string) => sha256(utf8(what))

export async function runBridgeDemo() {
  const alice = identity(1), bob = identity(2)
  const clock = { t: 100 }, home = await demoLedger(clock, [alice, bob], membersFrom(21)), away = await demoLedger(clock, [bob, alice], membersFrom(31), membersFrom(41))
  const [a, b] = [keySigner(alice).principalId, keySigner(bob).principalId], [vaults, claims, accounts] = [loadContract('vault'), loadContract('claims'), loadContract('account')]
  let written = 0
  const attesting = [home, away].flatMap(l => [...l.members, ...l.follow])
  const accepted = async (on: typeof home, who: LogIdentity, plan: IntentPlan, others: readonly LogIdentity[] = []) => {
    const done = await on.write(who, plan, `do-${written++}`, others, attesting)
    ensure(done.outcome === 'accepted', done.outcome)
    return done
  }

  // Two ledgers that are running, and neither knows of the other. Home has the money
  const usd = asset(home.ref, a, { name: 'usd', supply: 'fixed' })
  await home.bind(genesisOf({ programs: [vaults.bytes], assets: [usd], accounts: [{ owner: a, resourceId: usd.resourceId, amount: 1000n }] }))
  await away.bind(genesisOf({ programs: [claims.bytes, accounts.bytes] }))
  // The account that says who signs for the other ledger. Three of its four members decide
  const board = away.members.map(m => keySigner(m).principalId), voices = away.members.slice(0, 3), speaking = { signers: board.slice(0, 3) }
  const keeper = (await accepted(away, bob, { asks: [newAccount(accounts.id, rules(group(3, ...board)))], signers: [b] })).begun()
  // Each end is told of the other ledger and whom to believe about it. All claims there can ever be are made at once, for what holds them there
  const vault = (await accepted(home, alice, { asks: [newVault(vaults.id, { peer: peerOf(away.ref, signedBy(away.committee, keeper.thing)), asset: usd.resourceId, limit: 500n, waitMs: BigInt(HOUR_MS), founder: a })], signers: [a] })).begun()
  const claimed = claimAsset(away.ref, b, { name: 'usd from home', limit: 500n }), claim = claimed.resourceId
  const there = (await accepted(away, bob, beginClaims(claims.id, claimed, { peer: peerOf(home.ref, signedBy(home.committee)), vault: vault.thing }, b))).begun()
  const book = async () => VaultBook.decode(await home.state(vault, VAULT_KEY)), claimBook = async () => ClaimsBook.decode(await away.state(there, CLAIMS_KEY))
  await accepted(home, alice, answerFor(vault, await book(), { asset: claim, thing: there.thing }, { signers: [a] }))
  ensure(isBridge({ ...home.ref, vault: vault.thing, book: await book() }, { ...away.ref, claims: there.thing, book: await claimBook() }), 'the ends do not belong together')

  // Alice sends 100 to Bob on the other ledger; Bob carries the proof there and has them at once
  await accepted(home, alice, deposit(vault, await book(), { name: name('one'), from: a, to: b, amount: 100n }))
  const arrival = await home.prove(depositRow(vault.thing, name('one'), { to: b, back: a, amount: 100n }))
  await accepted(away, bob, enterClaims(there, await claimBook(), arrival))
  const again = await away.write(alice, enterClaims(there, await claimBook(), arrival), 'again', [], attesting)

  // Bob pays Alice 40 there; she sends them home and is paid out of the vault
  await accepted(away, bob, pay({ from: b, to: a, resourceId: claim, amount: 40n }))
  await accepted(away, alice, leaveClaims(there, await claimBook(), { name: name('two'), from: a, to: a, amount: 40n }))
  const back = await away.prove(exitRow(there.thing, name('two'), { to: a, amount: 40n }))
  await accepted(home, alice, payExit(vault, await book(), back))
  const kept = await home.balance(vault.thing, usd.resourceId), held = await away.balance(b, claim)

  // The other ledger gets a new committee: three of the old one decide that, and the last state the old one signs says so
  await accepted(away, alice, decide(keeper, speaking, handOver(committeeFrom(away.follow), 1n)), voices)
  await accepted(home, alice, followVault(vault, await book(), await away.prove(committeeRow(keeper.thing, await away.state(keeper, noteKey('committee'))))))
  // What the old one signs from now on is worth nothing here, though it is true; the new one's word is
  await accepted(away, bob, leaveClaims(there, await claimBook(), { name: name('three'), from: b, to: b, amount: 10n }))
  const more = exitRow(there.thing, name('three'), { to: b, amount: 10n })
  const former = await home.write(bob, payExit(vault, await book(), await away.prove(more)), 'former', [], attesting)
  await accepted(home, bob, payExit(vault, await book(), await away.prove(more, away.follow)))

  // The other ledger goes silent. Bob has its last signed state, which says he holds 50 there. A thing takes each proof once, so another one of the same state shows it first
  const silent = await away.signed(away.follow), last = await silent({ kind: 'account', principalId: b, resourceId: claim, balance: await away.balance(b, claim) })
  await accepted(home, bob, showState(vault, await book(), await silent({ kind: 'unused', actor: there.thing, importId: name('nothing') })))
  await accepted(home, bob, closeVault(vault, await book()))
  const early = await home.write(bob, takeClaim(vault, await book(), last, b, { signers: [b] }), 'early')
  home.clock.t += HOUR_MS
  await accepted(home, bob, takeClaim(vault, await book(), last, b, { signers: [b] }))

  return { home, away, vault, book: await book(), arrival, back, again: again.outcome, former: former.outcome, early: early.outcome, kept, claims: held,
    alice: await home.balance(a, usd.resourceId), bob: await home.balance(b, usd.resourceId), left: await home.balance(vault.thing, usd.resourceId) }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const run = await runBridgeDemo()
  console.log('100 sent away, 40 brought back. In the vault:', run.kept, 'claims away:', run.claims, 'the same proof again:', run.again)
  console.log('The other ledger changed its committee. An exit on the word of the old one:', run.former)
  console.log('The other ledger went silent. Taken out too early:', run.early, 'after an hour Bob has:', run.bob, 'left in the vault:', run.left)
  process.exit(0)
}
