/**
 * An asset of one ledger used on another, brought back, and taken out when the other goes silent,
 * using Chronolog's checked `shown` rows (`docs/SHOWN.md`). Run with
 * `pnpm exec tsx examples/bridge-demo/bridge-demo.ts`.
 *
 * Trust model. Two page logs, each with its own ledger and its own members. Neither log's replicas hold the
 * other log. Each ledger configures the other as a Chronolog source (`setSource`, with `stronger: 'stop'`
 * by default for vaults). What crosses over is kept in a vault at home, and as much of a claim goes about
 * on the other ledger. Chronolog verifies the other log's steps, votes, Merkle proofs, and once-marks before
 * either ledger's contract runs.
 *
 * The way out. Bob starts closing the vault. An hour passes, nobody shows it a later state than before, and
 * he takes what he holds there out of the vault (`of: null` against the last known root). The other ledger
 * has no part in it.
 */
import { pathToFileURL } from 'node:url'
import { fromHex, sha256, toHex, utf8, type GenesisForm, type LogIdentity } from '@chronolog-ledger/core'
import {
  answerFor, asset, beginClaims, claimAsset, claimBalancePath, CLAIMS_KEY, ClaimsBook, closeVault, deposit, depositRowPath, enterClaims, exitRowPath, isBridge, keySigner, leaveClaims,
  newOnce, newVault, pay, payExit, peerOf, showState, signTransition, sourceBy, takeClaim, VAULT_KEY, VaultBook, type IntentPlan, type LedgerTerms, type Thing,
} from '@chronolog-ledger/kit'
import {
  admitAs, createLedgerLog, createLogIdentity, LEDGER_DOMAIN, LedgerSession, loadContract, loadLedgerProgram, openLedger, members as validatedBy, reconcilePeerSessions, showsOf, type SettlementPolicy,
} from '@chronolog-ledger/runtime'
import { beginning, enter, genesisOf, give } from '@chronolog-ledger/runtime/testing'
import type { LogSession } from '@chronolog/peer-session'
import type { ShownWithKeys } from '@chronolog/peer-session/log-service'
type ShowRow = Parameters<LogSession['showRows']>[2][number]

function ensure(condition: unknown, message: string): asserts condition {
  if (!condition) throw new Error(message)
}
const identity = (seed: number): LogIdentity => createLogIdentity({ signingSeed: new Uint8Array(32).fill(seed) })
const membersFrom = (seed: number) => Array.from({ length: 4 }, (_, i) => identity(seed + i))
const QUIET_MS = 1_000

/** One page log with a ledger, which goes by `clock`, a replica for each of `parties` (the first owns the log) and each committee member. */
async function demoLedger(clock: { t: number }, parties: readonly LogIdentity[], members: readonly LogIdentity[]) {
  const [owner, ...others] = parties
  const windows = { quietMs: QUIET_MS, intervalMs: 0 }, preset = validatedBy({ committee: members.map(m => ({ key: m.publicKeyHex })) })
  const within = (policy: typeof preset.ledgerFinality) => ({ ...policy as SettlementPolicy & object, ...windows })
  const { genesis, entries } = createLedgerLog({ creator: owner!, createdAtMs: clock.t, finality: within(preset.finality), ledgerFinality: within(preset.ledgerFinality), initialAuthority: others.flatMap(o => admitAs(o.id, 'writer')) })
  const program = await loadLedgerProgram()
  const replicas = await Promise.all([...parties, ...members].map(who => openLedger({ genesis, identity: who, now: () => clock.t, content: [program] })))
  const [first] = replicas as [LedgerSession]
  await give(first, entries)
  const ref: LedgerTerms = { logId: fromHex(genesis.logId), domainId: LEDGER_DOMAIN, maxFuel: 800_000n }
  const sync = async (among = replicas) => {
    for (let round = 0; round < 2; round++) for (const r of among.slice(1)) await reconcilePeerSessions(first.session, r.session)
  }
  return {
    clock, ref, first, replicas, members, sync,
    bind: async (start: GenesisForm) => {
      await first.bind(program, start)
      await sync()
    },
    async write(who: LogIdentity, plan: IntentPlan, commandId: string, others: readonly LogIdentity[] = [], shown?: ShownWithKeys) {
      const on = replicas[parties.indexOf(who)]!, transition = signTransition({ ...ref, author: on.author }, { ...plan, ...(shown ? { shows: showsOf(shown) } : {}), once: { id: newOnce(undefined, clock.t), ...plan.once } }, [who, ...others].map(keySigner))
      clock.t += 10
      const { outcome } = await enter(on, transition, { commandId, authorTimeMs: clock.t, keys: others.map(o => o.publicKey), ...(shown ? { shown } : {}) })
      await sync(replicas.slice(0, parties.length))
      return { outcome, begun: () => beginning(transition) }
    },
    async state({ thing }: Thing, key: Uint8Array): Promise<Uint8Array> {
      const value = await first.state(thing, key)
      ensure(value, 'no such row')
      return value
    },
    balance: async (owner: Uint8Array, resourceId: Uint8Array): Promise<bigint> => (await first.read({ kind: 'balance', owner, resourceId }))[0],
    /** Finalize via the committee's votes, have the owner sign the final state, and build a Chronolog `ShownWithKeys`. */
    async show(rows: readonly ShowRow[], as?: string): Promise<ShownWithKeys> {
      await sync()
      for (const ms of [0, QUIET_MS + 10, 0]) {
        clock.t += ms
        for (const r of replicas) await r.session.publishVotes()
        await sync()
      }
      const bundle = await first.exportCheckpoint()
      ensure(bundle, 'nothing is final')
      const signed = await first.session.signCheckpoint(bundle.base)
      ensure(signed, 'checkpoint unsigned')
      return first.session.showRows(signed, bundle.base, rows, as ? { as } : {})
    },
    /** Show rows with `of: null` (nobody's word, for a closed vault checking against its last known root). */
    async showUnvouched(rows: readonly ShowRow[]): Promise<ShownWithKeys> {
      const shown = await this.show(rows)
      return { rows: shown.rows.map(part => ({ ...part, of: null, word: null })), keys: [] }
    },
  }
}

const HOUR_MS = 3_600_000
const name = (what: string) => sha256(utf8(what))

export async function runBridgeDemo() {
  const alice = identity(1), bob = identity(2)
  const clock = { t: 100 }, home = await demoLedger(clock, [alice, bob], membersFrom(21)), away = await demoLedger(clock, [bob, alice], membersFrom(31))
  const [a, b] = [keySigner(alice).principalId, keySigner(bob).principalId], [vaults, claims] = [loadContract('vault'), loadContract('claims')]
  let written = 0
  const accepted = async (on: typeof home, who: LogIdentity, plan: IntentPlan, others: readonly LogIdentity[] = [], shown?: ShownWithKeys) => {
    const done = await on.write(who, plan, `do-${written++}`, others, shown)
    ensure(done.outcome === 'accepted', done.outcome)
    return done
  }

  // Two ledgers that are running, and neither knows of the other. Home has the money
  const usd = asset(home.ref, a, { name: 'usd', supply: 'fixed' })
  await home.bind(genesisOf({ programs: [vaults.bytes], assets: [usd], accounts: [{ owner: a, resourceId: usd.resourceId, amount: 1000n }] }))
  await away.bind(genesisOf({ programs: [claims.bytes] }))
  // Each ledger configures the other as a Chronolog source (defaulting stronger: 'stop')
  await home.first.setSource('away', { logId: away.first.session.logId, domain: LEDGER_DOMAIN })
  await away.first.setSource('home', { logId: home.first.session.logId, domain: LEDGER_DOMAIN })
  await home.sync()
  await away.sync()

  const vault = (await accepted(home, alice, { asks: [newVault(vaults.id, { peer: peerOf(away.ref, sourceBy('away')), asset: usd.resourceId, limit: 500n, waitMs: BigInt(HOUR_MS), founder: a })], signers: [a] })).begun()
  const claimed = claimAsset(away.ref, b, { name: 'usd from home', limit: 500n }), claim = claimed.resourceId
  const there = (await accepted(away, bob, beginClaims(claims.id, claimed, { peer: peerOf(home.ref, sourceBy('home')), vault: vault.thing }, b))).begun()
  const book = async () => VaultBook.decode(await home.state(vault, VAULT_KEY)), claimBook = async () => ClaimsBook.decode(await away.state(there, CLAIMS_KEY))
  await accepted(home, alice, answerFor(vault, await book(), { asset: claim, thing: there.thing }, { signers: [a] }))
  ensure(isBridge({ ...home.ref, vault: vault.thing, book: await book() }, { ...away.ref, claims: there.thing, book: await claimBook() }), 'the ends do not belong together')

  // Alice sends 100 to Bob on the other ledger; Bob carries the Chronolog shown proof there and has them at once
  await accepted(home, alice, deposit(vault, await book(), { name: name('one'), from: a, to: b, amount: 100n }))
  const arrival = await home.show([{ path: depositRowPath(LEDGER_DOMAIN, vault.thing, name('one')), taker: ['tree', `${LEDGER_DOMAIN}/account/${toHex(there.thing)}`] }], 'home')
  await accepted(away, bob, enterClaims(there, await claimBook(), name('one'), b), [], arrival)
  const again = await away.write(alice, enterClaims(there, await claimBook(), name('one'), b), 'again', [], arrival)

  // Bob pays Alice 40 there; she sends them home and is paid out of the vault
  await accepted(away, bob, pay({ from: b, to: a, resourceId: claim, amount: 40n }))
  await accepted(away, alice, leaveClaims(there, await claimBook(), { name: name('two'), from: a, to: a, amount: 40n }))
  const back = await away.show([{ path: exitRowPath(LEDGER_DOMAIN, there.thing, name('two')), taker: ['tree', `${LEDGER_DOMAIN}/account/${toHex(vault.thing)}`] }], 'away')
  await accepted(home, alice, payExit(vault, await book(), name('two'), a), [], back)
  const kept = await home.balance(vault.thing, usd.resourceId), held = await away.balance(b, claim)

  // The other ledger goes silent. Bob shows its last signed state, closes the vault, waits an hour, and takes his 60 out with `of: null`
  const lastSigned = await away.show([], 'away')
  const lastUnvouched = await away.showUnvouched([{ path: claimBalancePath(LEDGER_DOMAIN, b, claim), taker: null }])
  await accepted(home, bob, showState(vault, await book()), [], lastSigned)
  await accepted(home, bob, closeVault(vault, await book()))
  const early = await home.write(bob, takeClaim(vault, await book(), b, b, { signers: [b] }), 'early', [], lastUnvouched)
  home.clock.t += HOUR_MS
  await accepted(home, bob, takeClaim(vault, await book(), b, b, { signers: [b] }), [], lastUnvouched)

  return { home, away, vault, book: await book(), arrival, back, again: again.outcome, early: early.outcome, kept, claims: held,
    alice: await home.balance(a, usd.resourceId), bob: await home.balance(b, usd.resourceId), left: await home.balance(vault.thing, usd.resourceId) }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const run = await runBridgeDemo()
  console.log('100 sent away, 40 brought back. In the vault:', run.kept, 'claims away:', run.claims, 'the same proof again:', run.again)
  console.log('The other ledger went silent. Taken out too early:', run.early, 'after an hour Bob has:', run.bob, 'left in the vault:', run.left)
  process.exit(0)
}
