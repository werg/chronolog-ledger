import { expect, it } from 'vitest'
import { sha256, toHex, utf8 } from '@chronolog-ledger/core'
import {
  answerFor, asset, beginClaims, claimAsset, CLAIMS_KEY, ClaimsBook, deposit, depositRowPath, enterClaims, exitRowPath, keySigner, leaveClaims, newVault, payExit, peerOf,
  sourceBy, VAULT_KEY, VaultBook, type IntentPlan, type Contract,
} from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import { bftPolicy, certificateSigners } from '@chronolog/peer-session'
import type { ShownWithKeys } from '@chronolog/peer-session/log-service'
import { LEDGER_DOMAIN, showsOf, type LedgerSession } from './index.js'
import { head, ONE, onceNo, openLog, OWNED, showFrom, type Identity } from './ordered.fixture.js'
import { beginning, enter, genesisOf, signed } from './testing.js'

type Log = Awaited<ReturnType<typeof openLog>>
let count = 0
/** `who` writes a plan on their replica of `log`, optionally carrying Chronolog `shown` rows from another log. */
async function write({ clock, alice, a, b }: Log, who: Identity, plan: IntentPlan, others: readonly Identity[] = [], shown?: ShownWithKeys) {
  const on = who === alice ? a : b, entry = await signed(on, { ...plan, ...(shown ? { shows: showsOf(shown) } : {}), once: { id: onceNo(++count), ...plan.once } }, [who, ...others].map(keySigner))
  const { outcome } = await enter(on, entry, { commandId: `w-${count}`, authorTimeMs: ++clock.t, keys: others.map(o => o.publicKey), ...(shown ? { shown } : {}) })
  return { outcome, begun: () => beginning(entry) }
}
const name = (what: string) => sha256(utf8(what))

it('bridges an asset between two Chronolog logs using checked shown rows, even across an orderer committee change', async () => {
  const home = await openLog(ONE), away = await openLog(OWNED, 4), next = away.more, successors = away.others
  const [mine, bob] = [keySigner(home.alice).principalId, keySigner(away.bob).principalId], admin = keySigner(away.alice).principalId
  const usd = asset(home.ref, mine, { name: 'usd', supply: 'fixed' }), [vaults, claims] = [program('vault'), program('claims')]
  await home.start(genesisOf({ assets: [usd], accounts: [{ owner: mine, resourceId: usd.resourceId, amount: 1000n }] }), undefined, {}, 0, [vaults.bytes])
  await away.start({}, undefined, {}, 0, [claims.bytes])
  // Configure Chronolog sources on each ledger domain (defaulting stronger: 'stop')
  await home.a.setSource('away', { logId: away.genesis.logId, domain: LEDGER_DOMAIN })
  await away.a.setSource('home', { logId: home.genesis.logId, domain: LEDGER_DOMAIN })
  await home.net.settle()
  await away.net.settle()

  const done = async (...of: Parameters<typeof write>) => { const w = await write(...of); expect(w.outcome).toBe('accepted'); return w.begun }
  const vault = (await done(home, home.alice, { asks: [newVault(vaults.id, { peer: peerOf(away.ref, sourceBy('away')), asset: usd.resourceId, limit: 500n, waitMs: 3_600_000n, founder: mine, accounts: program('account').id })], signers: [mine] }))()
  const claim = claimAsset(away.ref, admin, { name: 'usd from home', limit: 500n })
  const there = (await done(away, away.alice, beginClaims(claims.id, claim, { peer: peerOf(home.ref, sourceBy('home')), vault: vault.at }, admin)))()
  const row = async (on: LedgerSession, { at }: Contract, key: Uint8Array) => (await on.state(at, key))!
  const book = async () => VaultBook.decode(await row(home.a, vault, VAULT_KEY)), claimBook = async () => ClaimsBook.decode(await row(away.b, there, CLAIMS_KEY))
  await done(home, home.alice, answerFor(vault, await book(), { asset: claim.resourceId, at: there.at }, { signers: [mine] }))
  await home.net.settle()
  await away.net.settle()

  // Deposit at home, show the deposit row via Chronolog, enter claims away
  await done(home, home.alice, deposit(vault, await book(), { name: name('one'), from: mine, to: bob, amount: 100n }))
  await home.net.settle()
  const depositShown = await showFrom(home.a, [home.a], [{ path: depositRowPath(LEDGER_DOMAIN, vault.at, name('one')), taker: null }], { as: 'home' })
  await done(away, away.bob, enterClaims(there, await claimBook(), name('one'), bob), [], depositShown)
  // Showing the same deposit again is refused by the claims themselves, which keep its name
  expect((await write(away, away.bob, enterClaims(there, await claimBook(), name('one'), bob), [], depositShown)).outcome).toBe('no:2')

  // Replace the away ledger's ordering committee on its log
  const named = next.map(k => k.orders.publicKeyHex)
  for (const r of successors) await away.net.seat(r)
  expect(await away.nameOrderers(bftPolicy(named, { intervalMs: 0 }))).toMatchObject({ ok: true })
  for (let i = 0; i < 3; i++) await away.net.settle()
  for (const r of away.all) expect(r.session.finality(LEDGER_DOMAIN).sequence!.policy!.members).toEqual(named)

  // The old orderers leave. The new ones order an exit, and the log's state signer signs the state under the new step
  for (const r of away.m) { await away.net.stop(r); away.net.cut(r) }
  const before = away.a.session.finality(LEDGER_DOMAIN).sequence!.height
  await done(away, away.bob, leaveClaims(there, await claimBook(), { name: name('two'), from: bob, to: mine, amount: 30n }))
  await away.net.settle()
  await away.net.run(60_000, () => away.a.session.finality(LEDGER_DOMAIN).sequence!.height > before)
  const { policy, height } = away.a.session.finality(LEDGER_DOMAIN).sequence!, last = away.a.session.sequenceCertificates(LEDGER_DOMAIN).find(c => c.batch.height === height)!
  expect(certificateSigners(policy!, last.proof).every(k => (named as readonly string[]).includes(k))).toBe(true)
  expect(new Set([away.a, away.b, ...successors].map(head)).size).toBe(1)

  // Show the exit row via Chronolog (carrying the signer step from genesis -> step 1) and collect from the vault at home
  if (home.clock.t < away.clock.t) home.clock.t = away.clock.t
  const exitShown = await showFrom(away.a, [away.a], [{ path: exitRowPath(LEDGER_DOMAIN, there.at, name('two')), taker: null }], { as: 'away' })
  await done(home, home.alice, payExit(vault, await book(), name('two'), mine), [], exitShown)
  await home.net.settle()
  expect((await home.a.balances(vault.at)).get(toHex(usd.resourceId))).toBe(70n)
}, 240_000)
