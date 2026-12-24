import { expect, it } from 'vitest'
import { committeeOf, equalBytes, sha256, toHex, utf8, type ImportedRow, type LedgerImport } from '@chronolog-ledger/core'
import {
  answerFor, asset, beginClaims, claimAsset, CLAIMS_KEY, ClaimsBook, committeeRow, decide, deposit, depositRow, enterClaims, exitRow, followVault, group, handOver, keySigner, leaveClaims, newAccount, newVault, noteKey, payExit, peerOf,
  rules, signedBy, signTransition, VAULT_KEY, VaultBook, type IntentPlan, type Thing,
} from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import { bftPolicy, certificateSigners } from '@chronolog/peer-session'
import { certifyState, finalState, importOf, LEDGER_DOMAIN, signAttestation, type LedgerSession } from './index.js'
import { head, ONE, onceNo, openLog, OWNED, type Identity, type Member } from './ordered.fixture.js'
import { beginning, enter, genesisOf } from './testing.js'

type Log = Awaited<ReturnType<typeof openLog>>
let count = 0
/** Those whose word on a state somebody carried to the other ledger. Whoever enters that brings their keys. */
const attesting: Identity[] = []
/** `who` writes a plan on their replica of `log`, which `others` sign too. */
async function write({ clock, ref, alice, a, b }: Log, who: Identity, plan: IntentPlan, others: readonly Identity[] = []) {
  const on = who === alice ? a : b, transition = signTransition({ ...ref, author: on.author }, { ...plan, once: { id: onceNo(++count), ...plan.once } }, [who, ...others].map(keySigner))
  const { outcome } = await enter(on, transition, { commandId: `w-${count}`, authorTimeMs: ++clock.t, keys: [...others, ...attesting].map(o => o.publicKey) })
  return { outcome, begun: () => beginning(transition) }
}
/** The keys that members attest with: those they order with. */
const keys = (members: readonly Member[]) => members.map(m => m.orders)
const committeeFrom = (members: readonly Member[]) => committeeOf(keys(members).map(keySigner))
/** A row of the final state that `signers` sign, each what its own replica derived. */
async function prove(replicas: readonly LedgerSession[], signers: readonly Member[], row: ImportedRow): Promise<LedgerImport> {
  const committee = committeeFrom(signers), views = await Promise.all(replicas.map(r => finalState(r, committee)))
  attesting.push(...signers.map(s => s.orders))
  for (const v of views) expect(equalBytes(v!.attestation.domainStateRoot, views[0]!.attestation.domainStateRoot)).toBe(true)
  return importOf(replicas[0]!, certifyState(committee, views[0]!.attestation, signers.map((s, i) => signAttestation(s.orders, views[i]!.attestation))), views[0]!.state, row)
}
const name = (what: string) => sha256(utf8(what))

it('changes its committee on the log and for a vault on another ledger, which then pays on the word of the new one alone', async () => {
  const home = await openLog(ONE), away = await openLog(OWNED, 4), next = away.more, successors = away.others
  const [mine, bob] = [keySigner(home.alice).principalId, keySigner(away.bob).principalId], admin = keySigner(away.alice).principalId
  const usd = asset(home.ref, mine, { name: 'usd', supply: 'fixed' }), [vaults, claims, accounts] = [program('vault'), program('claims'), program('account')]
  await home.start(genesisOf({ programs: [vaults.bytes], assets: [usd], accounts: [{ owner: mine, resourceId: usd.resourceId, amount: 1000n }] }))
  await away.start(genesisOf({ programs: [claims.bytes, accounts.bytes] }))
  const done = async (...of: Parameters<typeof write>) => { const w = await write(...of); expect(w.outcome).toBe('accepted'); return w.begun }
  // An account over there says who signs for that ledger, and three of its four members decide that
  const voices = keys(away.members).slice(0, 3), speaking = { signers: voices.map(k => keySigner(k).principalId) }
  const keeper = (await done(away, away.alice, { asks: [newAccount(accounts.id, rules(group(3, ...keys(away.members).map(k => keySigner(k).principalId))))], signers: [admin] }))()
  const vault = (await done(home, home.alice, { asks: [newVault(vaults.id, { peer: peerOf(away.ref, signedBy(committeeFrom(away.members), keeper.thing)), asset: usd.resourceId, limit: 500n, waitMs: 3_600_000n, founder: mine })], signers: [mine] }))()
  const claim = claimAsset(away.ref, admin, { name: 'usd from home', limit: 500n })
  const there = (await done(away, away.alice, beginClaims(claims.id, claim, { peer: peerOf(home.ref, signedBy(committeeFrom(home.members))), vault: vault.thing }, admin)))()
  const row = async (on: LedgerSession, { thing }: Thing, key: Uint8Array) => (await on.state(thing, key))!
  const book = async () => VaultBook.decode(await row(home.a, vault, VAULT_KEY)), claimBook = async () => ClaimsBook.decode(await row(away.b, there, CLAIMS_KEY))
  await done(home, home.alice, answerFor(vault, await book(), { asset: claim.resourceId, thing: there.thing }, { signers: [mine] }))
  await away.net.settle()

  await done(home, home.alice, deposit(vault, await book(), { name: name('one'), from: mine, to: bob, amount: 100n }))
  await home.net.settle()
  await done(away, away.bob, enterClaims(there, await claimBook(), await prove(home.m, home.members, depositRow(vault.thing, name('one'), { to: bob, back: mine, amount: 100n }))))

  // 1. The members decide who follows them, and the old committee signs the state that says so. The administrator of the other log, whom it orders by, can't
  const named = keys(next).map(k => k.publicKeyHex), change = decide(keeper, speaking, handOver(committeeFrom(next), 1n))
  expect((await write(away, away.alice, decide(keeper, { signers: [admin] }, handOver(committeeFrom(next), 1n)))).outcome).toBe('ask:no(3)')
  await done(away, away.alice, change, voices)
  await away.net.settle()
  // 2. That goes to the vault
  const said = await row(away.a, keeper, noteKey('committee'))
  await done(home, home.alice, followVault(vault, await book(), await prove(away.m, away.members, committeeRow(keeper.thing, said))))
  // 3. The log names who orders the ledger from now on. The new members are seated before that
  for (const r of successors) await away.net.seat(r)
  expect(await away.nameOrderers(bftPolicy(named, { intervalMs: 0 }))).toMatchObject({ ok: true })
  for (let i = 0; i < 3; i++) await away.net.settle()
  for (const r of away.all) expect(r.session.finality(LEDGER_DOMAIN).sequence!.policy!.members).toEqual(named)

  // The old members leave. The new ones order an exit and sign the state with it
  for (const r of away.m) { await away.net.stop(r); away.net.cut(r) }
  const before = away.a.session.finality(LEDGER_DOMAIN).sequence!.height
  await done(away, away.bob, leaveClaims(there, await claimBook(), { name: name('two'), from: bob, to: mine, amount: 30n }))
  await away.net.settle()
  await away.net.run(60_000, () => away.a.session.finality(LEDGER_DOMAIN).sequence!.height > before)
  const { policy, height } = away.a.session.finality(LEDGER_DOMAIN).sequence!, last = away.a.session.sequenceCertificates(LEDGER_DOMAIN).find(c => c.batch.height === height)!
  expect(certificateSigners(policy!, last.proof).every(k => (named as readonly string[]).includes(k))).toBe(true)
  expect(new Set([away.a, away.b, ...successors].map(head)).size).toBe(1)
  // The same true state, signed by the old committee and by the new one
  const exit = exitRow(there.thing, name('two'), { to: mine, amount: 30n })
  expect((await write(home, home.alice, payExit(vault, await book(), await prove(successors, away.members, exit)))).outcome).toBe('ask:no(3)')
  await done(home, home.alice, payExit(vault, await book(), await prove(successors, next, exit)))
  await home.net.settle()
  expect((await home.a.balances(vault.thing)).get(toHex(usd.resourceId))).toBe(70n)
}, 240_000)
