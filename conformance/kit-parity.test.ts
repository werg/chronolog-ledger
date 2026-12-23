import { afterEach, describe, expect, it } from 'vitest'
import { committeeConfigHash, committeeOf, encodePayload, encodeTransaction, onceId, rowId, sha256, transactionHash, toHex, txId, utf8, type ImportedRow, type ObjectRef, type Transaction, type VersionedObject } from '@chronolog-ledger/core'
import {
  accountOf, addDevices, allow, approve, asPerson, asset, asTreasury, beginVault, box, boxUp, Bridge, buildIntent, cancelVesting, carryMotion, changeMembers, changeNow, claimVested, consent, DAY_MS, defineAsset, finishChange, followHandover, forDays, handBack, motion,
  moveThat, openBox, openVault, pay, payAll, payExit, peerObject, person, personOf, proposeChange, readBox, returnDeposit, returnMotion, revoke, sell, setAside, showState, signHandover, startClosing, stopChange, takeClaim, takeFrom, treasury,
  treasuryOf, unitOf, vault, vest, vesting, type IntentPlan, type LedgerRef, type LyingRow, type Signer,
} from '@chronolog-ledger/kit'
import { startRows, TEST_LEDGER, TestLedger, type Start, type TestResult } from '@chronolog-ledger/kit/testing'
import { outputsOf, verifying, type LedgerState } from '@chronolog-ledger/ledger-program/world'
import { alice, bob, carol, encode, fixtureSigner, fixtureVerify, oracle } from './ledger-fixtures.js'

/**
 * Each way that something of the kit is spent, once as it should be and once not: the model in Lean decides these as the rules in Rust do, on the whole
 * state they meet, for the same count and to the same root. Escrows and offices are among the scenarios (`ledger-scenarios.ts`).
 */
const [a, b, c] = [alice, bob, carol].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array]

/** A ledger that remembers how it came to each of its states, for the model to go the same way. */
class Recorded extends TestLedger {
  private readonly past = new Map([[this.state, [] as readonly unknown[]]])
  constructor(signers: Signer[], private readonly from: Start, ref?: LedgerRef) { super(signers, from, ref) }
  /** What the last transaction met, as a request, whether or not it was accepted. */
  asked: Uint8Array = new Uint8Array()
  override run(transaction: Transaction, evidence: readonly Uint8Array[] = []): TestResult {
    const { ref: { logId, domainId, maxFuel }, state, programs, sources, now: atMs } = this, encoded = encodeTransaction(transaction), id = transactionHash(encoded)
    const steps = [...this.past.get(state)!, [encodePayload(encoded, evidence), atMs, id, id, null, 0n, [], [], programs === 'open', maxFuel, sources.map(x => [x.logId, x.domainId, x.committeeConfigHash])]]
    const r = state.run(this.rules, { transaction: encoded, atMs, factId: id, request: id }, evidence)
    this.asked = encode([logId, domainId, false, startRows(this.from), steps])
    if (r.ok) this.past.set(r.state, steps)
    return { ...r, outputs: r.ok ? outputsOf(transaction, r.state) : [] }
  }
}
/** A plan for a ledger as it is just then, and what the rules say to it. */
interface Case { readonly name: string; readonly ledger: Recorded; readonly state: LedgerState; readonly now: bigint; readonly plan: IntentPlan; readonly outcome: string }
/** One accepted plan and one refused plan for each way a kit object is spent. */
function plans(): Case[] {
  const l = new Recorded([alice, bob, carol], { programs: [vesting, treasury, person, motion, box] })
  const usd = asset(TEST_LEDGER, a, { name: 'usd' }), eur = asset(TEST_LEDGER, b, { name: 'eur' }), art = asset(TEST_LEDGER, a, { name: 'art', kind: 'non-fungible' }), key = unitOf(art.resourceId, new Uint8Array(32).fill(1))
  const $ = (amount: bigint) => ({ resourceId: usd.resourceId, amount }), e = (amount: bigint) => ({ resourceId: eur.resourceId, amount })
  l.apply(defineAsset(usd, [{ to: a, amount: 560n }]))
  l.apply(defineAsset(eur, [{ to: b, amount: 100n }]))
  l.apply(defineAsset(art, [{ to: a, unit: new Uint8Array(32).fill(1) }]))
  const vt = { beneficiary: b, canceller: a, resourceId: usd.resourceId, total: 100n, startMs: 2000n, cliffMs: 2100n, endMs: 3000n }
  const group = { threshold: 2n, members: [a, b, c].map(who => ({ who, weight: 1n })) }, mt = { ...group, payee: b, returnTo: a, closesMs: 4000n }, one = (plan: IntentPlan) => l.apply(plan)[0]!
  const v = one(vest(a, vt)), t = one({ signers: [a], outputs: [treasuryOf(group)] }), m = one(moveThat(a, mt, [$(100n)])), chest = one(boxUp(a, key, [$(30n)])), kept = readBox(chest)!
  l.apply(pay({ from: a, to: accountOf(t), ...$(160n) }))
  const lay = (plan: IntentPlan): LyingRow => { const x = l.transaction(plan); l.submit(x); const id = rowId(txId(x.intent.body), 0); return { rowId: id, row: l.state.lying(id)! } }
  const up = lay(sell({ from: a, sum: $(100n), price: e(2n), per: 3n, until: forDays(1) })), aside = lay(setAside({ from: a, sum: $(9n), by: accountOf(t), only: b, until: forDays(1), bound: true }))
  const self = one({ signers: [a], outputs: [personOf({ devices: [a, b], recovery: { threshold: 1n, members: [{ who: c, weight: 1n }] }, waitMs: 500n })] })
  l.apply(pay({ from: asTreasury(t, [a, b]), to: accountOf(self), ...$(1n) }))
  const spare = (...signers: Uint8Array[]) => allow({ from: asTreasury(t, signers), to: b, resourceId: usd.resourceId })
  const given = one(allow({ from: asPerson(self, a), to: c, resourceId: usd.resourceId, limits: { total: 1n } })), lost = one(proposeChange(self, { devices: [c] }, 2600n, [c]))
  const payOut = (...signers: Uint8Array[]) => payAll(asTreasury(t, signers), [{ to: c, ...$(45n) }]), change = (...signers: Uint8Array[]) => changeMembers(t, signers, { ...group, threshold: 1n })
  const carry = carryMotion(m, mt, [$(100n)], [bob, carol].map(s => consent(TEST_LEDGER, m, s)), a), fill = takeFrom(up, 10n, b)
  // Approvals of paying Carol, on an intent that pays her or, in the second case, Bob
  const once = { at: accountOf(t), id: onceId(null, new Uint8Array(28)) }, paying = (to: Uint8Array) => ({ ...payAll(asTreasury(t, []), [{ to, ...$(45n) }]), once })
  const approved = (to: Uint8Array, ...who: Signer[]): IntentPlan => ({ ...paying(to), statements: who.map(x => approve(buildIntent(TEST_LEDGER, paying(c)), x)) })
  const refused = (n: number) => `predicate:rejected(${n})`
  return ([
    ['vesting claim', claimVested(v, vt, 100n, 2333n), 2333n, 'accepted'], ['vesting claim, another signer', { ...claimVested(v, vt, 100n, 2333n), signers: [c] }, 2333n, refused(1202)],
    ['vesting claimed to its end', claimVested(v, vt, 100n, 3000n), 3000n, 'accepted'],
    ['vesting cancel', cancelVesting(v, vt, 100n, 2500n), 2500n, 'accepted'], ['vesting cancel, another signer', { ...cancelVesting(v, vt, 100n, 2500n), signers: [c] }, 2500n, refused(1204)],
    ['treasury', payOut(a, c), 2000n, 'accepted'], ['treasury, one signer', payOut(c), 2000n, refused(1302)],
    ['treasury, approved apart', approved(c, bob, carol), 2000n, 'accepted'], ['treasury, approved for something else', approved(b, bob, carol), 2000n, refused(1302)],
    ['treasury, other members', change(a, c), 2000n, 'accepted'], ['treasury, other members by one signer', change(a), 2000n, refused(1302)],
    ['treasury, an allowance', spare(a, c), 2000n, 'accepted'], ['treasury, an allowance by one signer', spare(a), 2000n, refused(1302)],
    ['treasury, lets go what waits for it', takeFrom(aside, 9n, asTreasury(t, [a, c]), b), 2000n, 'accepted'], ['treasury, lets it go by one signer', takeFrom(aside, 9n, asTreasury(t, [a]), b), 2000n, refused(1302)],
    ['person, a device pays', pay({ from: asPerson(lost, b), to: c, ...$(1n) }), 2000n, 'accepted'], ['person, by an allowance', pay({ from: { ...asPerson(lost, b), signers: [] }, to: c, ...$(1n), allowance: { capability: given, by: c } }), 2000n, 'accepted'],
    ['person, another allowance', allow({ from: asPerson(lost, b), to: b, resourceId: usd.resourceId }), 2000n, 'accepted'], ['person, an allowance by someone else', allow({ from: asPerson(lost, c), to: b, resourceId: usd.resourceId }), 2000n, refused(1332)],
    ['person, allowance revoked', revoke(asPerson(lost, b), given), 2000n, 'accepted'], ['person, allowance revoked by someone else', revoke(asPerson(lost, c), given), 2000n, refused(1332)],
    ['person, change stopped', stopChange(lost, [a]), 2700n, 'accepted'],
    ['person, another change proposed', proposeChange(lost, { recovery: null }, 2500n, [b]), 2000n, 'accepted'], ['person, device added', addDevices(lost, [c], b), 2000n, 'accepted'], ['person, device added by a friend', addDevices(lost, [c], c), 2000n, refused(1332)],
    ['person, changed at once', changeNow(lost, { devices: [b] }, [b, c]), 2000n, 'accepted'], ['person, changed at once by devices only', changeNow(lost, { devices: [b] }, [a, b]), 2000n, refused(1333)],
    ['person, change with too short a wait', proposeChange(lost, { devices: [c] }, 2499n, [c]), 2000n, refused(1334)],
    ['person, change finished', finishChange(lost, a), 2600n, 'accepted'], ['person, change finished early', finishChange(lost, a), 2599n, refused(1334)],
    ['motion', { ...carry, signers: [c] }, 2000n, 'accepted'], ['motion, one consent', { ...carry, statements: carry.statements!.slice(1), signers: [c] }, 2000n, refused(1313)],
    ['motion returned', returnMotion(m, mt, [$(100n)], c), 4000n, 'accepted'], ['motion returned early', returnMotion(m, mt, [$(100n)], c), 2000n, refused(1315)],
    ['box opened', openBox(chest, kept, [$(30n)], a), 2000n, 'accepted'], ['box opened without its key', openBox(chest, kept, [$(30n)], b), 2000n, 'row:too_little'],
    ['sold in part', fill, 2000n, 'accepted'], ['sold in part, short', { ...fill, takes: fill.takes!.map((x, i) => i ? { ...x, amount: 6n } : x) }, 2000n, 'row:underpaid'], ['sold after its day', fill, 3n * DAY_MS, 'row:not_allowed'],
    ['put up for sale and taken back', handBack(up, a), 2000n, 'accepted'],
  ] as [string, IntentPlan, bigint, string][]).map(([name, plan, now, outcome]) => ({ name, ledger: l, state: l.state, now, plan, outcome }))
}

/** The same for a vault and the claims on it, and the state of the ledger each plan is for. */
function vaultPlans(): Case[] {
  const [members, heirs] = [[11, 12, 13, 14], [15, 16, 17, 18]].map(g => g.map(fixtureSigner)) as [Signer[], Signer[]], everyone = [alice, bob, carol, ...members, ...heirs]
  const committee = committeeOf(members), trust = committeeConfigHash(committee), wait = 3_600_000n
  const there = { logId: sha256(utf8('other-log')), domainId: 'market', issuer: c, name: 'usd from home' }, usd = asset(TEST_LEDGER, a, { name: 'usd' })
  const home = new Recorded(everyone, { programs: [vault] }), cases: Case[] = []
  const add = (ledger: Recorded, name: string, plan: IntentPlan, outcome = 'accepted') => { cases.push({ name, ledger, state: ledger.state, now: ledger.now, plan, outcome }); return plan }
  const shows = (l: Recorded, what: ObjectRef | ImportedRow) => l.export(what, committee, members)
  home.apply(defineAsset(usd, [{ to: a, amount: 1000n }]))
  const [opened] = home.apply(add(home, 'vault opened', openVault({ resourceId: usd.resourceId, away: there, trust, limit: 500n, waitMs: wait }, a))) as [VersionedObject]
  const start = peerObject(there, 0, { home: TEST_LEDGER, trust }), bridge = new Bridge({ home: { ...TEST_LEDGER, resourceId: usd.resourceId, vault: opened.objectId }, away: there, peer: start.objectId }), claim = bridge.claim.resourceId
  const [open] = home.apply(add(home, 'vault begun', beginVault(opened, claim))) as [VersionedObject]
  const away = new Recorded(everyone, { programs: [vault, bridge.policy.program], resources: [bridge.claim], objects: [start] }, { ...there, authorityCutMs: 0n })
  add(home, 'deposit over the limit', bridge.deposit(open, { from: a, to: b, amount: 501n }), 'predicate:rejected(1505)')
  const [first] = home.apply(add(home, 'deposit', bridge.deposit(open, { from: a, to: b, amount: 100n }))) as [VersionedObject]
  const receive = bridge.receive(start, shows(home, first), c)
  add(away, 'claims minted for another', { ...receive, takes: receive.takes!.map(x => ({ ...x, to: c })) }, 'predicate:rejected(1508)')
  away.apply(add(away, 'claims minted', receive))
  const [leaving] = away.apply(bridge.exit({ from: b, to: b, amount: 30n })) as [VersionedObject], [late] = home.apply(bridge.deposit(open, { from: a, to: c, amount: 40n })) as [VersionedObject]
  const exit = shows(away, leaving), held = shows(away, { kind: 'account', principalId: b, resourceId: claim, balance: 70n })
  add(home, 'exit paid', payExit(open, exit, c))
  add(home, 'exit paid to another', { ...payExit(open, exit, c), takes: payExit(open, exit, c).takes!.map(x => ({ ...x, to: c })) }, 'predicate:rejected(1508)')
  home.now += 50n
  const openState = home.state
  add(home, 'closing begun by someone else', { ...startClosing(open, held, b, home.now), signers: [c] }, 'predicate:rejected(1511)')
  const [closing] = home.apply(add(home, 'closing begun', startClosing(open, held, b, home.now))) as [VersionedObject]
  add(home, 'claim taken early', takeClaim(closing, held, b), 'predicate:rejected(1510)')
  away.now += 10n
  const [shown] = home.apply(add(home, 'a later state shown', showState(closing, shows(away, bridge.unminted(late)), c))) as [VersionedObject]
  add(home, 'an earlier state shown', showState(shown, exit, c), 'predicate:rejected(1511)')
  home.now += wait
  add(home, 'claim taken', takeClaim(shown, shows(away, { kind: 'account', principalId: b, resourceId: claim, balance: 70n }), b))
  add(home, 'claim taken by the state before', takeClaim(shown, held, b), 'predicate:rejected(1508)')
  add(home, 'deposit returned', returnDeposit(shown, late, shows(away, bridge.unminted(late)), c))

  // Each ledger's committee is followed by another, with the vault open and, from the state it was in, closing
  const next = committeeOf(heirs)
  const hands = (l: Recorded, of: Recorded, contract: Uint8Array, by = members) => signHandover(l.ref, { contract, era: 0n, from: committee, last: { root: of.state.root, throughMs: of.now }, to: next }, by)
  home.now -= wait
  away.now += 10n
  const told = hands(home, away, open.objectId)
  add(home, 'handover while closing', followHandover(shown, told, b))
  home.state = openState
  add(home, 'handover signed by the new committee', followHandover(open, hands(home, away, open.objectId, heirs), b), 'predicate:rejected(1512)')
  add(home, 'handover signed by half', followHandover(open, hands(home, away, open.objectId, members.slice(0, 2)), b), 'predicate:rejected(1512)')
  add(home, 'handover signed one by one', followHandover(open, members.slice(0, 3).flatMap(m => hands(home, away, open.objectId, [m])), b))
  add(home, 'handover of another vault', followHandover(open, hands(home, away, start.objectId), b), 'predicate:rejected(1512)')
  const [followed] = home.apply(add(home, 'handover', followHandover(open, told, b))) as [VersionedObject]
  add(home, 'exit paid by the state the handover names', payExit(followed, shows(away, leaving), c))
  away.now += 10n
  add(home, 'exit proven by the old committee', payExit(followed, shows(away, leaving), c), 'predicate:rejected(1508)')
  add(home, 'exit proven by the new committee', payExit(followed, away.export(leaving, next, heirs), c))
  add(home, 'closing begun with a deposit', startClosing(followed, { deposit: late }, a, home.now))
  // Home is ahead by the clock there, and nothing is taken over from the future
  const heard = followHandover(start, hands(away, home, start.objectId), b)
  away.now = home.now - 1n
  add(away, 'peer handover, a moment early', heard, 'predicate:rejected(1512)')
  away.now = home.now
  add(away, 'peer handover', heard)
  return cases
}
afterEach(() => new Promise<void>(done => { setImmediate(done) }))
describe('what is spent by the contracts of the kit', () => {
  it.each([['objects of one ledger', plans], ['vaults and claims', vaultPlans]] as const)('Lean decides as Rust and the module do: %s', (_, make) => {
    const { cases, requests, module } = verifying(fixtureVerify, () => {
      const cases = make(), requests: Uint8Array[] = []
      const module = cases.map(({ ledger, state, now, plan }) => {
        Object.assign(ledger, { state, now })
        const { code, fuel, state: after } = ledger.try(plan)
        requests.push(ledger.asked)
        return { code, fuel: Number(fuel), root: toHex(after.root) }
      })
      return { cases, requests, module }
    })
    expect(module.map(({ code }, i) => [cases[i]!.name, code])).toEqual(cases.map(x => [x.name, x.outcome]))
    const lean = oracle(['run'], requests) as { code: string; root: string; fuel: number }[][]
    expect(lean.map((rows, i) => { const { code, fuel, root } = rows.at(-1)!; return { name: cases[i]!.name, code, fuel, root } })).toEqual(module.map((x, i) => ({ name: cases[i]!.name, ...x })))
  }, 120_000)
})
