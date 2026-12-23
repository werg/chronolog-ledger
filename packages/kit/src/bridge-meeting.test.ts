import { describe, expect, it, vi } from 'vitest'
import { committeeConfigHash, committeeOf, equalBytes, sha256, toHex, utf8, type ImportedRow, type LedgerImport, type ObjectRef, type VersionedObject } from '@chronolog-ledger/core'
import { type LedgerState } from '@chronolog-ledger/ledger-program/world'
import {
  accountOf, asset, beginVault, Bridge, defineAsset, emptied, followHandover, goesTo, openVault, payExit, peerObject, predicate, readHandover, readMessage, readVault, reject, returnDeposit, rules, showState, signHandover,
  startClosing, takeClaim, tx, vault as guard, type IntentPlan, type NewOutput, type Signer,
} from './index.js'
import { Bytes32Ty, recordTy, UnitTy } from '@chronolog-ledger/crl-ref'
import { judgedBy, UNIT, wire } from './codec.js'
import { drawnBytes, merged, MS, SEED, several, trying } from './meeting.js'
import { TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const [alice, bob, carol, mallory] = ['alice', 'bob', 'carol', 'mallory'].map(testSigner) as [Signer, Signer, Signer, Signer], [a, b, c, m] = [alice, bob, carol, mallory].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array, Uint8Array]
const [members, others] = [[1, 2, 3, 4], [5, 6, 7, 8]].map(g => g.map(n => testSigner('member ' + n))) as [Signer[], Signer[]], committee = committeeOf(members), next = committeeOf(others), trust = committeeConfigHash(committee)
const L2 = { logId: sha256(utf8('other-log')), domainId: 'market', issuer: c, name: 'usd from home' }, WAIT = 3_600_000n
/** Something that anybody can end, and which pays all it has to one account when it does. */
const debt = predicate(recordTy({ asset: Bytes32Ty, to: Bytes32Ty }), UnitTy, d => tx.target.cases({ Take: i => tx.takes.at(i).match(reject(1), t => rules([goesTo(t, d.get('to')), 2])),
  Input: i => rules([emptied(i, d.get('asset')), 3]) }, reject(1)))
const hex = (o: ObjectRef) => toHex(o.objectId), attempt = <T>(f: () => T): T[] => { try { return [f()] } catch { return [] } }

describe('whatever meets in one transition', () => {
  it('leaves a signed vault as it should be', async () => {
    vi.spyOn(globalThis.crypto, 'getRandomValues').mockImplementation(drawnBytes)
    const everyone = [alice, bob, carol, mallory, ...members, ...others], usd = asset(TEST_LEDGER, a, { name: 'usd' }), $ = (amount: bigint) => ({ resourceId: usd.resourceId, amount })
    const home = new TestLedger(everyone, { programs: [guard, debt.program] }), run = trying(home)
    home.apply(defineAsset(usd, [a, m].map(to => ({ to, amount: 1000n }))))
    const open = () => home.apply(openVault({ resourceId: usd.resourceId, away: L2, trust, limit: 500n, waitMs: WAIT }, c))[0]!, opened = [open(), open()], peer = peerObject(L2, 0, { home: TEST_LEDGER, trust })
    const bridges = opened.map(v => new Bridge({ home: { ...TEST_LEDGER, resourceId: usd.resourceId, vault: v.objectId }, away: L2, peer: peer.objectId })) as [Bridge, Bridge], [bridge] = bridges, claim = bridge.claim.resourceId
    const [first, second] = bridges.map((x, i) => home.apply(beginVault(opened[i]!, x.claim.resourceId))[0]!) as [VersionedObject, VersionedObject]
    const away = new TestLedger(everyone, { programs: [guard, ...bridges.map(x => x.policy.program)], resources: bridges.map(x => x.claim), objects: [peer] }, { logId: L2.logId, domainId: L2.domainId, authorityCutMs: 0n })
    const at = (what: ObjectRef | ImportedRow, by = members, of = committee) => away.export(what, of, by)
    // Bob has 80 away and has sent 20 home to alice; carol's 40 were never minted; something owes the vaults 30 each
    const [sent] = home.apply(bridge.deposit(first, { from: a, to: b, amount: 100n })) as [VersionedObject], [late] = home.apply(bridge.deposit(first, { from: a, to: c, amount: 40n })) as [VersionedObject]
    away.apply(bridge.receive(peer, await home.export(sent, committee, members), b))
    // The other vault has a claim of its own, and only who holds that can close it
    const [more] = home.apply(bridges[1].deposit(second, { from: a, to: b, amount: 7n })) as [VersionedObject]
    away.apply(bridges[1].receive(peer, await home.export(more, committee, members), b))
    const [exit] = away.apply(bridge.exit({ from: b, to: a, amount: 20n })) as [VersionedObject]
    const debts = [first, second].map(v => home.apply({ signers: [a], takes: [{ from: { owner: a, resourceId: usd.resourceId }, amount: 30n, to: { output: 0 } }], outputs: [{ ownership: { ...judgedBy(debt.ref), checkOnInit: false } as NewOutput['ownership'], datum: wire({ asset: usd.resourceId, to: accountOf(v) }) }] })[0]!)
    const settled = (o: VersionedObject, v: VersionedObject): IntentPlan => ({ signers: [m], inputs: [{ object: o, redeemer: UNIT }], takes: [{ from: { owner: accountOf(o), resourceId: usd.resourceId }, amount: 30n, to: accountOf(v), redeemer: UNIT }] })
    const rows = { exit, bobs: { kind: 'account', principalId: b, resourceId: claim, balance: 80n }, others: { kind: 'account', principalId: b, resourceId: bridges[1].claim.resourceId, balance: 7n }, unminted: bridge.unminted(late) } as const
    type Shown = Record<keyof typeof rows, LedgerImport>
    const show = async (by = members, of = committee): Promise<Shown> => ({ exit: await at(rows.exit, by, of), bobs: await at(rows.bobs, by, of), others: await at(rows.others, by, of), unminted: await at(rows.unminted, by, of) })
    away.now = home.now
    const states: Shown[] = [await show(), await show(others, next)], later = async () => { away.now = home.now; states.push(await show()) }
    const last = () => ({ root: away.state.root, throughMs: away.now }), hands = (v: VersionedObject, signers: readonly Signer[]) => signHandover(home.ref, { contract: v.objectId, era: 0n, from: committee, last: last(), to: next }, signers)
    const vaults = (s: LedgerState) => [first, second].map(v => s.objects.get(hex(v))!), balance = (s: LedgerState, who: Uint8Array) => s.balances.get(toHex(who) + toHex(usd.resourceId)) ?? 0n

    function moves() {
      const list: { name: string; plan: IntentPlan }[] = [], add = (name: string, f: () => IntentPlan) => { for (const plan of attempt(f)) list.push({ name, plan }) }
      for (const [i, v] of vaults(home.state).entries()) {
        const n = ' ' + i, says = (amount: bigint) => bridges[i]!.deposit(v, { from: m, to: m, amount }).outputs![0]!
        add('deposit' + n, () => bridges[i]!.deposit(v, { from: a, to: a, amount: 10n }))
        add('message' + n, () => ({ signers: [m], refs: [v], outputs: [says(30n)] }))
        if (home.state.objects.has(hex(debts[i]!))) add('debt' + n, () => settled(debts[i]!, v))
        add('close by deposit' + n, () => startClosing(v, { deposit: late }, a, home.now))
        add('return' + n, () => returnDeposit(v, late, null, m))
        for (const [k, s] of states.entries()) {
          add(`exit${n}`, () => payExit(v, s.exit, m))
          add(`claim${n}`, () => takeClaim(v, s.bobs, b))
          add(`return${n}`, () => returnDeposit(v, late, s.unminted, m))
          add(`close${n}`, () => startClosing(v, i ? s.others : s.bobs, b, home.now))
          add(`close by the other's claim${n}`, () => startClosing(v, i ? s.bobs : s.others, b, home.now))
          if (k !== 1) add(`show${n}`, () => showState(v, s.unminted, m))
        }
        for (const [who, by] of [['', members.slice(0, 3)], [' by half', members.slice(0, 2)], [' by another', others]] as const) add(`handover${who}${n}`, () => followHandover(v, hands(v, by), m))
      }
      return list
    }
    /** What an accepted transition did, and what of it is wrong, told by the states before and after alone. */
    function judge(plan: IntentPlan, after: LedgerState): { readonly did: string; readonly wrong: readonly string[] } {
      const did: string[] = [], out: string[] = [], no = (ok: boolean, what: string) => { if (!ok) out.push(what) }, now = home.now, x = plan.imports?.[0]?.from, shown = x && { root: x.attestation.domainStateRoot, throughMs: x.attestation.executedThroughMs }
      const same = (s: { root: Uint8Array; throughMs: bigint } | null | undefined, t: typeof s) => s ? !!t && equalBytes(s.root, t.root) && s.throughMs === t.throughMs : !t
      let owing = 0n
      for (const [i, v] of vaults(home.state).entries()) {
        const p = readVault(v)!, q = readVault(vaults(after)[i]!)!, me = accountOf(v), over = p.closing !== null && p.closing.sinceMs + WAIT <= now
        no(equalBytes(p.resourceId, q.resourceId) && equalBytes(p.claim!, q.claim!) && p.limit === q.limit && p.waitMs === q.waitMs && equalBytes(p.away.logId, q.away.logId) && equalBytes(p.away.domainIdHash, q.away.domainIdHash), 'other terms')
        const handed = !equalBytes(p.away.trust, q.away.trust) || p.away.era !== q.away.era || !same(p.away.base, q.away.base)
        if (handed) {
          const said = (plan.statements ?? []).filter(s => equalBytes(readHandover([s]).contract, v.objectId))
          const signed = members.filter(s => said.some(y => y.core.signers.some(k => equalBytes(k, s.principalId))))
          no(signed.length >= 3 && said.every(s => readHandover([s]).era === p.away.era), 'handed over by too few')
          no(!over && equalBytes(q.away.trust, committeeConfigHash(next)) && q.away.era === p.away.era + 1n && said.every(s => same(readHandover([s]).last, q.away.base)), 'handed over to somebody else')
        }
        const changed = (p.closing === null) !== (q.closing === null) || p.closing?.sinceMs !== q.closing?.sinceMs || !same(p.closing?.state, q.closing?.state)
        if (over) no(!changed, 'changed after it had closed')
        else if (changed && !p.closing) no(!handed && (!x || equalBytes('resourceId' in x.row ? x.row.resourceId : claim, bridges[i]!.claim.resourceId)) && q.closing!.sinceMs === now && (same(q.closing!.state, shown) || !shown && same(q.closing!.state, p.away.base)), 'closing begun wrong')
        else if (changed) {
          const s = handed ? q.away.base! : shown!
          no(s.throughMs > (p.closing!.state?.throughMs ?? -1n) && (q.closing ? same(q.closing.state, s) && q.closing.sinceMs === p.closing!.sinceMs && s.throughMs < p.closing!.sinceMs : s.throughMs >= p.closing!.sinceMs), 'closing went on wrong')
        }
        const paid = (plan.takes ?? []).filter(w => 'owner' in w.from && equalBytes(w.from.owner, me)).reduce((n, w) => n + w.amount, 0n)
        // What a debt pays it is a gift, and no message may count it
        const made = [...after.objects].filter(([k]) => !home.state.objects.has(k)).map(([, o]) => readMessage(o)).reduce((n, d) => n + (d?.kind === 'deposit' && equalBytes(d.vault, v.objectId) ? d.amount : 0n), 0n)
        const gift = home.state.objects.has(hex(debts[i]!)) && !after.objects.has(hex(debts[i]!)) ? 30n : 0n
        no(balance(after, me) + paid >= balance(home.state, me) + made + gift, 'a deposit nobody paid')
        no(made === 0n || !p.closing && !changed && !handed, 'a deposit into a vault that changes')
        const which = ' ' + 'AB'[i]
        if (handed) did.push('handover' + which)
        if (changed && !handed) did.push((!p.closing ? 'close' : q.closing ? 'show' : 'open') + which)
        if (made) did.push('deposit' + which)
        if (gift) did.push('debt' + which)
        if (paid === 0n) continue
        did.push('pay' + which)
        owing++
        no(!changed && !handed && (!p.closing || over), 'paid while something else happens')
        const [amount, who] = !x || x.row.kind === 'unused' ? [40n, a] as const : x.row.kind === 'account' ? [80n, b] as const : [20n, a] as const
        no(paid === amount && i === 0 && (balance(after, who) >= balance(home.state, who) + paid || equalBytes(who, b) && plan.signers.some(s => equalBytes(s, b))), 'paid somebody else')
        if (over) no(same(p.closing!.state, shown), 'paid by another state than the last')
        else no(x?.row.kind === 'object' && (same(p.away.base, shown) || equalBytes(p.away.trust, x.attestation.committeeConfigHash)), 'paid by a state nobody believed signed')
        no((x?.row.kind === 'unused' || !x) === !after.objects.has(hex(late)), 'a deposit returned and kept')
      }
      if (owing === 0n) no(home.state.objects.has(hex(late)) === after.objects.has(hex(late)), 'a message is gone')
      no(owing <= 1n, 'two paid by one row')
      return { did: did.sort().join(' + '), wrong: out }
    }

    const found: string[] = [], together = new Set<string>(), many = [0, 0]
    async function round(when: string) {
      const all = moves()
      const look = (name: string, plan: IntentPlan, drawn = false) => {
        const r = run(plan)
        if (r.code !== 'accepted') return false
        const { did, wrong } = judge(plan, r.state)
        if (!drawn) together.add(did)
        for (const what of wrong) found.push(`${when}: ${name}: ${what}`)
        return true
      }
      for (const [i, x] of all.entries()) {
        if (look(x.name, x.plan)) for (const [k, t] of (x.plan.takes ?? []).entries()) if (t.to instanceof Uint8Array)
          look(`${x.name}, payment taken`, { ...x.plan, takes: x.plan.takes!.map((y, j) => j === k ? { ...t, to: c } : y) })
        for (const y of all.slice(i + 1)) for (const plan of merged(x.plan, y.plan)) look(`${x.name} + ${y.name}`, plan)
        await new Promise(setImmediate)
      }
      for (const until = Date.now() + MS; Date.now() < until; await new Promise(setImmediate)) {
        const { name, plans } = several(all, () => true)
        for (const plan of plans) { many[0]!++; if (look(name, plan, true)) many[1]!++ }
      }
    }
    await round('open')
    const handed = run(followHandover(first, hands(first, members), m)).state, before = home.state
    run.keep()
    home.state = handed
    await round('handed over')
    home.state = before
    home.apply(startClosing(vaults(home.state)[0]!, { deposit: late }, a, home.now + 5n))
    home.now += 2n
    await later()
    await round('closing')
    home.apply(showState(vaults(home.state)[0]!, states[2]!.bobs, m))
    home.now += 10n
    await later()
    await round('alive')
    home.now += WAIT
    await round('closed')
    if (process.env.MEETING_MS) console.log(`seed ${SEED}: ${many[0]} transitions of three or four moves, of which ${many[1]} were accepted`)
    expect(found, `MEETING_SEED=${SEED} MEETING_MS=${MS}`).toEqual([])
    // Of two at once, one is always a debt that somebody settles, which pays into a vault and asks for nothing
    const changes = ['close A', 'close B', 'handover A', 'handover B', 'open A', 'show A'], releases = ['debt A', 'debt B']
    expect([...together].sort()).toEqual([...changes, ...releases, 'deposit A', 'deposit B', 'pay A', 'debt A + debt B', ...changes.flatMap(x => releases.map(y => [x, y].sort().join(' + ')))].sort())
  }, 900_000)
})
