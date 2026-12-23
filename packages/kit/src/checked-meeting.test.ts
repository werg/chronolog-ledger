import { describe, expect, it, vi } from 'vitest'
import { equalBytes, toHex, type Claim, type ResourceEntry, type VersionedObject } from '@chronolog-ledger/core'
import { ledgerStateRoot, type LedgerState } from '@chronolog-ledger/ledger-program'
import {
  accountOf, answer, ask, begin, CheckedBridge, closeChecked, credit, openCheckedVault, openTicket, payCheckedExit, post, postable, readCheckedVault, readNote, readPost, readQuestion, returnCheckedDeposit, sellTicket, stand, strike, takeBack,
  takeCheckedClaim, type Asks, type CheckedVaultTerms, type IntentPlan, type Shown, type Signer,
} from './index.js'
import { NEAR_MS } from './notes.js'
import { alice, bob, carol, L2, lie, mallory, people, poster, TERMS, trading, trust, usd } from './checked-world.js'
import { merged, trying } from './meeting.js'
import { TEST_LEDGER } from './testing.js'

/**
 * After the pairs, three or four moves at once are drawn at random, for so long at each time. To look longer:
 * MEETING_MS=600000 MEETING_SEED=7 npx vitest run packages/kit/src/checked-meeting.test.ts
 */
const SEED = Number(process.env.MEETING_SEED ?? 1), MS = Number(process.env.MEETING_MS ?? 1000)
let drawn = SEED
/** mulberry32. A plain linear congruential generator repeats itself in ways that miss whole kinds of combinations. */
const below = (n: number) => {
  drawn = (drawn + 0x6d2b79f5) | 0
  let x = Math.imul(drawn ^ (drawn >>> 15), 1 | drawn)
  x = (x + Math.imul(x ^ (x >>> 7), 61 | x)) ^ x
  return Math.floor(((x ^ (x >>> 14)) >>> 0) / 2 ** 32 * n)
}

interface Move { readonly name: string; readonly plan: IntentPlan }
const hex = (o: { objectId: Uint8Array }) => toHex(o.objectId)
const attempt = <T>(f: () => T): T[] => { try { return [f()] } catch { return [] } }

/** What is at home, by what it is. */
function read(state: LedgerState) {
  const all = state.objects.keys().map(k => state.objects.get(k)!), of = <T>(f: (o: VersionedObject) => T | null) => new Map(all.flatMap(o => { const x = f(o); return x ? [[hex(o), { object: o, ...x }] as const] : [] }))
  return { all, vaults: of(readCheckedVault), posts: of(readPost), questions: of(readQuestion),
    tickets: of(o => { const n = readNote(o); return n?.kind === 'ticket' ? n : null }), requests: of(o => { const n = readNote(o); return n?.kind === 'request' ? n : null }) }
}
type Home = ReturnType<typeof read>
const balance = (state: LedgerState, who: Uint8Array) => state.accounts.get(toHex(who) + toHex(usd.resourceId))?.balance ?? 0n

async function meetings() {
  const { w, deposit, exit } = await trading(), run = trying(w.home), started = ledgerStateRoot(w.history.states[0]!)
  // Two more vaults for the same ledger, of which one has not begun
  const open = (): VersionedObject => w.home.apply(openCheckedVault({ resourceId: usd.resourceId, away: L2, trust, rules: w.rules, limit: 900n, terms: TERMS }, carol.principalId))[0]!
  const [second] = w.home.apply(begin(open(), started, w.home.now)) as [VersionedObject], third = open()
  const bridges = new Map([w.vault, second, third].map(v => [hex(v), new CheckedBridge({ home: { ...TEST_LEDGER, resourceId: usd.resourceId, vault: v.objectId }, away: L2, trust })]))
  const { claim: false_, shown } = await lie(w), honest = w.claim(), lies = new Set([toHex(false_.to)])
  const sign = new Map<string, Awaited<ReturnType<typeof w.signed>>>()
  const signed = async (c: Claim) => { const k = toHex(c.to) + c.throughMs; if (!sign.has(k)) sign.set(k, await w.signed(c.to, c.throughMs)); return sign.get(k)! }
  const make = async (vault: VersionedObject, c: Claim, by: Signer, after?: VersionedObject) => w.home.apply(post(postable(vault), c, await signed(c), by.principalId, w.home.now, after))[0]!
  const asks = (p: VersionedObject, what: Asks, by: Signer) => w.home.apply(ask(p, what, by.principalId, w.home.now))[0]!
  const shows = (c: Claim, what: Asks): Shown | null => {
    const lied = lies.has(toHex(c.to))
    if ('data' in what) return lied ? { finding: { kind: 'data', claim: c }, evidence: { kind: 'data', steps: shown } } : w.history.showData(c)
    return 'step' in what && !lied ? w.history.showStep(c, Number(what.step)) : null
  }

  /** All that anyone may try now, allowed or not. */
  async function moves(): Promise<Move[]> {
    const h = read(w.home.state), now = w.home.now, list: Move[] = [], add = (name: string, f: () => IntentPlan) => { for (const plan of attempt(f)) list.push({ name, plan }) }
    const tell = (o: VersionedObject) => o.objectId.slice(0, 2).join('.')
    for (const v of h.vaults.values()) {
      const n = tell(v.object), bridge = bridges.get(hex(v.object))!, state = v.tip && w.history.states.find(s => equalBytes(ledgerStateRoot(s), v.tip!.root))
      add('begin ' + n, () => begin(v.object, false_.to, now))
      add('begin for them ' + n, () => ({ ...begin(v.object, false_.to, now), signers: [mallory.principalId] }))
      add('deposit ' + n, () => bridge.deposit(v.object, { from: alice.principalId, to: alice.principalId, amount: 10n }))
      // A message for what some other move pays into the vault
      for (const amount of [TERMS.fee, TERMS.bond]) add(`claim ${amount} paid into ${n}`, () => ({ signers: [mallory.principalId], refs: [v.object], outputs: [bridge.deposit(v.object, { from: mallory.principalId, to: mallory.principalId, amount }).outputs![0]!] }))
      for (const p of h.posts.values()) add(`stand ${n} by ${tell(p.object)}`, () => stand(v.object, p.object, mallory.principalId))
      if (state) {
        const at = { domainStateRoot: v.tip!.root, executedThroughMs: v.tip!.throughMs }, left = state.accounts.get(toHex(alice.principalId) + toHex(w.bridge.claim.resourceId))?.balance ?? 0n
        if (state.objects.has(hex(exit))) { const x = await w.show(exit, at); add('exit ' + n, () => payCheckedExit(v.object, x, mallory.principalId)) }
        if (left > 0n) {
          const x = await w.show({ kind: 'account', principalId: alice.principalId, resourceId: w.bridge.claim.resourceId, balance: left }, at)
          add('close ' + n, () => closeChecked(v.object, x, alice.principalId, now))
          add('claim ' + n, () => takeCheckedClaim(v.object, x, alice.principalId))
        }
        for (const d of h.all) if (bridge.messages.readDeposit(d)) {
          add(`close ${n} by deposit`, () => closeChecked(v.object, { deposit: d }, alice.principalId, now))
          const none = await w.show(bridge.unminted(d), at).catch(() => null)
          if (none) add(`return to ${n}`, () => returnCheckedDeposit(v.object, d, none, mallory.principalId))
        }
      }
      for (const c of [honest, false_]) if (now - c.throughMs <= TERMS.includeMs) { const s = await signed(c); add(`post ${lies.has(toHex(c.to)) ? 'lie ' : ''}${n}`, () => post(postable(v.object), c, s, mallory.principalId, now)) }
    }
    for (const p of h.posts.values()) {
      const n = tell(p.object)
      add('take back ' + n, () => takeBack(p.object))
      add('steal ' + n, () => ({ ...takeBack(p.object), signers: [mallory.principalId], outputs: [credit(mallory.principalId, ...p.object.resources as ResourceEntry[])] }))
      add('ask ' + n, () => ask(p.object, { step: 0n }, mallory.principalId, now))
      add('ask data ' + n, () => ask(p.object, { data: true }, mallory.principalId, now))
    }
    for (const q of h.questions.values()) {
      const p = h.posts.get(toHex(q.post)), n = tell(q.object)
      add('take back question ' + n, () => takeBack(q.object))
      if (!p) continue
      add(`strike ${tell(p.object)} by ${n}`, () => strike(p.object, q.object, mallory.principalId))
      add(`answer ${n}`, () => answer(q.object, p.object, 'data' in q.asks && p.shown ? null : shows(p.claim, q.asks), mallory.principalId, now))
    }
    for (const t of h.tickets.values()) add('sell ticket', () => sellTicket(t.object, mallory.principalId, { resourceId: usd.resourceId, amount: 1n }))
    return list
  }

  /** What an accepted transition did wrong, told by the states before and after alone. */
  function wrong(plan: IntentPlan, after: LedgerState): string[] {
    const a = read(w.home.state), b = read(after), now = w.home.now, out: string[] = [], no = (ok: boolean, what: string) => { if (!ok) out.push(what) }
    const near = (t: bigint) => t >= now - NEAR_MS && t <= now + NEAR_MS, signs = (who: Uint8Array) => plan.signers.some(s => equalBytes(s, who)), old = (t: bigint, ms: bigint) => t + ms <= now
    const gone = [...a.posts.values()].filter(p => !b.posts.has(hex(p.object))), ended = [...a.questions.values()].filter(q => !b.questions.has(hex(q.object)))
    for (const v of a.vaults.values()) {
      const n = b.vaults.get(hex(v.object))
      if (!n) { out.push('a vault is gone'); continue }
      const fixed = ({ tip: _t, closing: _c, object: _o, ...rest }: CheckedVaultTerms & { object: unknown }) => rest, me = accountOf(v.object)
      expect(fixed(n)).toEqual(fixed(v))
      const tip = JSON.stringify([n.tip, v.tip].map(t => t && [toHex(t.root), toHex(t.post), String(t.throughMs)])), moved = JSON.parse(tip)[0]?.join() !== JSON.parse(tip)[1]?.join()
      if (moved && !v.tip) no(equalBytes(n.tip!.post, new Uint8Array(32)) && signs(v.founder), 'begun by somebody else')
      else if (moved) {
        const p = n.tip && a.posts.get(toHex(n.tip.post))
        if (!p) out.push('a state by no post')
        else {
          no(old(p.atMs, TERMS.finalMs), 'a state before its time')
          no(equalBytes(p.vault, v.object.objectId) && equalBytes(p.base, v.tip!.post) && equalBytes(p.claim.to, n.tip!.root) && p.claim.throughMs === n.tip!.throughMs, 'another post\'s state')
          no(!b.posts.has(hex(p.object)), 'a post that stood is still there')
        }
      }
      if (v.closing === null && n.closing !== null) no(old(v.tip!.throughMs, TERMS.closeMs) && near(n.closing), 'closing too early')
      if (v.closing !== null && n.closing !== v.closing) no(n.closing === null && moved && n.tip!.throughMs >= v.closing && !old(v.closing, TERMS.closeMs), 'closing ended')
      // Whatever is paid in for a question or a post belongs to nobody, and so is no deposit
      const bridge = bridges.get(hex(v.object))!, mine = (h: Home) => h.all.filter(o => { const d = bridge.messages.readDeposit(o); return d && equalBytes(vaultOf(o), v.object.objectId) })
      const made = mine(b).filter(o => !a.all.some(x => hex(x) === hex(o))).reduce((n, o) => n + bridge.messages.readDeposit(o)!.amount, 0n)
      const about = (id: Uint8Array) => { const p = a.posts.get(toHex(id)); return p && equalBytes(p.vault, v.object.objectId) ? p : null }
      const forfeits = gone.filter(p => about(p.object.objectId) && !old(p.atMs, TERMS.finalMs)).length, fees = ended.filter(q => { const p = about(q.post); return p && b.posts.has(toHex(q.post)) && q.backMs > now }).length
      const paid = (plan.withdrawals ?? []).filter(x => equalBytes(x.principalId, me)).reduce((n, x) => n + x.amount, 0n)
      no(balance(after, me) + paid >= balance(w.home.state, me) + made + BigInt(forfeits) * TERMS.bond + BigInt(fees) * TERMS.fee, 'money that is nobody\'s was taken')
      if (paid > 0n) {
        no(!moved && (v.closing === null || old(v.closing, TERMS.closeMs)), 'paid while something else happens')
        const x = plan.imports?.[0]?.from
        no(plan.imports?.length === 1 && equalBytes(x!.attestation.domainStateRoot, v.tip!.root), 'paid by another state')
        const row = x?.row, owed = row?.kind === 'object' ? (equalBytes(row.object.objectId, exit.objectId) ? [100n, bob] as const : null) : row?.kind === 'account' ? [row.balance, alice] as const : [100n, alice] as const
        no(owed !== null && owed[0] === paid && (row?.kind === 'account' && signs(owed[1].principalId) || balance(after, owed[1].principalId) >= balance(w.home.state, owed[1].principalId) + paid), 'paid somebody else')
      }
    }
    for (const p of b.posts.values()) {
      const was = a.posts.get(hex(p.object))
      if (!was) { no(near(p.atMs) && !p.shown, 'a post with a past'); continue }
      if (p.object.version === was.object.version) continue
      no(!was.shown && p.shown && near(p.atMs) && equalBytes(p.claim.to, was.claim.to) && !old(was.atMs, TERMS.finalMs) && ended.some(q => equalBytes(q.post, p.object.objectId) && 'data' in q.asks), 'a post went on for no reason')
    }
    for (const p of gone) {
      const stood = [...b.vaults.values()].some(v => v.tip && equalBytes(v.tip.post, p.object.objectId))
      no(old(p.atMs, TERMS.finalMs) ? stood || signs(p.by) && old(p.atMs, TERMS.finalMs + TERMS.answerMs) : !stood && ended.some(q => equalBytes(q.post, p.object.objectId) && old(q.atMs, TERMS.answerMs)), 'a post is gone for no reason')
    }
    for (const q of ended) {
      const p = a.posts.get(toHex(q.post)), over = old(q.atMs, TERMS.answerMs)
      if (old(q.backMs, 0n) && signs(q.by)) continue
      if (!p) { out.push('a question about nothing was settled'); continue }
      if (b.posts.has(toHex(q.post))) no(!over && !('step' in q.asks && lies.has(toHex(p.claim.to))), 'an answer nobody has')
    }
    for (const t of a.tickets.values()) { const n = b.tickets.get(hex(t.object)); no(!!n && (equalBytes(n.holder, t.holder) || signs(t.holder)), 'a ticket was taken') }
    no([...a.requests.keys()].every(k => b.requests.has(k)), 'a request is gone')
    return out
  }
  /** The vault a message is for. */
  const vaultOf = (o: VersionedObject) => [...read(w.home.state).vaults.values()].find(v => toHex(o.datum).includes(hex(v.object)))!.object.objectId
  /** What a move has to do with: the objects it uses or reads, and theirs that it pays. */
  const touches = ({ inputs = [], refs = [], outputs = [] }: IntentPlan) => {
    const ids = [...inputs.map(x => x.object), ...refs], people_ = people.map(x => toHex(x.principalId))
    return new Set([...ids.map(hex), ...ids.map(x => toHex(accountOf(x))), ...outputs.flatMap(o => o.ownership.kind === 'ownedByPrincipal' ? [toHex(o.ownership.principalId)] : [])].filter(x => !people_.includes(x)))
  }

  const found: string[] = [], accepted = new Set<string>()
  let tried = 0, turn = 0, many = [0, 0]
  /** Every move, and every two of them at once that have something to do with each other. Of the others, one pair in ten. Then more at once, at random. */
  async function round(when: string) {
    const all = (await moves()).map(m => ({ ...m, touches: touches(m.plan) }))
    const look = (name: string, plan: IntentPlan) => {
      const r = run(plan)
      tried++
      if (r.code !== 'accepted') return false
      accepted.add(name.replace(/ \d+\.\d+/g, ''))
      for (const what of wrong(plan, r.state)) found.push(`${when}: ${name}: ${what}`)
      return true
    }
    for (const [i, a] of all.entries()) {
      // Alone, and with each payment going to someone else
      if (look(a.name, a.plan)) for (const [k, o] of a.plan.outputs!.entries()) if (o.toAccount)
        look(`${a.name}, payment ${k} taken`, { ...a.plan, outputs: a.plan.outputs!.map((x, j) => j === k ? { ...o, ownership: credit(poster.principalId).ownership } : x) })
      for (const b of all.slice(i + 1)) if ([...a.touches].some(x => b.touches.has(x)) || ++turn % 10 === 0) for (const plan of merged(a.plan, b.plan)) look(`${a.name} + ${b.name}`, plan)
      await new Promise(setImmediate)
    }
    const meet = (a: typeof all[number], b: typeof a) => a !== b && [...a.touches].some(x => b.touches.has(x))
    for (const until = Date.now() + MS; Date.now() < until; await new Promise(setImmediate)) {
      const at = [all[below(all.length)]!]
      for (const n = 3 + Number(below(4) === 0); at.length < n;) {
        const next = all.filter(b => !at.includes(b) && at.some(a => meet(a, b)))
        if (!next.length) break
        at.push(next[below(next.length)]!)
      }
      if (at.length < 3) continue
      for (const plan of at.slice(1).reduce((plans, b) => plans.flatMap(a => merged(a, b.plan)), [at[0]!.plan])) { many[0]!++; if (look(at.map(a => a.name).join(' + '), plan)) many[1]!++ }
    }
  }
  return { w, second, deposit, exit, honest, false_, make, asks, lied: shown, moves, run, round, wrong, found, accepted, tried: () => tried, many }
}

describe('whatever meets in one transition', () => {
  it('leaves a checked vault, its posts and its questions as they should be', async () => {
    // The ids of what is made decide in which order guards are asked: with these drawn too, a seed says it all
    vi.spyOn(globalThis.crypto, 'getRandomValues').mockImplementation(xs => { const b = xs as unknown as Uint8Array; for (let i = 0; i < b.length; i++) b[i] = below(256); return xs })
    const m = await meetings(), { w } = m
    w.home.apply(openTicket(w.vault.objectId, alice.principalId, carol.principalId))
    const good = await m.make(w.vault, m.honest, poster), bad = await m.make(w.vault, m.false_, mallory), other = await m.make(m.second, m.false_, mallory)
    m.asks(good, { step: 0n }, alice)
    m.asks(bad, { step: 0n }, alice)
    const data = m.asks(bad, { data: true }, mallory)
    m.asks(other, { step: 0n }, mallory)
    await m.round('soon')
    // Mallory's steps are shown, and that post's time begins again; the other questions are overdue
    w.wait(TERMS.answerMs - 1n)
    w.home.apply(answer(data, bad, { finding: { kind: 'data', claim: m.false_ }, evidence: { kind: 'data', steps: m.lied } }, mallory.principalId, w.home.now))
    w.wait(1n)
    await m.round('overdue')
    w.wait(TERMS.finalMs - TERMS.answerMs)
    await m.round('final')
    // Were it a moment earlier, this would be told as wrong
    const stands = stand(w.vault, good, mallory.principalId), stood = m.run(stands)
    expect([stood.code, m.wrong(stands, stood.state)]).toEqual(['accepted', []])
    w.wait(-1n)
    expect(m.wrong(stands, stood.state)).toContain('a state before its time')
    w.wait(1n)
    w.stand(good)
    await m.round('stood')
    w.wait(TERMS.answerMs)
    await m.round('late')
    w.wait(TERMS.closeMs)
    await m.round('silent')
    w.vault = w.home.apply(closeChecked(w.vault, { deposit: m.deposit }, alice.principalId, w.home.now))[0]!
    await m.make(w.vault, w.history.claim(w.history.steps.length, w.history.steps.length, w.home.now), poster)
    await m.round('closing')
    w.wait(TERMS.closeMs)
    await m.round('closed')
    if (process.env.MEETING_MS) console.log(`seed ${SEED}: ${m.tried()} transitions, ${m.many[0]} of them of three or four moves, of which ${m.many[1]} were accepted`)
    expect(m.found, `MEETING_SEED=${SEED} MEETING_MS=${MS}`).toEqual([])
    // Nothing is found where nothing is tried: each kind of move went through at some time, and so did pairs of them
    for (const move of ['begin', 'deposit', 'post', 'post lie', 'ask', 'ask data', 'answer', 'strike by', 'stand by', 'take back', 'take back question', 'exit', 'close', 'close by deposit', 'claim', 'sell ticket',
      'stand by + strike by', 'stand by + answer', 'stand by + stand by', 'stand by + take back', 'close + strike by', 'answer + answer', 'strike by + strike by']) expect(m.accepted).toContain(move)
  }, 900_000)
})
