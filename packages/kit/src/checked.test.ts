import { afterEach, describe, expect, it } from 'vitest'
import {
  array, committeeConfigHash, committeeOf, decodeLedgerConfig, encodeEvidence, encodeLedgerCbor, encodeLedgerConfig, encodeVersionedObject, FINDING, encodeFinding, encodeLedgerRules, encodeTransaction, heldRef, sha256, rulesHash, toCbor, transactionHash, utf8,
  type Claim, type LedgerRules, type VersionedObject,
} from '@chronolog-ledger/core'
import { consumedKey, firstFalseStep, objectKey, verifying, type LedgerState, type RowKey } from '@chronolog-ledger/ledger-program/world'
import {
  answer, ask, begin, closeChecked, credit, followCheckedHandover, openCheckedVault, openTicket, pay, payCheckedExit, post, postable, posts, readCheckedVault, readNote, readPost, request, returnCheckedDeposit, sellTicket, stand, strike, takeBack,
  takeCheckedClaim, vault, type IntentPlan, type Shown, type Signer,
} from './index.js'
import { UNIT } from './codec.js'
import { alice, bob, carol, code, committee, DAY, heirs, HOUR, keeper, L2, lie, mallory, members, NOT_NOW, poster, TERMS, trading, trust, usd, world } from './checked-world.js'
import { signStatement } from './intent.js'
import { merged } from './meeting.js'
import { TEST_LEDGER, testSigner } from './testing.js'

/** The most a transaction of a checkable ledger may be, with all it reads (Spec 07 §7). */
const CHECKABLE_BYTES = 512 * 1024
const row = (o: VersionedObject) => encodeLedgerCbor(encodeVersionedObject(o))
/** Where the marker of an object is that was used up. */
const used = (o: VersionedObject): RowKey => consumedKey(heldRef(o))
/** A state in which `o` is still there, or was used up. */
const holding = (state: LedgerState, o: VersionedObject) => state.with([...objectKey(heldRef(o)), row(o)], [...used(o), null])

/** The vault and the post both refuse this, and which is asked first depends on their ids. */
const EARLY: unknown = expect.stringMatching(/^predicate:rejected\((1511|1606)\)$/)

// Nothing here waits for anything, and the test runner wants to be heard now and then
afterEach(() => new Promise<void>(done => setImmediate(done)))

describe('a checked vault', () => {
  it('pays an exit once a state with it stood, and not before', async () => {
    const { w, exit } = await trading(), x = await w.away.export(exit, committee, members)
    expect(code(w.home, payCheckedExit(w.vault, x, carol.principalId))).toBe('predicate:rejected(1508)')
    const p = await w.post()
    w.wait(TERMS.finalMs - 1n)
    expect(code(w.home, stand(w.vault, p, bob.principalId))).toEqual(EARLY)
    w.wait(1n)
    w.stand(p)
    // The bond is back, and the proof is made from the state that stood
    expect(w.has(poster)).toBe(1000n)
    const shown = await w.show(exit)
    w.home.apply(payCheckedExit(w.vault, shown, carol.principalId))
    expect([w.has(bob), w.inside()]).toEqual([100n, 200n])
    expect(code(w.home, payCheckedExit(w.vault, shown, alice.principalId))).toBe('import:already_used')
  })

  it('answers a question about any step, which leaves the fee to the poster and to nobody', async () => {
    const { w } = await trading(), p = await w.post(), claim = readPost(p)!.claim
    expect(claim.count).toBe(2n)
    for (const step of [0, 1]) {
      const q = w.ask(p, { step: BigInt(step) })
      // Shown for the other step, by someone who makes it up, or not at all, it is no answer
      const other = w.history.showStep(claim, 1 - step), own = w.history.showStep(claim, step)
      expect(code(w.home, answer(q, p, other, poster.principalId, w.home.now))).toBe('predicate:rejected(1605)')
      expect(code(w.home, answer(q, p, { ...own, evidence: other.evidence }, poster.principalId, w.home.now))).toBe('finding:not_found')
      expect(code(w.home, answer(q, p, null, poster.principalId, w.home.now))).toBe('predicate:rejected(1605)')
      expect(code(w.home, answer(q, p, { ...own, evidence: { ...own.evidence, witness: Uint8Array.of(0x80) } as Shown['evidence'] }, poster.principalId, w.home.now))).toBe('finding:not_found')
      w.home.apply(answer(q, p, own, carol.principalId, w.home.now))
    }
    expect([w.has(alice), w.has(poster), w.inside()]).toEqual([700n - 8n, 900n + 4n, 300n + 4n])
    expect(() => w.ask(p, { step: 2n })).toThrow('predicate:rejected(1603)')
    w.wait(TERMS.finalMs)
    w.stand(p)
  })

  it('strikes a post of a false state by the step nobody can show, and whoever posted pays', async () => {
    const { w } = await trading(), { claim, shown } = await lie(w), p = await w.post(claim, mallory)
    const index = firstFalseStep(w.rules, w.history.states[0]!, claim, shown, w.home.state)
    expect(index).toBe(0)
    const q = w.ask(p, { step: 0n })
    // The best a liar has: a true step, dressed up as the one asked for
    const real = w.history.showStep(w.claim(), 1), evidence = { ...real.evidence, input: shown[0]!.input, after: claim.to, path: [], before: null } as Shown['evidence']
    expect(code(w.home, answer(q, p, { finding: { kind: 'step', claim, index: 0n }, evidence }, mallory.principalId, w.home.now))).toBe('finding:not_found')
    expect(code(w.home, strike(p, q, bob.principalId))).toMatch(NOT_NOW)
    w.wait(TERMS.answerMs)
    w.home.apply(strike(p, q, bob.principalId))
    // Half of the bond to who asked, half to nobody: a liar who asks themselves first still pays that
    expect([w.has(mallory), w.has(alice), w.inside()]).toEqual([900n, 700n + 50n, 300n + 50n])
    w.wait(TERMS.finalMs)
    expect(code(w.home, stand(w.vault, p, mallory.principalId))).toBe('object:already_consumed')
  })

  /** Found by the lead's review: the vault left a post's time to the post, whose guard looked at it in one branch of two. */
  describe('goes by no post before its time', () => {
    /** A false state in which mallory has asked for 200 that they never had, posted by them, and what they would be paid by it. */
    async function robbery() {
      const { w } = await trading(), { away } = w, { state: rich } = await lie(w), real = away.state, held = away.history
      Object.assign(away, { state: rich, history: null })
      const [exit] = away.apply(w.bridge.exit({ from: mallory.principalId, to: mallory.principalId, amount: 200n })) as [VersionedObject], state = away.state
      Object.assign(away, { state: real, history: held })
      const { claim, shown } = await lie(w, () => [{ ...w.history.steps.at(-1)!, after: state.root }]), to = state.root, false_ = { ...claim, to }
      const made = await w.post(false_, mallory)
      /** `other` uses the post up while the vault takes its state: with the bond paid as the one has it, or the other. */
      const meets = (other: IntentPlan) => merged(stand(w.vault, made, mallory.principalId), other).map(plan => code(w.home, plan))
      const rob = async () => {
        Object.assign(away, { state })
        const x = await away.export(exit, committee, members, { domainStateRoot: w.terms.tip!.root, executedThroughMs: w.terms.tip!.throughMs })
        Object.assign(away, { state: real })
        w.home.apply(payCheckedExit(w.vault, x, mallory.principalId))
      }
      return { w, made, claim: false_, shown, meets, rob }
    }
    /** With both payments it would not balance. Otherwise the guard that comes first refuses it. */
    const refused = (codes: string[]) => expect(codes).toEqual([EARLY, EARLY, 'conservation:mismatch'])
    it('while its steps are shown', async () => {
      const { w, made, claim, shown, meets, rob } = await robbery(), q = w.ask(made, { data: true }, mallory)
      const shows = answer(q, made, { finding: { kind: 'data', claim }, evidence: { kind: 'data', steps: shown } }, mallory.principalId, w.home.now)
      expect(code(w.home, shows)).toBe('accepted')
      refused(meets(shows))
      await expect(rob()).rejects.toThrow()
    })
    it('while its own poster strikes it', async () => {
      const { w, made, meets, rob } = await robbery(), q = w.ask(made, { step: 0n }, mallory)
      w.wait(TERMS.answerMs)
      const struck = strike(made, q, mallory.principalId)
      expect(code(w.home, struck)).toBe('accepted')
      refused(meets(struck))
      await expect(rob()).rejects.toThrow()
    })
    it('and what one false state is worth, when nobody looked in time', async () => {
      const { w, made, rob } = await robbery()
      w.wait(TERMS.finalMs)
      w.stand(made)
      await rob()
      expect([w.has(mallory), w.inside()]).toEqual([1000n + 200n, 100n])
    })
  })

  it('takes no part of a bond or a fee for a deposit', async () => {
    const { w } = await trading(), { claim } = await lie(w), p = await w.post(claim, mallory), honest = await w.post(), q = w.ask(p, { step: 0n }, mallory), asked = w.ask(honest, { step: 0n }, mallory)
    const mine = (amount: bigint): IntentPlan => ({ signers: [mallory.principalId], refs: [w.vault], outputs: [w.bridge.deposit(w.vault, { from: mallory.principalId, to: mallory.principalId, amount }).outputs![0]!] })
    const answered = answer(asked, honest, w.history.showStep(readPost(honest)!.claim, 0), mallory.principalId, w.home.now)
    for (const plan of merged(answered, mine(TERMS.fee))) expect(code(w.home, plan)).toBe('predicate:rejected(1505)')
    w.wait(TERMS.answerMs)
    const struck = strike(p, q, mallory.principalId)
    for (const plan of merged(struck, mine(TERMS.bond))) expect(code(w.home, plan)).toBe('predicate:rejected(1505)')
    w.home.apply(struck)
    expect(w.inside()).toBe(300n + TERMS.bond)
  })

  it('gives everyone another whole round when the steps had to be asked for, however late that was', async () => {
    const { w } = await trading(), { claim, shown } = await lie(w), made = await w.post(claim, mallory)
    w.wait(TERMS.askMs - 1n)
    const data = w.ask(made, { data: true }), again = w.ask(made, { data: true }, poster)
    w.wait(TERMS.answerMs - 1n)
    // The last moment to answer. What is shown must be the steps the claim commits to
    const show = (steps: typeof shown): Shown => ({ finding: { kind: 'data', claim }, evidence: { kind: 'data', steps } })
    expect(code(w.home, answer(data, made, show([...shown, ...shown]), mallory.principalId, w.home.now))).toBe('finding:not_found')
    expect(code(w.home, answer(data, made, show(w.history.steps.slice()), mallory.principalId, w.home.now))).toBe('finding:not_found')
    const [p] = w.home.apply(answer(data, made, show(shown), mallory.principalId, w.home.now)) as [VersionedObject], at = w.home.now
    expect(readPost(p)).toEqual({ ...readPost(made)!, shown: true, atMs: at })
    // Whoever else asked for the same is answered by that, and it cannot be asked for again
    w.home.apply(answer(again, p, null, mallory.principalId, w.home.now))
    expect(() => w.ask(p, { data: true })).toThrow('predicate:rejected(1603)')
    // The whole time to ask, to answer and to strike runs once more, and what stands ran out of all of it
    w.wait(TERMS.askMs - 1n)
    const q = w.ask(p, { step: 0n })
    w.wait(TERMS.answerMs - 1n)
    expect(code(w.home, strike(p, q, bob.principalId))).toMatch(NOT_NOW)
    w.wait(1n)
    expect(code(w.home, stand(w.vault, p, mallory.principalId))).toEqual(EARLY)
    w.home.apply(strike(p, q, bob.principalId))
  })

  it('strikes a post whose steps are kept back', async () => {
    const { w } = await trading(), p = await w.post(), q = w.ask(p, { data: true })
    w.wait(TERMS.answerMs)
    expect(code(w.home, answer(q, p, w.history.showData(readPost(p)!.claim), poster.principalId, w.home.now))).toMatch(NOT_NOW)
    w.home.apply(strike(p, q, bob.principalId))
  })

  it('lets no question be asked late, and none be made to vanish', async () => {
    const { w } = await trading(), { claim } = await lie(w), p = await w.post(claim, mallory), q = w.ask(p, { step: 0n })
    w.wait(TERMS.answerMs)
    // Mallory shows the steps to have the overdue question used up on the way, and the post go on without it
    const data = w.ask(p, { data: true }, mallory), shows = answer(data, p, { finding: { kind: 'data', claim }, evidence: { kind: 'data', steps: [{ ...w.history.steps.at(-1)!, after: claim.to }] } }, mallory.principalId, w.home.now)
    expect(code(w.home, shows)).toBe('accepted')
    const swallowed = strike(p, q, mallory.principalId)
    expect(code(w.home, { ...shows, inputs: [...shows.inputs!, swallowed.inputs![1]!], outputs: [...shows.outputs!, ...swallowed.outputs!.filter(o => o.allocatedTo === q)] })).toBe('predicate:rejected(1605)')
    // Nor can a question or a struck post go on as a post
    const forged = { ...shows.outputs![0]!, resources: [] as [], successorOf: q }
    expect(code(w.home, { ...swallowed, outputs: [...swallowed.outputs!, forged] })).toMatch(/rejected\(160[05]\)/)
    w.wait(TERMS.askMs)
    expect(() => w.ask(p, { step: 0n })).toThrow('predicate:rejected(1603)')
    // The question outlives everything but a strike
    expect(code(w.home, takeBack(q))).toBe('predicate:rejected(1605)')
    w.home.apply(strike(p, q, bob.principalId))
  })

  it('goes by the certificate of the committee it knows, for the ledger, rules and terms it has', async () => {
    const { w } = await trading(), claim = w.claim(), v = postable(w.vault), signed = await w.signed(claim.to, claim.throughMs), outcome = (x: typeof v, c = claim, s = signed) => code(w.home, post(x, c, s, poster.principalId, w.home.now))
    expect(outcome(v)).toBe('accepted')
    const others = [5, 6, 7, 8].map(n => testSigner('member ' + n))
    expect(outcome(v, claim, await w.signed(claim.to, claim.throughMs, committeeOf(others), others))).toBe('finding:not_found')
    expect(outcome(v, claim, await w.signed(claim.to, claim.throughMs, committee, members.slice(0, 2)))).toBe('finding:not_found')
    expect(outcome(v, { ...claim, to: claim.from })).toBe('finding:not_found')
    expect(outcome({ ...v, terms: { ...v.terms, askMs: HOUR } })).toBe('predicate:rejected(1602)')
    expect(outcome({ ...v, away: { ...v.away, rules: claim.from } }, { ...claim, rules: claim.from })).toBe('predicate:rejected(1602)')
    expect(outcome({ ...v, tip: { ...v.tip!, post: claim.from } })).toBe('predicate:rejected(1602)')
    expect(outcome(v, { ...claim, from: claim.to })).toBe('predicate:rejected(1602)')
    // From the future
    w.away.now += DAY
    expect(outcome(v, w.claim(), await w.signed(claim.to, w.away.now))).toBe('predicate:rejected(1601)')
  })

  it('shows a step only as the rules and times the vault has would have it', async () => {
    const { w } = await trading(), claim = w.claim(), own = w.history.showStep(claim, 0), shows = (finding: Shown['finding'], raw: Uint8Array) => {
      const { transaction } = w.home.sign({ signers: [alice.principalId], findings: [{ finding, evidence: own.evidence }] }), { code } = w.home.run(transaction, [raw])
      if (code !== 'accepted') expect(code).toBe('finding:not_found')
      return code === 'accepted'
    }, holds = (claim: Claim, evidence: Shown['evidence'], index = 0n) => shows({ kind: 'step', claim, index }, encodeEvidence(evidence))
    const e = own.evidence as Extract<Shown['evidence'], { kind: 'step' }>
    expect(holds(claim, e)).toBe(true)
    // A rule changed, such as whose word on other ledgers counts; or another program, which nobody here has
    const others: LedgerRules[] = [{ ...w.rules, config: encodeLedgerConfig({ ...decodeLedgerConfig(w.rules.config), sources: [{ ...TEST_LEDGER, committeeConfigHash: trust }] }) }, { ...w.rules, module: claim.to }]
    for (const rules of others) {
      expect(holds(claim, { ...e, rules: encodeLedgerRules(rules) })).toBe(false)
      expect(holds({ ...claim, rules: rulesHash(rules) }, { ...e, rules: encodeLedgerRules(rules) })).toBe(rules === others[0])
    }
    // Dated after the state, or long before the last one
    expect(holds({ ...claim, throughMs: w.away.now - 1n }, e)).toBe(false)
    expect(holds({ ...claim, fromMs: w.away.now + HOUR + 1n, throughMs: w.away.now + DAY }, e)).toBe(false)
    expect(holds(claim, e, 1n)).toBe(false)
    expect(holds({ ...claim, count: 1n }, e)).toBe(false)
    expect(holds({ ...claim, from: claim.to }, e)).toBe(false)
    // The witness is needed whole, as it is
    const changed = (at: number) => { const w = e.witness.slice(); w[at]! ^= 1; return w }, every = Math.ceil(e.witness.length / 60)
    for (const witness of [new Uint8Array(), e.witness.slice(0, -1), ...Array.from({ length: Math.floor(e.witness.length / every) }, (_, i) => changed(i * every)), changed(e.witness.length - 1)])
      expect(holds(claim, { ...e, witness })).toBe(false)
    // Garbage is no evidence, and no fault either
    const raw = encodeEvidence(e)
    for (let i = 0; i < raw.length; i += Math.ceil(raw.length / 60)) {
      const bad = raw.slice()
      bad[i]! ^= 0x41
      expect(shows(own.finding, bad)).toBe(false)
    }
    expect(shows(own.finding, raw.slice(0, -1))).toBe(false)
  })

  it('takes nobody\'s word for a deposit here, not even its own committee\'s', async () => {
    const { w } = await trading()
    // Home's own quorum signs a deposit that never was, and the away ledger, which believes it, mints
    const state = w.home.state, m = w.bridge.deposit(w.vault, { from: mallory.principalId, to: mallory.principalId, amount: 500n })
    const [made] = w.home.apply(m) as [VersionedObject], x = await w.home.export(made, committee, members)
    w.home.state = state
    const plan = w.bridge.receive(w.peer, x, mallory.principalId)
    // Whoever asks home finds no such object
    expect(() => w.away.apply(plan)).toThrow('import:not_so')
    expect(w.away.outcome(plan)).toBe('accepted')
    // A real one still counts when it has been used up since
    const [again] = w.home.apply(w.bridge.deposit(w.vault, { from: alice.principalId, to: alice.principalId, amount: 5n })) as [VersionedObject], real = await w.home.export(again, committee, members)
    w.home.state = w.home.state.with([...objectKey(heldRef(again)), null], [...used(again), encodeLedgerCbor(toCbor({ txId: again.objectId, factId: again.objectId, authorTimeMs: 1n, object: sha256(row(again)) }))])
    w.away.apply(w.bridge.receive(w.peer, real, alice.principalId))
  })

  /** What the review by the ecosystem session broke: each passed something unchecked off as checked. */
  describe('takes nothing unchecked for checked', () => {
    it('no finding that somebody signed', async () => {
      const { w } = await trading(), p = await w.post(), claim = readPost(p)!.claim, q = w.ask(p, { step: 0n })
      const signed = (f: Shown['finding']) => signStatement(TEST_LEDGER, FINDING, encodeFinding(f), [mallory])
      expect(code(w.home, { ...answer(q, p, null, mallory.principalId, w.home.now), statements: [signed({ kind: 'step', claim, index: 0n })] })).toBe('statement:malformed')
      const root = sha256(utf8('a state nobody signed')), { findings: _, ...bare } = post(postable(w.vault), { ...claim, to: root }, await w.signed(claim.to, claim.throughMs), mallory.principalId, w.home.now)
      const says = signed({ kind: 'signed', log: w.terms.away.logId, domain: w.terms.away.domainIdHash, committee: trust, root, throughMs: claim.throughMs })
      expect(code(w.home, { ...bare, statements: [says] })).toBe('statement:malformed')
    })
    it('no transaction for one that neither runs nor is refused, which nobody could show either way', async () => {
      const { w, deposit } = await trading(), state = w.away.state, x = await w.home.export(deposit, committee, members), seen = new Map<string, number>()
      const plans = [w.bridge.exit({ from: alice.principalId, to: bob.principalId, amount: 7n }), pay({ from: alice.principalId, to: bob.principalId, resourceId: w.bridge.claim.resourceId, amount: 1n }), w.bridge.receive(w.peer, x, carol.principalId)]
      let random = 7
      const next = (n: number) => { random = (random * 48271) % 2147483647; return random % n }
      for (const plan of plans) {
        const good = encodeTransaction(w.away.transaction(plan))
        for (let i = 0; i < 1500; i++) {
          const bad = good.slice()
          // Most of the bytes are keys and signatures, whose check is left out here so that more is reached
          for (let k = 0; k <= next(3); k++) bad[next(2) ? next(1200) : next(bad.length)] = next(256)
          const r = verifying(() => true, () => state.run(w.rules, { transaction: bad, atMs: w.away.now, factId: w.rules.logId, request: w.rules.logId }))
          if (r.ok) r.state.drop()
          seen.set(r.code, (seen.get(r.code) ?? 0) + 1)
        }
      }
      expect(seen.size).toBeGreaterThan(10)
    }, 180_000)
    it('no error for a refusal', async () => {
      const { w } = await trading(), t = w.away.transaction(w.bridge.exit({ from: alice.principalId, to: alice.principalId, amount: 50n })), omitted = transactionHash(encodeTransaction(t))
      const [note] = w.home.apply(request(w.vault.objectId, t, alice.principalId, w.home.now)) as [VersionedObject]
      w.wait(DAY)
      const p = await w.post(), claim = readPost(p)!.claim, q = w.ask(p, { omitted }, alice, note), honest = w.history.showRefused(claim, t)
      const evidence = honest.evidence as Extract<Shown['evidence'], { kind: 'refused' }>
      // The state takes it, so nothing shows that it does not: no table that is not one, none at all, no rules or transaction that are none
      for (const bad of [{}, { witness: encodeLedgerCbor(array([array([])])) }, { witness: encodeLedgerCbor(array([])) }, { witness: Uint8Array.of(0xff) }, { rules: Uint8Array.of(0x80) }, { transaction: Uint8Array.of(0x80) }])
        expect(code(w.home, answer(q, p, { ...honest, evidence: { ...evidence, ...bad } }, poster.principalId, w.home.now))).toBe('finding:not_found')
    })
    it('no object it once had for one that said something else', async () => {
      const { w } = await trading(), one = { resourceId: usd.resourceId, amount: 1n }, hers = { kind: 'ownedByPrincipal' as const, principalId: mallory.principalId }
      const [coin] = w.home.apply({ signers: [mallory.principalId], withdrawals: [{ principalId: mallory.principalId, ...one }], outputs: [{ ownership: hers, resources: [one] }] }) as [VersionedObject]
      w.home.apply({ signers: [mallory.principalId], inputs: [{ object: coin }], outputs: [{ ownership: hers, resources: [one] }] })
      // The home quorum signs a state in which the coin, long used up, is a deposit of 500
      const now = w.home.state, said = w.bridge.deposit(w.vault, { from: mallory.principalId, to: mallory.principalId, amount: 500n }).outputs![0]!
      const forged: VersionedObject = { ...coin, ownership: said.ownership!, resources: [], datum: said.datum! }
      w.home.state = holding(now, forged)
      const x = await w.home.export(forged, committee, members)
      w.home.state = now
      expect(() => w.away.apply(w.bridge.receive(w.peer, x, mallory.principalId))).toThrow('import:not_so')
      // As it was, it still counts
      w.home.state = holding(now, coin)
      const real = await w.home.export(coin, committee, members)
      w.home.state = now
      expect(() => w.away.apply(w.bridge.receive(w.peer, real, mallory.principalId))).not.toThrow('import:not_so')
    })
    it('no row of its own that it cannot look up later', async () => {
      const { w, deposit } = await trading(), row = { kind: 'account' as const, principalId: alice.principalId, resourceId: usd.resourceId, balance: w.has(alice) }
      const x = await w.home.export(row, committee, members)
      const mints = w.bridge.receive(w.peer, await w.home.export(deposit, committee, members), alice.principalId)
      expect(() => w.away.apply({ ...mints, imports: [{ ...mints.imports![0]!, from: x }] })).toThrow('import:not_checkable')
    })
  })

  describe('left out', () => {
    async function asked() {
      const { w } = await trading(), plan = w.bridge.exit({ from: alice.principalId, to: { ticket: sha256(utf8('t')) }, amount: 60n }), t = w.away.transaction(plan)
      const [note] = w.home.apply(request(w.vault.objectId, t, alice.principalId, w.home.now)) as [VersionedObject]
      return { w, plan, t, note, omitted: transactionHash(encodeTransaction(t)) }
    }
    it('has every post show what became of a request that was due', async () => {
      const { w, note, omitted, t } = await asked()
      expect(readNote(note)).toMatchObject({ kind: 'request', input: omitted })
      w.wait(DAY - 1n)
      const early = await w.post()
      expect(() => w.ask(early, { omitted }, alice, note)).toThrow('predicate:rejected(1603)')
      w.wait(1n)
      // A committee that dates its state before the request was due, for ever, is asked all the same
      const claim = { ...w.claim(), throughMs: w.away.now - DAY }, p = await w.post(claim), q = w.ask(p, { omitted }, alice, note)
      const refused = () => w.history.showRefused(claim, t)
      expect(code(w.home, answer(q, p, refused(), poster.principalId, w.home.now))).toBe('finding:not_found')
      w.wait(TERMS.answerMs)
      w.home.apply(strike(p, q, bob.principalId))
      // Once it was carried out, its state refuses it: nobody has to say where in history that was
      w.away.submit(t)
      const next = await w.post(), asks = w.ask(next, { omitted }, alice, note)
      w.home.apply(answer(asks, next, w.history.showRefused(readPost(next)!.claim, t), poster.principalId, w.home.now))
    })
    it('takes no request that time alone would make void', async () => {
      const { w, plan } = await asked()
      for (const limits of [{ validUntilMs: w.away.now + 9n * DAY }, { validFromMs: 0n }])
        expect(code(w.home, request(w.vault.objectId, w.away.transaction({ ...plan, ...limits }), alice.principalId, w.home.now))).toBe('finding:not_found')
    })
    it('takes no request too large to be answered', async () => {
      const { w } = await trading(), exit = w.away.transaction(w.bridge.exit({ from: mallory.principalId, to: mallory.principalId, amount: 60n }))
      const padded = (keys: number) => ({ ...exit, keys: [...exit.keys, ...Array.from({ length: keys }, () => new Uint8Array(1952))] })
      const one = encodeTransaction(padded(1)).length - encodeTransaction(exit).length, most = Math.floor((CHECKABLE_BYTES - encodeTransaction(exit).length) / one) - 1
      const asks = (keys: number) => request(w.vault.objectId, padded(keys), mallory.principalId, w.home.now)
      expect(code(w.home, asks(most + 2))).toBe('finding:not_found')
      const t = padded(most), [note] = w.home.apply(asks(most)) as [VersionedObject]
      w.wait(DAY)
      const p = await w.post(), q = w.ask(p, { omitted: transactionHash(encodeTransaction(t)) }, mallory, note)
      w.home.apply(answer(q, p, w.history.showRefused(readPost(p)!.claim, t), poster.principalId, w.home.now))
    })
    it('cannot be held against a poster when no honest ledger could take it', async () => {
      const { w } = await asked(), state = w.home.state, exit = w.bridge.exit({ from: mallory.principalId, to: mallory.principalId, amount: 60n }), mints = (x: Awaited<ReturnType<typeof w.home.export>>) => w.bridge.receive(w.peer, x, mallory.principalId)
      // Home's own quorum signs a deposit that never was
      const [made] = w.home.apply(w.bridge.deposit(w.vault, { from: mallory.principalId, to: mallory.principalId, amount: 500n })) as [VersionedObject], never = await w.home.export(made, committee, members)
      w.home.state = state
      const row = await w.home.export({ kind: 'account', principalId: alice.principalId, resourceId: usd.resourceId, balance: w.has(alice) }, committee, members), brings = mints(never)
      for (const [name, plan] of Object.entries<IntentPlan>({ 'of what she does not have': exit, 'without the program that decides about it': { ...w.bridge.exit({ from: alice.principalId, to: mallory.principalId, amount: 1n }), guards: [] },
        'by what is not so at home': brings, 'by a row of home that is no object': { ...brings, imports: [{ ...brings.imports![0]!, from: row }] } })) {
        w.home.state = state
        const t = w.away.transaction(plan), [note] = w.home.apply(request(w.vault.objectId, t, mallory.principalId, w.home.now)) as [VersionedObject], now = [w.home.now, w.away.now] as const
        w.wait(DAY)
        const p = await w.post(), q = w.ask(p, { omitted: transactionHash(encodeTransaction(t)) }, mallory, note)
        expect(code(w.home, answer(q, p, w.history.showRefused(readPost(p)!.claim, t), poster.principalId, w.home.now)), name).toBe('accepted');
        [w.home.now, w.away.now] = now
      }
    })
  })

  it('lets posts rest on posts, and all of them fall with the one below', async () => {
    const { w } = await trading(), first = await w.post(undefined, mallory), at = w.history.steps.length
    w.wait(HOUR)
    w.away.apply(pay({ from: alice.principalId, to: bob.principalId, resourceId: w.bridge.claim.resourceId, amount: 1n }))
    const second = w.claim(at), onFirst = await w.post(second, poster, first)
    // Not on one that is not there, or that says something else
    expect(code(w.home, { ...post(postable(w.vault), second, await w.signed(second.to, second.throughMs), poster.principalId, w.home.now, first), refs: [w.vault] })).toBe('predicate:rejected(1602)')
    const q = w.ask(first, { step: 0n })
    w.wait(TERMS.answerMs)
    w.home.apply(strike(first, q, bob.principalId))
    // The same state posted again, signed for a later time as nothing happened meanwhile, is another post
    const again = await w.post(w.claim(0, at)), onAgain = await w.post(second, poster, again)
    w.wait(TERMS.finalMs)
    expect(code(w.home, stand(w.vault, onAgain, bob.principalId))).toBe('predicate:rejected(1511)')
    w.stand(again)
    expect(code(w.home, stand(w.vault, onFirst, bob.principalId))).toBe('predicate:rejected(1511)')
    w.stand(onAgain)
    // Its poster takes back what can no longer stand, once anyone could have let it
    expect(code(w.home, takeBack(onFirst))).toBe('accepted')
    expect(w.terms.tip).toEqual({ root: second.to, clockMs: second.toMs, throughMs: second.throughMs, post: onAgain.objectId })
  })

  it('gives a post back to its poster only when others had time to let it stand', async () => {
    const { w } = await trading(), p = await w.post()
    w.wait(TERMS.finalMs)
    expect(code(w.home, takeBack(p))).toBe('predicate:rejected(1606)')
    w.wait(TERMS.answerMs)
    expect(code(w.home, takeBack(p))).toBe('accepted')
    expect(code(w.home, { ...takeBack(p), signers: [mallory.principalId] })).toBe('predicate:rejected(1606)')
  })

  it('returns the fee of a question its post did not live to answer', async () => {
    const { w } = await trading(), p = await w.post(), one = w.ask(p, { step: 0n }), other = w.ask(p, { step: 1n })
    w.wait(TERMS.answerMs)
    w.home.apply(strike(p, one, bob.principalId))
    expect(code(w.home, takeBack(other))).toBe('predicate:rejected(1605)')
    w.wait(2n * TERMS.finalMs)
    w.home.apply(takeBack(other))
    expect(w.has(alice)).toBe(700n + 50n)
  })

  it('lets only the holders of the gate ask, where there is one', async () => {
    const { w } = await trading({ gate: keeper.principalId }), p = await w.post(), plan = ask(p, { step: 0n }, alice.principalId, w.home.now)
    expect(plan.signers).toHaveLength(2)
    expect(code(w.home, { ...plan, signers: [alice.principalId] })).toBe('predicate:rejected(1603)')
    w.home.apply(plan)
  })

  describe('an exit made out to a ticket', () => {
    async function selling() {
      const { w } = await trading(), [ticket] = w.home.apply(openTicket(w.vault.objectId, alice.principalId, carol.principalId)) as [VersionedObject]
      const [exit] = w.away.apply(w.bridge.exit({ from: alice.principalId, to: { ticket: ticket.objectId }, amount: 100n })) as [VersionedObject]
      return { w, ticket, exit, post: await w.post() }
    }
    const price = { resourceId: usd.resourceId, amount: 98n }
    it('is sold before it is paid, all at once, and pays who holds it then', async () => {
      const { w, ticket, exit, post: p } = await selling()
      expect(code(w.home, { ...sellTicket(ticket, poster.principalId, price), signers: [poster.principalId] })).toBe('predicate:rejected(1607)')
      const had = w.has(poster), [sold] = w.home.apply(sellTicket(ticket, poster.principalId, price)) as [VersionedObject]
      expect([w.has(alice), readNote(sold)]).toMatchObject([700n + 98n, { holder: poster.principalId }])
      // Nobody but the vault moves a ticket on without its holder
      const idle = { signers: [mallory.principalId], inputs: [{ object: sold, redeemer: UNIT }], outputs: [{ ownership: sold.ownership, datum: sold.datum, successorOf: sold, redeemer: UNIT }] }
      expect(code(w.home, idle)).toBe('predicate:rejected(1607)')
      w.wait(TERMS.finalMs)
      w.stand(p)
      const shown = await w.show(exit), paid = payCheckedExit(w.vault, shown, mallory.principalId, sold)
      const to = (who: Signer): IntentPlan => ({ ...paid, outputs: [paid.outputs![0]!, credit(who.principalId, { ...price, amount: 100n })] })
      expect(code(w.home, to(alice))).toBe('predicate:rejected(1508)')
      expect(code(w.home, { ...to(mallory), inputs: [], outputs: [to(mallory).outputs![1]!] })).toBe('predicate:rejected(1508)')
      w.home.apply(paid)
      expect(w.has(poster)).toBe(had - 98n + 100n + 2n * TERMS.bond)
    })
    it('cannot be sold once it was paid', async () => {
      const { w, ticket, exit, post: p } = await selling()
      w.wait(TERMS.finalMs)
      w.stand(p)
      w.home.apply(payCheckedExit(w.vault, await w.show(exit), alice.principalId, ticket))
      expect(code(w.home, sellTicket(ticket, bob.principalId, price))).toBe('object:already_consumed')
    })
  })

  describe('when nobody posts any more', () => {
    it('closes by the last state that stood, and pays balances, exits and deposits it had not minted, once', async () => {
      const { w, exit } = await trading(), p = await w.post()
      const [lost] = w.home.apply(w.bridge.deposit(w.vault, { from: mallory.principalId, to: mallory.principalId, amount: 40n })) as [VersionedObject]
      w.wait(TERMS.finalMs)
      w.stand(p)
      const balance = { kind: 'account' as const, principalId: alice.principalId, resourceId: w.bridge.claim.resourceId, balance: 200n }
      expect(code(w.home, closeChecked(w.vault, await w.show(balance), alice.principalId, w.home.now))).toBe('predicate:rejected(1511)')
      w.wait(TERMS.closeMs)
      expect(code(w.home, closeChecked(w.vault, await w.show(balance), mallory.principalId, w.home.now))).toBe('predicate:rejected(1511)')
      expect(code(w.home, closeChecked(w.vault, { deposit: lost }, mallory.principalId, w.home.now))).toBe('accepted')
      w.vault = w.home.apply(closeChecked(w.vault, await w.show(balance), alice.principalId, w.home.now))[0]!
      expect(code(w.home, w.bridge.deposit(w.vault, { from: mallory.principalId, to: mallory.principalId, amount: 1n }))).toBe('predicate:rejected(1505)')
      expect(code(w.home, takeCheckedClaim(w.vault, await w.show(balance), alice.principalId))).toBe('predicate:rejected(1510)')
      w.wait(TERMS.closeMs)
      const late = await w.post()
      w.wait(TERMS.finalMs)
      expect(code(w.home, stand(w.vault, late, bob.principalId))).toBe('predicate:rejected(1511)')
      const unminted = await w.show(w.bridge.unminted(lost))
      w.home.apply(takeCheckedClaim(w.vault, await w.show(balance), alice.principalId))
      w.home.apply(returnCheckedDeposit(w.vault, lost, unminted, bob.principalId))
      w.home.apply(payCheckedExit(w.vault, await w.show(exit), carol.principalId))
      expect([w.has(alice), w.has(mallory), w.has(bob), w.inside()]).toEqual([900n, 1000n, 100n, 0n])
    })
    it('opens again when a state from after closing began stands', async () => {
      const { w, deposit } = await trading()
      w.wait(TERMS.closeMs)
      w.vault = w.home.apply(closeChecked(w.vault, { deposit }, alice.principalId, w.home.now))[0]!
      w.wait(HOUR)
      const p = await w.post()
      w.wait(TERMS.finalMs)
      w.stand(p)
      expect(w.terms.closing).toBeNull()
    })
  })

  it('follows the committee that its own hands over to, and then no post the old one signed', async () => {
    const { w, exit } = await trading(), old = await w.post(), q = w.ask(old, { step: 0n }), { tip } = w.terms
    w.vault = w.home.apply(followCheckedHandover(w.vault, w.hands(0n, members.slice(0, 3)), bob.principalId))[0]!
    expect(w.terms).toMatchObject({ away: { trust: committeeConfigHash(committeeOf(heirs)), era: 1n }, tip, closing: null })
    // What was asked about its post can still be answered, or whoever posted would lose by the handover
    w.home.apply(answer(q, old, w.history.showStep(readPost(old)!.claim, 0), poster.principalId, w.home.now))
    // What the old one signed is posted no more, nor does what was posted already stand; its bond goes back
    await expect(w.post()).rejects.toThrow('finding:not_found')
    w.wait(TERMS.finalMs)
    expect(code(w.home, stand(w.vault, old, bob.principalId))).toBe('predicate:rejected(1511)')
    w.wait(TERMS.answerMs)
    w.home.apply(takeBack(old))
    expect(w.has(poster)).toBe(1000n + TERMS.fee)
    const c = w.claim(), next = w.home.apply(post(postable(w.vault), c, await w.signed(c.to, c.throughMs, committeeOf(heirs), heirs), poster.principalId, w.home.now))[0]!
    w.wait(TERMS.finalMs)
    w.stand(next)
    w.home.apply(payCheckedExit(w.vault, await w.show(exit), carol.principalId))
    expect(w.has(bob)).toBe(100n)
    // Once each, and only by who is believed now
    const tries = (said: ReturnType<typeof w.hands>) => code(w.home, followCheckedHandover(w.vault, said, bob.principalId))
    expect([w.hands(0n, members), w.hands(1n, members), w.hands(1n, members, committeeOf(heirs)), w.hands(1n, heirs, committeeOf(heirs), committee)].map(tries)).toEqual([...Array(3).fill('predicate:rejected(1512)'), 'accepted'])
  })
  it('is handed over by nobody alone, nor led anywhere by who opened it', async () => {
    const { w } = await trading(), [one] = members as [Signer], own = committeeOf([one])
    // Whoever is a member, or founded the vault
    const tries = (said: ReturnType<typeof w.hands>) => code(w.home, followCheckedHandover(w.vault, said, one.principalId))
    expect([w.hands(0n, [one], committee, own), w.hands(0n, [carol], committee, own), w.hands(0n, [one], own, own), w.hands(0n, members.slice(0, 2), committee, own),
      w.hands(0n, members, committee, own, w.peer.objectId)].map(tries)).toEqual(Array(5).fill('predicate:rejected(1512)'))
    // Nor by all of them, while the last state they name is yet to come
    w.away.now += 1n
    const early = w.hands(0n, members)
    w.away.now -= 1n
    expect(tries(early)).toBe('predicate:rejected(1512)')
    // Its founder said once where the ledger starts, before anything could be put in, and cannot say it again
    expect(code(w.home, begin(w.vault, w.bridge.claim.resourceId, trust, w.home.now))).toBe('predicate:rejected(1511)')
    // And a handover changes nothing but who is believed
    const plan = followCheckedHandover(w.vault, w.hands(0n, members), bob.principalId), wrong = begin(w.vault, w.bridge.claim.resourceId, trust, w.home.now)
    expect([code(w.home, plan), code(w.home, { ...plan, outputs: wrong.outputs! })]).toEqual(['accepted', 'predicate:rejected(1511)'])
  })
  it('is handed over while it closes, which goes on, and not once it has closed', async () => {
    const { w, deposit } = await trading()
    w.wait(TERMS.closeMs)
    w.vault = w.home.apply(closeChecked(w.vault, { deposit }, alice.principalId, w.home.now))[0]!
    const plan = () => followCheckedHandover(w.vault, w.hands(0n, members), bob.principalId), { closing } = w.terms
    const after = w.home.try(plan())
    expect(after.ok && readCheckedVault(after.outputs[0]!)!.closing).toBe(closing)
    w.wait(TERMS.closeMs)
    expect(code(w.home, plan())).toBe('predicate:rejected(1511)')
  })

  it('cannot be opened so that nobody could ask, answer or leave', () => {
    const w = world(), plan = (terms: Partial<typeof TERMS>) =>
      openCheckedVault({ resourceId: usd.resourceId, away: L2, trust, rules: w.rules, limit: 9n, terms: { ...TERMS, ...terms } }, carol.principalId)
    expect(code(w.home, plan({}))).toBe('accepted')
    for (const bad of [{ askMs: HOUR - 1n }, { answerMs: HOUR - 1n }, { finalMs: 5n * DAY - 1n }, { closeMs: 10n * DAY - 1n }]) expect(code(w.home, plan(bad))).toBe('predicate:rejected(1503)')
  })

  it('has only what can be run elsewhere on a checkable ledger', async () => {
    const { w } = await trading(), t = w.away.transaction(w.bridge.exit({ from: alice.principalId, to: alice.principalId, amount: 1n }))
    // A transaction that rests on a finding could not be shown elsewhere without what shows it
    expect(() => w.away.apply(request(w.vault.objectId, t, alice.principalId, w.away.now))).toThrow('finding:mismatch')
  })
})
