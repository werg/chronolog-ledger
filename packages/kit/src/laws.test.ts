import { describe, expect, it } from 'vitest'
import { AdmittedRecord, compareBytes, onceId, ProgramAnswer, sha256, utf8 } from '@chronolog-ledger/core'
import { admitLawModule, checkAndPrepareLawClaim, convictLawModule, lawsSpecHash, signLawRefutation, type CheckerVerdict, type LawsSpec } from './laws.js'
import type { Signer } from './intent.js'
import { program, TestLedger, testSigner } from './testing.js'

describe('on-log law-governed contract admission (Spec 17 §5-6)', () => {
  it('commits, admits by L + 1 checker claims, executes the contract, and stops on conviction', async () => {
    const alice = testSigner('alice')
    const checkers = [testSigner('c1'), testSigner('c2'), testSigner('c3')].sort((a, b) => compareBytes(a.principalId, b.principalId))
    const yes = ProgramAnswer.encode({ kind: 'yes', once: false, over: false, state: [{ at: 0, value: utf8('ok') }], takes: [], wants: [], becomes: null, laws: null })
    // `obedient` answers what it is told to.
    const { id: moduleHash, bytes } = program('obedient')
    const spec: LawsSpec = {
      exit: null,
      shell: null,
      checker: sha256(utf8('antt-image-v1')),
      statement: '"Kept.program" : "Wasm.Promise.FileKeeps" "Passes" ({file})',
      maxFuel: 400_000_000_000n,
      maxMemoryBytes: 128n * 1024n * 1024n,
    }, laws = lawsSpecHash(spec)
    const proof = sha256(utf8('kept-proof-archive'))
    const ledger = new TestLedger([alice, ...checkers], { programs: [bytes] })
    ledger.programs = 'open'
    ledger.admission = { liars: 1, checkers: checkers.map(c => c.principalId) }

    // 1. Before admission: refused with program:not_admitted.
    const askPlan = {
      signers: [alice.principalId],
      asks: [{ thing: null, program: moduleHash, laws, input: yes, reads: [utf8('book')], units: 1_000 }],
      once: { id: onceId(null, new Uint8Array(28).fill(1)) },
    }
    expect(ledger.outcome(askPlan)).toBe('program:not_admitted')

    // 2. Two enrolled checkers (L + 1 = 2) run pinned checker off-path and commit.
    const run = (more: Partial<CheckerVerdict> = {}): CheckerVerdict => ({ verdict: 'passed', module: moduleHash, proof, marks: sha256(utf8('the run\'s marks')), reason: '', ...more })
    const prepare = (c: Signer, more?: Partial<CheckerVerdict>) => checkAndPrepareLawClaim(ledger.ref, c, spec, { module: moduleHash, proof }, () => run(more))
    // Nothing is signed for what didn't pass, for a run about something else, or for one without marks
    expect(await prepare(checkers[0]!, { verdict: 'refused', marks: null, reason: 'it isn\'t proved' })).toEqual({ verdict: 'refused', reason: 'it isn\'t proved' })
    expect(await prepare(checkers[0]!, { verdict: 'not judged', marks: null, reason: 'no memory' })).toEqual({ verdict: 'not judged', reason: 'no memory' })
    for (const other of [{ module: proof }, { proof: moduleHash }, { marks: null }]) await expect(prepare(checkers[0]!, other)).rejects.toThrow('laws:')
    const prepared = await Promise.all(checkers.slice(0, 2).map(c => prepare(c)))
    for (const res of prepared) {
      expect(res.verdict).toBe('passed')
      if (res.verdict !== 'passed') throw new Error('expected pass')
      ledger.apply(res.commitPlan)
    }

    // 3. Reveal L + 1 claims to permanently write admitted/<hash>.
    const claims = prepared.map(r => {
      if (r.verdict !== 'passed') throw new Error('expected pass')
      return r.claim
    })
    ledger.apply(admitLawModule({ laws, module: moduleHash, proof }, claims, { submitter: alice.principalId }))

    const [admitted] = ledger.state.ask(ledger.rules, [{ kind: 'admitted', laws, module: moduleHash }])
    expect(admitted).not.toBeNull()
    expect(AdmittedRecord.encode(admitted!).length).toBeGreaterThan(0)
    expect(admitted!.convicted).toBeNull()

    // 4. Now the law-governed contract executes and writes state!
    const created = ledger.apply({ ...askPlan, once: { id: onceId(null, new Uint8Array(28).fill(2)) } })
    expect(created).toHaveLength(1)

    // 5. Fraud conviction by L + 1 checkers permanently stops the module.
    const refutation = signLawRefutation(ledger.ref, checkers.slice(1, 3), { laws, module: moduleHash, proof, reason: 'antt-image status 1' })
    ledger.apply(convictLawModule({ laws, module: moduleHash }, refutation, { submitter: alice.principalId }))

    const [stopped] = ledger.state.ask(ledger.rules, [{ kind: 'admitted', laws, module: moduleHash }])
    expect(stopped!.convicted).not.toBeNull()
    expect(ledger.outcome({ ...askPlan, once: { id: onceId(null, new Uint8Array(28).fill(3)) } })).toBe('program:convicted')
  })
})
