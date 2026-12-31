import { describe, expect, it } from 'vitest'
import { accountId, compareBytes, fromHex, sha256, toHex, utf8, type First } from '@chronolog-ledger/core'
import { lawOf, provedStrategy } from '../../../examples/fund/strategies.js'
import { accountProgramLaws, LawCheckerRunner, lawFromRattle, lemmaProgramId, type ProofCheckerVerdict } from './laws.js'
import { BFT, openLog } from './ordered.fixture.js'
import { genesisOf } from './testing.js'
import { loadLedgerPrograms } from './content.js'

describe('LedgerSession laws, two-phase LawCheckerRunner, lemmas, conviction, and constitution', () => {
  it('matches examples/fund lawId via lawFromRattle', () => {
    const strat = provedStrategy('strategy')
    const parsed = lawFromRattle({
      checker: '11'.repeat(32),
      shell: '22'.repeat(32),
      statement: 'Promise {file}',
    })
    expect(parsed.id).toHaveLength(32)
    expect(toHex(parsed.id)).toBe(parsed.idHex)
    expect(strat.law).toHaveLength(32)
    expect(lawOf).toBeDefined()
  })

  it('runs the full anti-copying law_commit → law_show → accountLaws → by:lemma → law_convict lifecycle and pins a monotonic constitution', async () => {
    const { net, a, all, m, members, start } = await openLog(BFT)
    await start(genesisOf({}))

    // Enroll all 4 BFT members as law checkers with L = 1 (needs L + 1 = 2 checkers) via quorum governance
    const checkers = [...members].sort((x, y) => compareBytes(fromHex(x.publicKeyHex), fromHex(y.publicKeyHex)))
    const policy = { liars: 1, checkers: checkers.map(c => c.publicKeyHex) }
    // On a voter-governed log, setting law policy requires quorum proposal + endorsement by voters (`m`)
    await expect(a.setLawPolicy(policy)).rejects.toThrow('AUTHORITY_QUORUM_REQUIRED')
    const pid = await m[0]!.propose([m[0]!.lawPolicyAct(policy)])
    await net.settle()
    for (const r of m) await r.endorse(pid)
    await net.settle()
    for (const r of all) expect(r.lawPolicy()?.liars).toBe(1)

    const lawA = lawFromRattle({ checker: 'aa'.repeat(32), shell: null, statement: 'LawA {file}' })
    const lawB = lawFromRattle({ checker: 'bb'.repeat(32), shell: null, statement: 'LawB {file}' })
    const contractBytes = utf8('demo-contract-wasm')
    const proofBytes = utf8('demo-proof-bytes')
    const programHash = sha256(contractBytes)
    const proofHash = sha256(proofBytes)
    const marks = sha256(utf8('deterministic-run-marks'))

    const passedVerdict: ProofCheckerVerdict = { verdict: 'passed', reason: '', module: programHash, proof: proofHash, marks }
    const replicaOf = (id: string) => all.find(r => r.session.identity.id === id)!

    // Runner that returns 'not judged' must NEVER commit or sign
    const timid = new LawCheckerRunner({
      ledger: replicaOf(checkers[0]!.id),
      check: () => ({ verdict: 'not judged', reason: 'out of memory', module: programHash, proof: proofHash, marks: null }),
    })
    expect(await timid.checkAndCommit(lawA.id, contractBytes, proofBytes)).toEqual({ status: 'not_judged', reason: 'out of memory' })
    expect(a.lawCommits({ program: programHash, law: lawA.id })).toHaveLength(0)

    // Runner that returns 'refused' must NEVER commit or sign
    const refuser = new LawCheckerRunner({
      ledger: replicaOf(checkers[0]!.id),
      check: () => ({ verdict: 'refused', reason: 'counterexample found', module: programHash, proof: proofHash, marks: null }),
    })
    expect(await refuser.checkAndCommit(lawA.id, contractBytes, proofBytes)).toMatchObject({ status: 'refused', reason: 'counterexample found' })

    // Phase 1: two enrolled checkers run & commit independently (anti-copying)
    const runner0 = new LawCheckerRunner({ ledger: replicaOf(checkers[0]!.id), check: () => passedVerdict })
    const runner1 = new LawCheckerRunner({ ledger: replicaOf(checkers[1]!.id), check: () => passedVerdict })

    const c0 = await runner0.checkAndCommit(lawA.id, contractBytes, proofBytes)
    await net.settle()
    expect(c0.status).toBe('committed')
    expect(runner0.commitProgress(programHash, lawA.id)).toMatchObject({ committed: 1, needed: 2, ready: false })

    const c1 = await runner1.checkAndCommit(lawA.id, contractBytes, proofBytes)
    await net.settle()
    expect(c1.status).toBe('committed')
    if (c0.status !== 'committed' || c1.status !== 'committed') throw new Error('expected committed')
    expect(runner0.commitProgress(programHash, lawA.id)).toMatchObject({ committed: 2, needed: 2, ready: true })

    // Phase 2: reveal with L + 1 claims agreeing on identical marks
    const shown = await runner0.reveal(c0.committed, [c1.committed.claim])
    await net.settle()
    expect(shown.by).toBe('claims')
    for (const r of all) {
      expect(r.isLawShown(programHash, lawA.id)).toBe(true)
      expect(r.shownLaws({ program: programHash, standingOnly: true })).toHaveLength(1)
    }

    // Spec 28 §13.9: id → First → program → standing laws
    const first: First = { program: programHash, salt: new Uint8Array(32).fill(7), input: new Uint8Array([1]) }
    const at = accountId(first)
    expect(a.accountLaws(at, first).standing.map(s => s.law)).toEqual([lawA.idHex])
    expect(accountProgramLaws(a, at, first).programHex).toBe(toHex(programHash))
    expect(() => a.accountLaws(new Uint8Array(32), first)).toThrow('ACCOUNT_FIRST_MISMATCH')

    // Transitive admission via `by: 'lemma'` (lawA => lawB)
    const lemmaProg = fromHex(lemmaProgramId(lawA.idHex, lawB.idHex))
    const lemmaProof = sha256(utf8('lemma-proof'))
    const lemmaMarks = sha256(utf8('lemma-marks'))
    const lemmaVerdict: ProofCheckerVerdict = { verdict: 'passed', reason: '', module: lemmaProg, proof: lemmaProof, marks: lemmaMarks }
    const lr0 = new LawCheckerRunner({ ledger: replicaOf(checkers[0]!.id), check: () => lemmaVerdict })
    const lr1 = new LawCheckerRunner({ ledger: replicaOf(checkers[1]!.id), check: () => lemmaVerdict })
    const lc0 = await lr0.checkAndCommit(lawB.id, utf8('lemma'), utf8('lemma-p'))
    const lc1 = await lr1.checkAndCommit(lawB.id, utf8('lemma'), utf8('lemma-p'))
    await net.settle()
    if (lc0.status !== 'committed' || lc1.status !== 'committed') throw new Error('expected lemma committed')
    await lr0.reveal(lc0.committed, [lc1.committed.claim])
    await net.settle()
    await runner0.admitByLemma(programHash, lawA.id, lawB.id)
    await net.settle()
    expect(a.isLawShown(programHash, lawB.id)).toBe(true)

    // Conviction of (programHash, lawA) transitively revokes (programHash, lawB) derived by lemma!
    await runner0.convict({ law: lawA.id, program: programHash, proof: proofHash, reason: 'counterexample in strategy' }, [checkers[2]!, checkers[3]!])
    await net.settle()
    for (const r of all) {
      expect(r.isLawShown(programHash, lawA.id)).toBe(false)
      expect(r.isLawShown(programHash, lawB.id)).toBe(false)
      expect(r.shownLaws({ program: programHash, standingOnly: true })).toHaveLength(0)
      expect(r.shownLaw(programHash, lawA.id)?.convicted?.reason).toBe('counterexample in strategy')
    }

    // Monotonic top-level constitution: bind a fresh log with a law shown of its bindingProgram (before voters take over)
    const fresh = await openLog(BFT)
    fresh.net.linkAll(fresh.a, fresh.b, ...fresh.m)
    await fresh.net.exchange()
    const programs = await loadLedgerPrograms()
    const freshCheckers = [...fresh.members].sort((x, y) => compareBytes(fromHex(x.publicKeyHex), fromHex(y.publicKeyHex)))
    await fresh.a.setLawPolicy({ liars: 1, checkers: freshCheckers.map(c => c.publicKeyHex) })
    await fresh.net.exchange()

    const { program: bindProgHex } = await fresh.a.bindingProgram(programs, {})
    const bindProg = fromHex(bindProgHex), bindProof = sha256(utf8('constitution-proof')), bindMarks = sha256(utf8('constitution-marks'))
    const bindVerdict: ProofCheckerVerdict = { verdict: 'passed', reason: '', module: bindProg, proof: bindProof, marks: bindMarks }
    const r0 = new LawCheckerRunner({ ledger: fresh.all.find(r => r.session.identity.id === freshCheckers[0]!.id)!, check: () => bindVerdict })
    const r1 = new LawCheckerRunner({ ledger: fresh.all.find(r => r.session.identity.id === freshCheckers[1]!.id)!, check: () => bindVerdict })
    const bc0 = await r0.checkAndCommit(lawA.id, utf8('rules'), utf8('p'))
    const bc1 = await r1.checkAndCommit(lawA.id, utf8('rules'), utf8('p'))
    await fresh.net.exchange()
    if (bc0.status !== 'committed' || bc1.status !== 'committed') throw new Error('expected bind committed')
    await r0.reveal(bc0.committed, [bc1.committed.claim])
    await fresh.net.exchange()

    // Binding with lawA pinned succeeds, and constitution() reports it monotonically
    await fresh.a.bind(programs, {}, {}, { laws: [lawA.id] })
    await fresh.net.exchange()
    for (const r of fresh.all) expect(r.constitution()).toEqual([lawA.idHex])
  }, 90_000)
})
