import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { statementDigest, utf8, verifyMLDSA65Sync } from '@chronolog-ledger/core'
import { group, keySigner, newAccount, provedRunAt, rules, type IntentPlan } from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import { runPlace } from '../../../examples/benchmark-demo/run.js'
import { question, whose } from '../../../examples/benchmark-demo/proved/question.js'
import { ONE, onceNo, openLog } from './ordered.fixture.js'
import { provedRun, verifyProvedRuns, type HandedProof } from './proved-run.js'
import { beginning, enter, genesisOf, signed } from './testing.js'
import { checkProvedRun, ZkProofChecker } from './zk-checker.js'

const scoreProof = JSON.parse(readFileSync(new URL('../../../examples/benchmark-demo/proved/score.json', import.meta.url), 'utf8')) as HandedProof
const place = runPlace(whose, question)

describe('expressive L2 ZK proof verification and ZkProofChecker', () => {
  it('verifies a real wasm-native/v1 proof, exposes open fields, and enforces maxFuel', async () => {
    const run = await provedRun(scoreProof, { program: question.evaluatorRef, place, maxFuel: question.maxFuel })
    expect(run.exitCode).toBe(0)
    expect(run.stderr).toBe('')
    expect(run.fuelUsed).toBeGreaterThan(0n)
    expect(run.fuelUsed).toBeLessThanOrEqual(question.maxFuel)
    expect(run.run).toHaveLength(32)
    expect(run.open).toBeDefined()
    expect(JSON.parse(run.stdout)).toMatchObject({ scorePpm: 833_333 })

    // Fuel cap tighter than actual fuel is refused
    await expect(provedRun(scoreProof, { program: question.evaluatorRef, place, maxFuel: run.fuelUsed - 1n })).rejects.toThrow('RUN_FUEL_EXCEEDED')
    // Wrong place is refused
    await expect(provedRun(scoreProof, { program: question.evaluatorRef, place: new Uint8Array(32).fill(0x55) })).rejects.toThrow()
    // Of which program it is has to be said: one of any other would do as well
    await expect(provedRun(scoreProof, { place })).rejects.toThrow('RUN_NO_PROGRAM')
  }, 60_000)

  it('verifies multi-shard evaluations with shared batch cache and aggregate maxTotalFuel', async () => {
    const sharedBatches = new Set<string>()
    const res = await verifyProvedRuns(
      [{ proof: scoreProof, place }, { proof: scoreProof, place }],
      { program: question.evaluatorRef, verifiedBatches: sharedBatches, maxTotalFuel: question.maxFuel * 2n },
    )
    expect(res.runs).toHaveLength(2)
    expect(res.totalFuelUsed).toBe(res.runs[0]!.fuelUsed * 2n)

    // Aggregate budget below 2x shard fuel fails closed
    await expect(
      verifyProvedRuns(
        [{ proof: scoreProof, place }, { proof: scoreProof, place }],
        { program: question.evaluatorRef, maxTotalFuel: res.runs[0]!.fuelUsed },
      ),
    ).rejects.toThrow('RUN_TOTAL_FUEL_EXCEEDED')
  }, 60_000)

  it('settles verified ZK proofs via signed ProvedRunStatement and M-of-N checker account without signing invalid or diverged proofs', async () => {
    const { net, clock, a, b, all, alice, bob, ref, start } = await openLog(ONE)
    const sA = keySigner(alice), sB = keySigner(bob), account = program('account')
    await start(genesisOf({}), undefined, {}, undefined, [account.bytes])
    let n = 0
    const submit = async (plan: IntentPlan) => {
      clock.t++
      const entry = await signed(a, { ...plan, once: { id: onceNo(++n) } }, [sA])
      const { factId } = await enter(a, entry, { commandId: `zk-${n}`, keys: [sA.publicKey, sB.publicKey] })
      await net.settle()
      expect(all.map(r => r.outcome(factId))).toEqual(all.map(() => 'accepted'))
      return entry
    }

    // 2-of-2 checker committee account
    const begun = await submit({ asks: [newAccount(account.id, rules(group(2, sA.principalId, sB.principalId)))], signers: [sA.principalId] })
    const checkers = beginning(begun)

    const checkerA = new ZkProofChecker({ ledger: a, checkers, signer: sA, keys: [sA.publicKey, sB.publicKey] })
    const checkerB = new ZkProofChecker({ ledger: b, checkers, signer: sB, keys: [sA.publicKey, sB.publicKey] })

    // 1. Statement mode
    const stmtOut = await checkerA.signStatement(scoreProof, { program: question.evaluatorRef, place, maxFuel: question.maxFuel })
    expect(stmtOut.status).toBe('signed')
    if (stmtOut.status === 'signed') {
      expect(verifyMLDSA65Sync(sA.publicKey, statementDigest(stmtOut.signed.core), stmtOut.signed.signatures[0]!)).toBe(true)
    }

    // 2. Invalid proof or diverged peer proposal is refused without signing
    const badFuel = await checkProvedRun({
      mode: 'statement', ledger: ref, proof: scoreProof,
      verify: { program: question.evaluatorRef, place, maxFuel: 1n },
      signers: [sA],
    })
    expect(badFuel.status).toBe('invalid')
    // Nor is a statement signed that names another program than the one that ran
    const misnamed = await checkProvedRun({
      mode: 'statement', ledger: ref, proof: scoreProof, program: account.id,
      verify: { program: question.evaluatorRef, place }, signers: [sA],
    })
    expect(misnamed).toMatchObject({ status: 'invalid', reason: expect.stringContaining('PROVED_RUN_OTHER_PROGRAM') })

    const diverged = await checkerB.approve(scoreProof, { program: question.evaluatorRef, place }, { proposed: utf8('forged') })
    expect(diverged.status).toBe('diverged')

    // 3. M-of-N committee approve + record mode
    const appB = await checkerB.approve(scoreProof, { program: question.evaluatorRef, place, maxFuel: question.maxFuel })
    expect(appB.status).toBe('approved')
    if (appB.status !== 'approved') throw new Error('expected approved')

    clock.t++
    const recA = await checkerA.record(scoreProof, { program: question.evaluatorRef, place, maxFuel: question.maxFuel }, {
      proposed: appB.output,
      approvals: [appB.statement],
      keys: [appB.publicKey],
    })
    expect(recA.status).toBe('recorded')
    await net.settle()

    const spot = provedRunAt(checkers, appB.verified.run)
    for (const r of all) {
      expect(await r.state(spot.at, spot.key)).toEqual(appB.output)
    }
  }, 90_000)
})
