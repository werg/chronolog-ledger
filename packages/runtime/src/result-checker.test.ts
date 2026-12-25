import { describe, expect, it } from 'vitest'
import { encodeGenesis, onceId, sha256, utf8 } from '@chronolog-ledger/core'
import { group, keySigner, newAccount, resultAt, rules, signTransition, type Signer, type Thing } from '@chronolog-ledger/kit'
import { loadContract, loadLedgerProgram } from './content.js'
import { LEDGER_DOMAIN, type LedgerSession } from './ledger-session.js'
import { admitAs, createLedgerLog, createLogIdentity, openLedger, reconcilePeerSessions } from './replica.js'
import { checkProcessResult, ResultChecker } from './result-checker.js'
import { beginning, enter, give } from './testing.js'

async function setupReplicas() {
  const clock = { t: 100_000 }, now = () => clock.t
  const owner = createLogIdentity(), peerB = createLogIdentity(), peerC = createLogIdentity()
  const { genesis, entries } = createLedgerLog({
    creator: owner,
    createdAtMs: clock.t,
    finality: { signers: { roles: ['owner', 'admin'] }, quietMs: 1_000, intervalMs: 0 },
    initialAuthority: [...admitAs(peerB.id, 'admin'), ...admitAs(peerC.id, 'admin')],
  })
  const [a, b, c] = await Promise.all([
    openLedger({ genesis, identity: owner, now }),
    openLedger({ genesis, identity: peerB, now }),
    openLedger({ genesis, identity: peerC, now }),
  ])
  await give(a, entries)
  const program = await loadLedgerProgram(), account = loadContract('account')
  const genesisForm = { programs: [account.bytes] }, genesisBytes = encodeGenesis(genesisForm)
  for (const peer of [b, c]) {
    await peer.putContent(program)
    await peer.putContent(genesisBytes)
  }
  await a.bind(program, genesisForm)
  const sync = async () => {
    await reconcilePeerSessions(a.session, b.session)
    await reconcilePeerSessions(a.session, c.session)
    await reconcilePeerSessions(b.session, c.session)
  }
  await sync()

  const alice = keySigner(owner), bob = keySigner(peerB), carol = keySigner(peerC)
  let seq = 0
  const createCheckers = async (threshold: number, ...members: readonly Signer[]): Promise<Thing> => {
    const terms = await a.terms()
    const plan = {
      asks: [newAccount(account.id, rules(group(threshold, ...members.map(m => m.principalId))))],
      signers: [alice.principalId],
      once: { id: onceId(null, sha256(utf8('checkers-' + ++seq)).slice(4)) },
    }
    const transition = signTransition(terms, plan, [alice])
    const res = await enter(a, transition, {
      commandId: 'create-checkers-' + seq,
      authorTimeMs: ++clock.t,
      keys: [alice.publicKey],
    })
    expect(res.outcome).toBe('accepted')
    await sync()
    return beginning(transition)
  }

  return { clock, a, b, c, alice, bob, carol, sync, createCheckers }
}

const countingSigner = (signer: Signer): { readonly signer: Signer; readonly calls: () => number } => {
  let count = 0
  return {
    signer: {
      principalId: signer.principalId,
      publicKey: signer.publicKey,
      sign(digest: Uint8Array) {
        count++
        return signer.sign(digest)
      },
    },
    calls: () => count,
  }
}

describe('process-result checker runner', () => {
  it('records a result when absent and skips evaluation idempotently once recorded', async () => {
    const { clock, a, alice, createCheckers } = await setupReplicas()
    const checkers = await createCheckers(1, alice)
    const run = sha256(utf8('derivation/single-checker'))
    const expected = sha256(utf8('output/single-checker'))

    let evalCalls = 0
    const checker = new ResultChecker({
      ledger: a,
      checkers,
      signer: alice,
      evaluate: async () => {
        evalCalls++
        return expected
      },
    })

    expect(await checker.read(run)).toBeNull()
    const first = await checker.record(run, { authorTimeMs: ++clock.t })
    expect(first).toMatchObject({ status: 'recorded', outcome: 'accepted', output: expected })
    expect(evalCalls).toBe(1)

    const at = resultAt(checkers, run)
    expect(await a.state(at.at, at.key)).toEqual(expected)
    expect(await checker.read(run)).toEqual(expected)

    // Subsequent record or approve skips evaluation and reports already_recorded
    const again = await checker.record(run, { authorTimeMs: ++clock.t })
    expect(again).toEqual({ status: 'already_recorded', output: expected })
    const approvedAgain = await checker.approve(run, expected)
    expect(approvedAgain).toEqual({ status: 'already_recorded', output: expected })
    expect(evalCalls).toBe(1)
  })

  it('returns unavailable and signs nothing when evaluation cannot produce an output', async () => {
    const { a, alice, createCheckers } = await setupReplicas()
    const checkers = await createCheckers(1, alice)
    const run = sha256(utf8('derivation/missing-input'))
    const spy = countingSigner(alice)
    const before = a.session.provisionalCommands(LEDGER_DOMAIN).length

    const approved = await checkProcessResult({
      ledger: a,
      checkers,
      signer: spy.signer,
      run,
      mode: 'approve',
      evaluate: async () => null,
    })
    expect(approved).toEqual({ status: 'unavailable' })

    const recorded = await checkProcessResult({
      ledger: a,
      checkers,
      signer: spy.signer,
      run,
      mode: 'record',
      evaluate: async () => null,
    })
    expect(recorded).toEqual({ status: 'unavailable' })
    expect(spy.calls()).toBe(0)
    expect(a.session.provisionalCommands(LEDGER_DOMAIN)).toHaveLength(before)
  })

  it('reaches multi-checker (2-of-3) agreement across peer replicas and skips once synced', async () => {
    const { clock, a, b, c, alice, bob, carol, sync, createCheckers } = await setupReplicas()
    const checkers = await createCheckers(2, alice, bob, carol)
    const run = sha256(utf8('derivation/multi-checker'))
    const expected = sha256(utf8('output/multi-checker'))

    const checkerA = new ResultChecker({ ledger: a, checkers, signer: alice, evaluate: async () => expected })
    const checkerB = new ResultChecker({ ledger: b, checkers, signer: bob, evaluate: async () => expected })
    let carolEvals = 0
    const checkerC = new ResultChecker({
      ledger: c,
      checkers,
      signer: carol,
      evaluate: async () => {
        carolEvals++
        return expected
      },
    })

    // One checker alone cannot meet the 2-of-3 threshold
    const solo = await checkerA.record(run, { commandId: 'solo-attempt', authorTimeMs: ++clock.t })
    expect(solo).toMatchObject({ status: 'refused', outcome: 'ask:no(3)' })
    expect(await checkerA.read(run)).toBeNull()

    // Alice produces an off-chain approval statement for the deterministic plan
    const approved = await checkerA.approve(run)
    expect(approved.status).toBe('approved')
    if (approved.status !== 'approved') throw new Error('expected approved')

    // Bob independently evaluates, verifies Alice's proposed output, and submits with Alice's approval
    const recorded = await checkerB.record(run, {
      proposed: approved.output,
      approvals: [approved.statement],
      keys: [approved.publicKey],
      authorTimeMs: ++clock.t,
    })
    expect(recorded.status).toBe('recorded')
    if (recorded.status !== 'recorded') throw new Error('expected recorded')
    expect(recorded.outcome).toBe('accepted')
    expect(recorded.output).toEqual(expected)
    expect(recorded.planHash).toEqual(approved.planHash)

    // After peer reconciliation, all replicas see the recorded result and Carol skips evaluation
    await sync()
    for (const replica of [a, b, c] as readonly LedgerSession[]) {
      const at = resultAt(checkers, run)
      expect(await replica.state(at.at, at.key)).toEqual(expected)
    }
    const carolCheck = await checkerC.record(run, { authorTimeMs: ++clock.t })
    expect(carolCheck).toEqual({ status: 'already_recorded', output: expected })
    expect(carolEvals).toBe(0)
  })

  it('refuses to sign or submit when a peer proposes a divergent output', async () => {
    const { clock, a, b, alice, bob, carol, createCheckers } = await setupReplicas()
    const checkers = await createCheckers(2, alice, bob, carol)
    const run = sha256(utf8('derivation/divergent'))
    const right = sha256(utf8('output/honest'))
    const wrong = sha256(utf8('output/dishonest'))

    // Dishonest checker A signs an approval for the wrong output
    const dishonestA = new ResultChecker({ ledger: a, checkers, signer: alice, evaluate: async () => wrong })
    const badApproval = await dishonestA.approve(run)
    expect(badApproval.status).toBe('approved')
    if (badApproval.status !== 'approved') throw new Error('expected approved')

    // Honest checker B evaluates `right` and refuses to sign or submit for `wrong`
    const spyBob = countingSigner(bob)
    const honestB = new ResultChecker({ ledger: b, checkers, signer: spyBob.signer, evaluate: async () => right })
    const beforeCommands = b.session.provisionalCommands(LEDGER_DOMAIN).length

    const approveDiverged = await honestB.approve(run, badApproval.output)
    expect(approveDiverged).toEqual({ status: 'diverged', expected: right, proposed: wrong })
    expect(spyBob.calls()).toBe(0)

    const recordDiverged = await honestB.record(run, {
      proposed: badApproval.output,
      approvals: [badApproval.statement],
      keys: [badApproval.publicKey],
      authorTimeMs: ++clock.t,
    })
    expect(recordDiverged).toEqual({ status: 'diverged', expected: right, proposed: wrong })
    expect(spyBob.calls()).toBe(0)
    expect(b.session.provisionalCommands(LEDGER_DOMAIN)).toHaveLength(beforeCommands)
    expect(await honestB.read(run)).toBeNull()
  })
})
