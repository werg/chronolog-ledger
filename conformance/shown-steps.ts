import { committeeConfigHash, committeeOf, ledgerConfig, MAX_COMMITTEE, sha256, Transaction, utf8, type Attestation } from '@chronolog-ledger/core'
import { TestLedger } from '@chronolog-ledger/kit/testing'
import { enter, History, LedgerState, rulesOf, verifying, type ShownFinding } from '@chronolog-ledger/ledger-program/world'
import { alice, fixtureSign, fixtureSigner, fixtureVerify, LEDGER, Scenario, times, type Plan, type Step } from './ledger-fixtures.js'

const AWAY = { ...LEDGER, logId: sha256(utf8('home')) }
/**
 * The last step of each ledger, shown to a home: as a step where the rules accept it, and otherwise as a transaction they refuse. Home judges it by
 * what it is shown alone. Nothing is made of a step that cannot be read or brings evidence itself.
 */
export const shownToHome = (all: readonly Scenario[]): Scenario[] => verifying(fixtureVerify, () => all.flatMap(s => {
  const { maxFuel, programs } = s.binding, rules = rulesOf(LEDGER, ledgerConfig({ maxFuel, programs, checkable: { home: { logId: AWAY.logId, domainId: AWAY.domainId } } }))
  const start = LedgerState.from(s.rows()), h = new History(rules, start, 0n, () => LedgerState.from([]))
  // Somebody who has no part in it enters what no author signed
  const add = (step: Step) => h.add(Transaction.decode(step.transaction), { atMs: step.time, entry: enter(LEDGER, step.transaction, step.author ? { principalId: step.author, sign: m => fixtureSign(step.author!, m) } : fixtureSigner(9), step.time) }, step.evidence)
  const last = s.steps.at(-1)!
  let shown
  try {
    s.steps.slice(0, -1).forEach(add)
    if (last.evidence.length) return []
    const n = h.steps.length
    shown = add(last).ok ? h.showStep(h.claim(n, n + 1, last.time), 0) : h.showRefused(h.claim(0, n, last.time), Transaction.decode(last.transaction))
  } catch { return [] }
  return [atHome(s.name, shown, last.time)]
}))
/** A transaction at home that brings this finding and nothing else. */
function atHome(name: string, f: ShownFinding, time: bigint): Scenario {
  const home = new Scenario(name + ', shown to a home', {}, { maxFuel: 10_000_000n }), plan: Plan = { signers: [alice.principalId], findings: [f] }
  const { transaction, evidence } = new TestLedger([alice], {}, LEDGER).sign(plan)
  home.run(f.finding.kind, plan, null, { statements: transaction.statements, evidence, time })
  return home
}
/** A state that all of the largest committee signed, shown to a home. */
export const shownCommittee = (): Scenario => verifying(fixtureVerify, () => {
  const all = times(MAX_COMMITTEE, i => fixtureSigner(200 + i)), committee = committeeOf(all), l = new TestLedger([alice], {}, LEDGER), more: Partial<Attestation> = { executedThroughMs: l.now }
  const { attestation, certificate } = l.export({ kind: 'unused', actor: alice.principalId, importId: sha256(utf8('nothing')) }, committee, all, more).certified
  return atHome('a state all sign', { finding: { kind: 'signed', ...LEDGER, committee: committeeConfigHash(committee), root: attestation.domainStateRoot, throughMs: attestation.executedThroughMs },
    evidence: { kind: 'signed', certified: { attestation, certificate, committee } } }, l.now)
})
