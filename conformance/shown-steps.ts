import { ledgerConfig, sha256, stepsRoot, toHex, Transaction, utf8 } from '@chronolog-ledger/core'
import { TestLedger, testSigner } from '@chronolog-ledger/kit/testing'
import { enter, History, LedgerState, rulesOf, stepLeaf, type HeldStep, type ShownFinding } from '@chronolog-ledger/ledger-program/world'
import { alice, fixed, LEDGER, Scenario, SIGNERS, type Plan, type Step } from './ledger-fixtures.js'

const AWAY = { ...LEDGER, logId: sha256(utf8('home')) }, nobody = testSigner('nobody')
/**
 * The last step of each ledger, shown to a home: as a step where the rules accept it, and otherwise as a transaction they refuse. Home judges it by
 * what it is shown alone. Nothing is made of a step that cannot be read or brings evidence itself.
 */
export const shownToHome = (all: readonly Scenario[]): Scenario[] => all.flatMap(s => {
  const { maxFuel, programs } = s.binding, rules = rulesOf(LEDGER, ledgerConfig({ maxFuel, programs, checkable: { home: { logId: AWAY.logId, domainId: AWAY.domainId, source: null } } }))
  const start = LedgerState.from(LEDGER.domainId, s.rows()), h = new History(rules, start, 0n, () => LedgerState.from(AWAY.domainId, []))
  // Somebody who has no part in it enters what no author signed
  const by = ({ author }: Step) => author ? SIGNERS.find(x => toHex(x.principalId) === toHex(author)) : nobody
  const add = (step: Step) => h.add(Transaction.decode(step.transaction), { atMs: step.time, entry: enter(LEDGER, step.transaction, by(step)!, step.time), shown: step.shown }, step.evidence)
  const last = s.steps.at(-1)!
  let shown
  try {
    s.steps.slice(0, -1).forEach(add)
    if (last.evidence.length) return []
    const n = h.steps.length
    shown = add(last).ok ? h.showStep(h.claim(n, n + 1, last.time), 0) : h.showRefused(h.claim(0, n, last.time), Transaction.decode(last.transaction))
  } catch { return [] }
  return [atHome(s.name, shown, last.time)]
})
/** The steps of a claim, as small and as many as fit: the most that evidence can make anybody hash for its size. */
export function smallSteps(): Scenario {
  const steps = Array.from({ length: 15_000 }, (): HeldStep => ({ input: new Uint8Array(), after: fixed(1), clockMs: 0n, keysHash: null }))
  const claim = { rules: fixed(2), from: fixed(3), fromMs: 0n, to: fixed(1), toMs: 0n, throughMs: 0n, count: BigInt(steps.length), steps: stepsRoot(steps.map(stepLeaf)) }
  return atHome('as many steps as fit', { finding: { kind: 'data', claim }, evidence: { kind: 'data', steps } }, 1000n)
}
/** A transaction at home that brings this finding and nothing else. */
function atHome(name: string, f: ShownFinding, time: bigint): Scenario {
  const home = new Scenario(name + ', shown to a home', {}, { maxFuel: 800_000n }), plan: Plan = { signers: [alice.principalId], findings: [f] }
  const { transaction, evidence } = new TestLedger([alice], {}, LEDGER).sign(plan)
  home.run(f.finding.kind, plan, null, { statements: transaction.statements, evidence, time })
  return home
}
