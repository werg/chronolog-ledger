import { committeeConfigHash, committeeOf, decodeTransaction, encodeLedgerCbor, encodeLedgerImport, encodeSignedStatement, encodeTransitionIntent, MAX_COMMITTEE, sha256, toHex, utf8, type VersionedObject } from '@chronolog-ledger/core'
import {
  answer, ask, asset, begin, CheckedBridge, checkedVault, followHandover, notes, openCheckedVault, peerObject, post, postable, posts, readPost, signHandover, stand, strike, vault,
  type CheckedTerms, type IntentPlan, type Signer,
} from '@chronolog-ledger/kit'
import { TestLedger } from '@chronolog-ledger/kit/testing'
import { History, LedgerState, rulesOf, verifying, type ShownFinding } from '@chronolog-ledger/ledger-program/world'
import { alice, bob, carol, dave, fixtureSigner, fixtureVerify, LEDGER, Scenario, SIGNERS, type Step } from './ledger-fixtures.js'

const DAY = 86_400_000n
const TERMS: Omit<CheckedTerms, 'asset'> = { askMs: 3n * DAY, answerMs: DAY, finalMs: 5n * DAY, closeMs: 10n * DAY, includeMs: DAY, bond: 50n, fee: 2n, gate: null }

/**
 * Home is shown a step of another ledger that brings in an object of home's own, a deposit. Whether that is so home looks up itself, in topics
 * the transaction doesn't name: they follow from its evidence (Spec 07 §3). A home that did not look would find against every honest poster, who
 * would lose the bond. The model in Lean takes it as given whether a finding holds, so these are for the rules in Rust alone.
 */
export const shownSteps = (): Scenario[] => verifying(fixtureVerify, () => {
  const usd = asset(LEDGER, bob.principalId, { name: 'usd' }), start = { programs: [checkedVault, posts, notes], resources: [usd],
    accounts: [alice, carol, dave].map(p => ({ principalId: p.principalId, resourceId: usd.resourceId, amount: 1000n })) }
  const home = new TestLedger([...SIGNERS], start, LEDGER), s = new Scenario('a step shown that rests on home', start, { maxFuel: home.ref.maxFuel! })
  home.now = 100n * DAY
  /** The plan at home, both as the ledger here runs it and as a step of the scenario. */
  const at = (to: Scenario) => (name: string, plan: IntentPlan, expected = 'accepted'): VersionedObject[] => {
    const { transaction: t, evidence } = home.sign(plan)
    to.add(name, encodeLedgerCbor(encodeTransitionIntent(t.intent)), t.statements.map(x => encodeLedgerCbor(encodeSignedStatement(x))), expected,
      { evidence, time: home.now, keys: t.keys, imports: t.imports.map(value => ({ value, bytes: encodeLedgerCbor(encodeLedgerImport(value)) })) })
    if (to !== s || expected !== 'accepted') return []
    return home.submit(t, evidence)
  }
  const run = at(s), committee = committeeOf(SIGNERS), trust = committeeConfigHash(committee), away = { logId: sha256(utf8('other-log')), domainId: 'market', issuer: bob.principalId, name: 'usd from home' }
  const rules = new TestLedger([...SIGNERS], {}, { ...away, authorityCutMs: 0n }).checkable(home)
  const [opened] = run('the vault opened', openCheckedVault({ resourceId: usd.resourceId, away, trust, rules, limit: 900n, terms: TERMS }, bob.principalId)) as [VersionedObject]
  const peer = peerObject(away, 0, { home: LEDGER, trust }), bridge = new CheckedBridge({ home: { ...LEDGER, resourceId: usd.resourceId, vault: opened.objectId }, away, peer: peer.objectId })
  const other = new TestLedger([...SIGNERS], { programs: [vault, checkedVault, bridge.policy.program], resources: [bridge.claim], objects: [peer] }, { ...away, authorityCutMs: 0n })
  other.now = home.now
  other.checkable(home)
  const [open] = run('begun', begin(opened, bridge.claim.resourceId, other.state.root, home.now)) as [VersionedObject]
  const [deposit] = run('a deposit', bridge.deposit(open, { from: alice.principalId, to: alice.principalId, amount: 300n })) as [VersionedObject]
  const history = other.history!, brings = bridge.receive(peer, home.export(deposit, committee, SIGNERS), alice.principalId)
  other.apply(brings)
  const posting = () => {
    const c = history.claim(0, history.steps.length, other.now), { attestation, certificate } = other.export(peer, committee, SIGNERS)
    return post(postable(open), c, { attestation, certificate, committee }, carol.principalId, home.now)
  }
  const [p] = run('posted', posting()) as [VersionedObject], claim = readPost(p)!.claim, own = history.showStep(claim, 0)
  const [q] = run('asked about the step that brings it in', ask(p, { step: 0n }, dave.principalId, home.now)) as [VersionedObject]
  const show = answer(q, p, own, carol.principalId, home.now)

  // A home that never had that deposit
  const without = new Scenario('a step shown that rests on nothing', start, { maxFuel: home.ref.maxFuel! })
  at(without)('its deposit is unknown here', { signers: [alice.principalId], outputs: [], findings: [own] }, 'finding:not_found@5')

  run('answered by showing it', show)
  home.now += TERMS.finalMs
  run('no longer struck', strike(p, q, dave.principalId), 'object:already_consumed@3')
  run('stands', stand(open, p, dave.principalId))
  const has = s.accounts().find(a => toHex(a.principalId) === toHex(carol.principalId))?.amount
  if (has !== 1000n + TERMS.fee) throw new Error(`the poster has ${has}`)
  return [s, without]
})

const AWAY = { ...LEDGER, logId: sha256(utf8('home')) }
/**
 * The last step of each ledger, shown to a home: as a step where the rules accept it, and otherwise as a transaction they refuse. Home judges it by
 * what it is shown alone. Nothing is made of a step that cannot be read or brings evidence itself.
 */
export const shownToHome = (all: readonly Scenario[]): Scenario[] => verifying(fixtureVerify, () => all.flatMap(s => {
  const { maxFuel, programs, sources } = s.binding, rules = rulesOf(LEDGER, { maxFuel, programs, sources, checkable: { home: { logId: AWAY.logId, domainId: AWAY.domainId } } })
  const start = LedgerState.from(s.rows()), h = new History(rules, start, 0n, () => LedgerState.from([]))
  const add = (step: Step) => h.add(decodeTransaction(step.transaction), { atMs: step.time, factId: step.factId, request: step.request }, step.evidence)
  const last = s.steps.at(-1)!
  let shown
  try {
    s.steps.slice(0, -1).forEach(add)
    if (last.evidence.length) return []
    const n = h.steps.length
    shown = add(last).ok ? h.showStep(h.claim(n, n + 1, last.time), 0) : h.showRefused(h.claim(0, n, last.time), decodeTransaction(last.transaction))
  } catch { return [] }
  return [atHome(s.name, shown, last.time)]
}))
/** A transaction at home that brings this finding and nothing else. */
function atHome(name: string, f: ShownFinding, time: bigint): Scenario {
  const home = new Scenario(name + ', shown to a home', {}, { maxFuel: 10_000_000n }), plan: IntentPlan = { signers: [alice.principalId], outputs: [], findings: [f] }
  const { transaction, evidence } = new TestLedger([alice], {}, LEDGER).sign(plan)
  home.run(f.finding.kind, plan, null, { statements: transaction.statements, evidence, time })
  return home
}
/** What the largest committee signs, shown to a home: a handover, one with a signature too few, which shows only when all were looked at, and a state. */
export const shownCommittee = (): Scenario[] => verifying(fixtureVerify, () => {
  const [many, strangers] = [200, 300].map(from => Array.from({ length: MAX_COMMITTEE }, (_, i) => fixtureSigner(from + i))) as [Signer[], Signer[]], members = committeeOf(many)
  const peer = peerObject(LEDGER, 0, { home: AWAY, trust: committeeConfigHash(members) })
  const l = new TestLedger([alice, ...many, ...strangers], { programs: [vault], objects: [peer] }, LEDGER), home = new TestLedger([alice], {}, AWAY)
  l.checkable(home)
  const hands = (signers: Signer[]) => followHandover(peer, signHandover(LEDGER, { contract: peer.objectId, era: 0n, from: members, last: { root: sha256(utf8('root')), throughMs: 1n }, to: committeeOf(strangers) }, signers), alice.principalId)
  const short = hands([...many.slice(0, 38), ...strangers.slice(0, 20)]), refused = l.try(short).code
  if (refused !== 'predicate:rejected(1512)') throw new Error(refused)
  const h = l.history!, never = h.showRefused(h.claim(0, 0, l.now), l.transaction(short)), { attestation, certificate, committee } = l.export(peer, members, many)
  l.apply(hands(many))
  return [
    atHome('a handover that ' + MAX_COMMITTEE + ' sign', h.showStep(h.claim(0, 1, l.now), 0), l.now),
    atHome('a handover with one of their signatures too few', never, l.now),
    atHome('a state all sign', { finding: { kind: 'signed', log: LEDGER.logId, domain: sha256(utf8(LEDGER.domainId)), committee: attestation.committeeConfigHash, root: attestation.domainStateRoot, throughMs: attestation.executedThroughMs },
      evidence: { kind: 'signed', certified: { attestation, certificate, committee } } }, l.now),
  ]
})
