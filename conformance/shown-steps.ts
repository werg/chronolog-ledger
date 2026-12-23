import { committeeConfigHash, committeeOf, encodeLedgerCbor, encodeLedgerImport, encodeSignedStatement, encodeTransitionIntent, sha256, toHex, utf8, type VersionedObject } from '@chronolog-ledger/core'
import {
  answer, ask, asset, begin, CheckedBridge, checkedVault, notes, openCheckedVault, peerObject, post, postable, posts, readPost, stand, strike, vault, type CheckedTerms, type IntentPlan,
} from '@chronolog-ledger/kit'
import { TestLedger } from '@chronolog-ledger/kit/testing'
import { verifying } from '@chronolog-ledger/ledger-program/world'
import { alice, bob, carol, dave, fixtureVerify, LEDGER, Scenario, SIGNERS } from './ledger-fixtures.js'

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
