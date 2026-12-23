import {
  committeeConfigHash, committeeOf, encodeBalance, equalBytes, sha256, stepsRoot, toHex, utf8, type Claim, type CommitteeConfig, type ObjectRef, type VersionedObject,
} from '@chronolog-ledger/core'
import { balanceKey, stepLeaf, type History } from '@chronolog-ledger/ledger-program/world'
import {
  accountOf, ask, asset, begin, CheckedBridge, checkedVault, defineAsset, notes, openCheckedVault, peerObject, post, postable, posts, readCheckedVault, readPost, signHandover, stand, vault, type Asks, type CheckedTerms, type Held, type IntentPlan, type Signer,
} from './index.js'
import { TEST_LEDGER, TestLedger, testSigner } from './testing.js'

/** A home with a checked vault and the ledger it checks, for tests. */

export const HOUR = 3_600_000n, DAY = 24n * HOUR
export const [alice, bob, carol, mallory, poster, keeper] = ['alice', 'bob', 'carol', 'mallory', 'poster', 'keeper'].map(testSigner) as [Signer, Signer, Signer, Signer, Signer, Signer]
export const people = [alice, bob, carol, mallory, poster, keeper], members = [1, 2, 3, 4].map(n => testSigner('member ' + n)), committee = committeeOf(members), trust = committeeConfigHash(committee)
/** Whom the committee hands over to, where it does. */
export const heirs = [5, 6, 7, 8].map(n => testSigner('member ' + n))
const everyone = [...people, ...members, ...heirs]
export const TERMS: Omit<CheckedTerms, 'asset'> = { askMs: 3n * DAY, answerMs: DAY, finalMs: 5n * DAY, closeMs: 10n * DAY, includeMs: DAY, bond: 50n, fee: 2n, gate: null }
export const usd = asset(TEST_LEDGER, carol.principalId, { name: 'usd' })
export const L2 = { logId: sha256(utf8('other-log')), domainId: 'market', issuer: carol.principalId, name: 'usd from home' }

/** A home with a checked vault and an away ledger that has just begun; alice, mallory and the poster have 1,000 each. */
export function world(terms: Partial<typeof TERMS> = {}) {
  const home = new TestLedger(everyone, { programs: [checkedVault, posts, notes] })
  home.now = 100n * DAY
  home.apply(defineAsset(usd, [alice, mallory, poster].map(p => ({ to: p.principalId, entry: { resourceId: usd.resourceId, amount: 1000n }, toAccount: true }))))
  // The rules name the ledger and not its genesis, whose claim names the vault
  const rulesOnly = new TestLedger(people, {}, { ...L2, authorityCutMs: 0n }).checkable(home)
  const [opened] = home.apply(openCheckedVault({ resourceId: usd.resourceId, away: L2, trust, rules: rulesOnly, limit: 900n, terms: { ...TERMS, ...terms } }, carol.principalId)) as [VersionedObject]
  const peer = peerObject(L2, 0, { home: TEST_LEDGER, trust }), bridge = new CheckedBridge({ home: { ...TEST_LEDGER, resourceId: usd.resourceId, vault: opened.objectId }, away: L2, peer: peer.objectId })
  const away = new TestLedger(everyone, { programs: [vault, checkedVault, bridge.policy.program], resources: [bridge.claim], objects: [peer] }, { logId: L2.logId, domainId: L2.domainId, authorityCutMs: 0n })
  away.now = home.now
  const rules = away.checkable(home)
  let object = home.apply(begin(opened, bridge.claim.resourceId, away.state.root, home.now))[0]!, posted = 0
  const history = (): History => away.history!, at = (): VersionedObject => object
  const w = {
    home, away, bridge, peer, rules, get vault(): VersionedObject { return object }, set vault(v) { object = v },
    get history(): History { return history() }, get terms() { return readCheckedVault(at())! },
    wait(ms: bigint) { home.now += ms; away.now += ms },
    async deposit(who: Signer, amount: bigint, to = who) {
      const [m] = home.apply(bridge.deposit(object, { from: who.principalId, to: to.principalId, amount })) as [VersionedObject]
      away.apply(bridge.receive(peer, await home.export(m, committee, members), who.principalId))
      return m
    },
    signed: async (root: Uint8Array, throughMs: bigint, by: CommitteeConfig = committee, signers = members) => {
      // Any row will do: only the certificate is used
      const { attestation, certificate, committee: c } = await away.export(peer, by, signers, { domainStateRoot: root, executedThroughMs: throughMs })
      return { attestation, certificate, committee: c }
    },
    /** What the ledger did since step `first`, that of the tip or of another post. */
    claim(first = posted, last = history().steps.length): Claim { return history().claim(first, last, away.now) },
    async post(claim?: Claim, by = poster, after?: VersionedObject): Promise<VersionedObject> {
      const c = claim ?? w.claim()
      return home.apply(post(postable(object), c, await w.signed(c.to, c.throughMs), by.principalId, home.now, after))[0]!
    },
    stand(p: VersionedObject) { object = home.apply(stand(object, p, bob.principalId))[0]!; posted = history().states.findIndex(s => equalBytes(s.root, readPost(p)!.claim.to)) },
    ask: (p: VersionedObject, asks: Asks, by = alice, requested?: Held) => home.apply(ask(p, asks, by.principalId, home.now, requested))[0]!,
    /** The committee `from` hands this vault over to `to`. */
    hands: (era: bigint, signers: readonly Signer[], from = committee, to = committeeOf(heirs), contract = object.objectId) =>
      signHandover(home.ref, { contract, era, from, last: { root: away.state.root, throughMs: away.now }, to }, signers),
    /** Something away as the last state that stood shows it, or as `more` says. */
    show: (what: Parameters<TestLedger['export']>[0], more = { domainStateRoot: readCheckedVault(object)!.tip!.root, executedThroughMs: readCheckedVault(object)!.tip!.throughMs }) => showAt(w, what, more),
    has: (who: Signer) => home.balance(who, usd),
    inside: () => home.state.balances.get(toHex(accountOf(object)) + toHex(usd.resourceId)) ?? 0n,
  }
  return w
}
export type World = ReturnType<typeof world>
/** `away.export` from a state of its history. */
export async function showAt(w: World, what: Parameters<TestLedger['export']>[0], at: { domainStateRoot: Uint8Array; executedThroughMs: bigint }) {
  const now = w.away.state, then = w.history.states.find(s => equalBytes(s.root, at.domainStateRoot))
  if (!then) throw new Error('no such state')
  w.away.state = then
  try { return await w.away.export(what, committee, members, at) } finally { w.away.state = now }
}
export const code = (l: TestLedger, plan: IntentPlan) => l.outcome(plan)
/** The post and the question both refuse, and which of them comes first goes by their ids. */
export const NOT_NOW = /^predicate:rejected\(160[56]\)$/
/** An away ledger where alice has 300 and has just asked for 100 of it to go home, to bob. */
export async function trading(terms?: Partial<typeof TERMS>) {
  const w = world(terms), deposit = await w.deposit(alice, 300n)
  const [exit] = w.away.apply(w.bridge.exit({ from: alice.principalId, to: bob.principalId, amount: 100n })) as [VersionedObject]
  return { w, deposit, exit }
}
/** What a dishonest quorum signs: the ledger as it is, but mallory has 200 more; and a claim that a real payment led there. */
export async function lie(w: World, steps = (after: Uint8Array) => [{ ...w.history.steps.at(-1)!, after }]) {
  const state = w.away.state.with([...balanceKey(mallory.principalId, w.bridge.claim.resourceId), encodeBalance(200n)])
  const to = state.root, shown = steps(to), claim: Claim = { ...w.claim(), to, count: BigInt(shown.length), steps: stepsRoot(shown.map(stepLeaf)) }
  return { claim, shown, state }
}
