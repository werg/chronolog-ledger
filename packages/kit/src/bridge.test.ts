import { describe, expect, it } from 'vitest'
import { committeeConfigHash, committeeOf, encodeBalance, encodeLedgerCbor, encodeSupplyRecord, MAX_COMMITTEE, settlementQC, sha256, toHex, u256ToBytes, utf8, type ExecutionSignable, type ImportedRow, type LedgerImport, type ObjectRef, type ResourceEntry, type VersionedObject } from '@chronolog-ledger/core'
import {
  accountOf, allow, asset, beginVault, Bridge,  credit, defineAsset, empower, followHandover, HANDOVER, hold, openPeer, openVault, pay, payExit, payOut, peerObject, policyOf, placeHold, readHold, readMessage, readPeer, readVault, releaseExpired, returnDeposit, reviewIntent, showState, signHandover, signStatement, startClosing,
  takeClaim, VAULT_REF, vault as guard, type Handover, type IntentPlan, type LedgerRef, type NewOutput, type BridgeTerms,
} from './index.js'
import { balanceKey, topic } from '@chronolog-ledger/ledger-program/world'
import { wire } from './codec.js'
import { draft, owned, TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const [alice, bob, carol] = ['alice', 'bob', 'carol'].map(testSigner) as [ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>]
const members = [1, 2, 3, 4].map(n => testSigner('member ' + n)), committee = committeeOf(members), trust = committeeConfigHash(committee)
const others = [5, 6, 7, 8].map(n => testSigner('member ' + n)), stranger = committeeOf(others), third = [9, 10, 11, 12].map(n => testSigner('member ' + n))
/** Everyone whose keys the ledgers here know. */
const everyone = [alice, bob, carol, ...members, ...others, ...third]
const [a, b, c] = [alice, bob, carol].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array]
const L2 = { logId: sha256(utf8('other-log')), domainId: 'market', issuer: c, name: 'usd from home' }, AWAY: LedgerRef = { logId: L2.logId, domainId: L2.domainId, authorityCutMs: 0n }
const UNIT = wire({ _unit: true }), WAIT = 3_600_000n

/** Alice has 1000 usd in her account at home, where a vault for the other ledger is open. */
function world(more: { limit?: bigint } = {}) {
  const usd = asset(TEST_LEDGER, a, { name: 'usd' })
  const home = new TestLedger(everyone, { programs: [guard, hold] })
  home.apply(defineAsset(usd, [{ to: a, entry: { resourceId: usd.resourceId, amount: 1000n }, toAccount: true }]))
  const open = openVault({ resourceId: usd.resourceId, away: L2, trust, limit: more.limit ?? 500n, waitMs: WAIT }, c)
  const [first] = home.apply(open) as [VersionedObject]
  const start = peerObject(L2, 0, { home: TEST_LEDGER, trust }), bridge = new Bridge({ home: { ...TEST_LEDGER, resourceId: usd.resourceId, vault: first.objectId }, away: L2, peer: start.objectId })
  home.apply(beginVault(first, bridge.claim.resourceId))
  const away = new TestLedger(everyone, { programs: [guard, bridge.policy.program], resources: [bridge.claim], objects: [start] }, AWAY)
  const peer = () => away.state.objects.get(Buffer.from(start.objectId).toString('hex'))!, receive = (x: LedgerImport, by: Uint8Array) => bridge.receive(peer(), x, by)
  const $ = (amount: bigint): ResourceEntry => ({ resourceId: usd.resourceId, amount }), w = (amount: bigint): ResourceEntry => ({ resourceId: bridge.claim.resourceId, amount })
  const shows = (l: TestLedger, what: ObjectRef | ImportedRow, at: Partial<ExecutionSignable> = {}) => l.export(what, committee, members.slice(0, 3), at)
  const vault = () => [...home.state.objects.values()].find(o => readVault(o))!
  const kept = () => home.state.balances.get(Buffer.from(accountOf(first)).toString('hex') + Buffer.from(usd.resourceId).toString('hex')) ?? 0n
  const deposit = (amount: bigint, to = b, from = a) => home.apply(bridge.deposit(vault(), { from, to, amount }))[0]!
  /** Alice sends 100 to Bob on the away ledger, where it is minted. */
  async function sent() {
    const message = deposit(100n), x = await shows(home, message)
    away.apply(receive(x, c))
    return { message, x }
  }
  const exit = (amount: bigint, from = b, to = from) => away.apply(bridge.exit({ from, to, amount }))[0]!
  const balance = (who: Uint8Array, at?: Partial<ExecutionSignable>) => shows(away, { kind: 'account', principalId: who, resourceId: bridge.claim.resourceId,
    balance: away.balance([alice, bob, carol].find(s => s.principalId === who)!, bridge.claim) }, at)
  /** Nothing in particular of the away ledger's state, to show the state by. */
  const something = (n: number, at?: Partial<ExecutionSignable>) => shows(away, { kind: 'unused', actor: sha256(Uint8Array.of(n)), importId: sha256(Uint8Array.of(n)) }, at)
  const begin = async (by = b) => home.apply(startClosing(vault(), await balance(by), by, home.now))
  const supply = () => away.state.supply.get(Buffer.from(bridge.claim.resourceId).toString('hex'))!.circulating
  const pass = (ms: bigint) => { home.now += ms; away.now += ms }
  return { usd, bridge, start, peer, receive, home, away, pass, open, vault, kept, $, w, shows, deposit, sent, exit, balance, something, begin, supply }
}

describe('a vault for another ledger', () => {
  it('takes deposits that are minted there, and pays what is burned there', async () => {
    const { bridge, home, away, usd, vault, kept, sent, shows, exit, supply } = world(), { message } = await sent()
    expect(readMessage(message)).toEqual({ kind: 'deposit', vault: vault().objectId, from: a, to: b, amount: 100n })
    expect([kept(), away.balance(bob, bridge.claim), supply(), home.balance(alice, usd)]).toEqual([100n, 100n, 100n, 900n])
    away.apply(pay({ from: b, to: c, resourceId: bridge.claim.resourceId, amount: 30n }))
    const x = await shows(away, exit(20n, c, a)), before = vault()
    home.apply(payExit(before, x, b))
    expect([kept(), supply(), home.balance(alice, usd)]).toEqual([80n, 80n, 920n])
    // The vault is only read, so its object is the one it was
    expect(vault()).toEqual(before)
    expect(home.outcome(payExit(vault(), x, a))).toBe('import:already_used')
  })
  it('uses a message once, whichever later state proves it, and only where it was meant', async () => {
    const { bridge, home, away, shows, sent, usd, receive } = world(), { message, x } = await sent()
    expect(away.outcome(receive(x, a))).toBe('import:already_used')
    home.now += 50n
    home.apply(pay({ from: a, to: c, resourceId: usd.resourceId, amount: 1n }))
    const again = await shows(home, message)
    expect(again.attestation.domainStateRoot).not.toEqual(x.attestation.domainStateRoot)
    expect(away.outcome(receive(again, a))).toBe('import:already_used')
  })
  it('lets nobody use up what is for someone else', async () => {
    const { bridge, away, home, shows, deposit, receive } = world(), x = await shows(home, deposit(100n))
    const [mine] = away.apply({ signers: [c], outputs: [{ ownership: owned(carol) }] })
    const waste = (to: NonNullable<IntentPlan['imports']>[number]['to'], more: Partial<IntentPlan> = {}) => away.outcome({ signers: [c], imports: [{ from: x, to }], ...more })
    expect(waste(mine!, { inputs: [{ object: mine! }] })).toBe('import:bad_target')
    expect(waste({ delta: 0 })).toBe('import:bad_target')
    expect(waste({ delta: 0 }, { deltas: [{ entry: { resourceId: bridge.claim.resourceId, amount: 1n }, direction: 'burn', capability: null, redeemer: UNIT }] })).not.toBe('accepted')
    away.apply(receive(x, c))
    expect(away.balance(bob, bridge.claim)).toBe(100n)
  })
  it('believes only the committee its terms name, about what is in the state', async () => {
    const { bridge, home, away, shows, sent, deposit, receive } = world(), { x } = await sent(), message = deposit(50n), good = await shows(home, message)
    const plan = (y: LedgerImport) => away.outcome(receive(y, c))
    expect(plan(good)).toBe('accepted')
    expect(plan(await home.export(message, committee, members.slice(0, 2)))).toBe('qc:insufficient_weight')
    // Anyone can sign with a committee of their own: that is checked, and then not believed
    expect(plan(await home.export(message, stranger, others))).toBe('predicate:rejected(1506)')
    expect(plan(await home.export(message, committee, members, { logId: sha256(utf8('third log')) }))).toBe('predicate:rejected(1506)')
    expect(plan({ ...good, attestation: { ...good.attestation, executedThroughMs: 7n } })).toBe('qc:invalid_signature')
    const object = (more: Partial<VersionedObject>): LedgerImport => ({ ...good, row: { kind: 'object', object: { ...message, ...more } } })
    expect(plan(object({ datum: wire(['Deposit', { amount: u256ToBytes(5000n), from: a, to: b, vault: bridge.terms.home.vault }]) }))).toBe('import:not_in_state')
    expect(plan(object({ version: 1n }))).toBe('import:not_in_state')
    expect(plan({ ...good, proof: x.proof })).toBe('import:not_in_state')
  })
  it('takes no word of whoever configures its log for who signs', async () => {
    const { home, away, deposit, receive } = world()
    // Whoever may bind the away ledger can name any committee there: that makes imports `configured`, and the bridge does not ask for it
    away.sources = [{ ...TEST_LEDGER, committeeConfigHash: committeeConfigHash(stranger) }]
    expect(away.outcome(receive(await home.export(deposit(50n), stranger, others), c))).toBe('predicate:rejected(1506)')
  })
  it('lets nobody announce what did not happen', async () => {
    const { bridge, home, away, vault, $, w, sent } = world(), plan = bridge.deposit(vault(), { from: a, to: b, amount: 100n })
    const [message, paid] = plan.outputs! as [NewOutput, NewOutput], says = (amount: bigint, more = {}): NewOutput => ({ ...message, datum: wire(['Deposit', { amount: u256ToBytes(amount), from: a, to: b, vault: vault().objectId, ...more }]) })
    const tryHome = (outputs: NewOutput[], more: Partial<IntentPlan> = {}) => home.outcome({ ...plan, outputs, ...more }), draw = (amount: bigint) => ({ withdrawals: [{ principalId: a, resourceId: $(1n).resourceId, amount }] })
    expect(tryHome([message, paid])).toBe('accepted')
    // Without the money, for more than it, twice for it, for nothing, carrying value itself, or past the vault's limit
    expect(tryHome([message, credit(a, $(100n))])).toBe('predicate:rejected(1505)')
    expect(tryHome([says(101n), paid])).toBe('predicate:rejected(1505)')
    expect(tryHome([message, says(100n, { to: c }), paid])).toBe('predicate:rejected(1504)')
    expect(tryHome([says(0n), paid])).toBe('predicate:rejected(1503)')
    expect(tryHome([{ ...message, resources: [$(100n)] }, paid], draw(200n))).toBe('predicate:rejected(1503)')
    expect(home.outcome(bridge.deposit(vault(), { from: a, to: b, amount: 501n }))).toBe('predicate:rejected(1505)')
    expect(tryHome([message, paid], { refs: [] })).toBe('predicate:rejected(1509)')
    // Away, a message needs a burn, and a burn a message
    await sent()
    const exit = bridge.exit({ from: b, to: b, amount: 40n }), [told] = exit.outputs! as [NewOutput]
    expect(away.outcome(exit)).toBe('accepted')
    expect(away.outcome({ signers: [b], outputs: [told] })).toBe('predicate:rejected(1505)')
    expect(away.outcome({ ...exit, outputs: [] })).toBe('predicate:rejected(1506)')
    expect(away.outcome({ signers: [a], guards: policyOf(bridge.claim), deltas: [{ entry: w(5n), direction: 'mint', capability: null, redeemer: UNIT }], outputs: [credit(a, w(5n))] })).toBe('predicate:rejected(1506)')
  })
  it('takes nothing for a deposit that something else owes the vault', () => {
    const { bridge, home, vault, usd } = world(), account = accountOf(vault()), expiresMs = home.now + 5n
    const [box] = home.apply({ ...placeHold({ from: a, to: b, resourceId: usd.resourceId, amount: 100n, expiresMs }), outputs: [{ ...placeHold({ from: account, to: b, resourceId: usd.resourceId, amount: 100n, expiresMs }).outputs![0]! }] }) as [VersionedObject]
    home.now = expiresMs
    const back = releaseExpired(box, readHold(box)!, a), [message] = bridge.deposit(vault(), { from: a, to: a, amount: 100n }).outputs!
    expect(home.outcome(back)).toBe('accepted')
    expect(home.outcome({ ...back, refs: [vault()], outputs: [...back.outputs!, message!] })).toBe('predicate:rejected(1505)')
  })
  it('mints exactly what was sent, for whom it was sent to, and pays out exactly what was burned', async () => {
    const { bridge, home, away, shows, deposit, w, $, vault, exit, usd, receive } = world(), plan = receive(await shows(home, deposit(100n)), c), [mint] = plan.deltas!
    const mints = (n: bigint, outputs: NewOutput[], deltas = [{ ...mint!, entry: w(n) }]) => away.outcome({ ...plan, deltas, outputs })
    expect(mints(101n, [credit(b, w(101n))])).toBe('predicate:rejected(1507)')
    expect(mints(200n, [credit(b, w(200n))], [mint!, mint!])).toBe('predicate:rejected(1502)')
    expect(mints(100n, [credit(c, w(100n))])).toBe('predicate:rejected(1508)')
    away.apply(plan)
    const out = payExit(vault(), await shows(away, exit(60n, b, a)), c), take = (amount: bigint) => ({ withdrawals: [{ ...out.withdrawals![0]!, amount }] })
    const pays = (outputs: NewOutput[], more: Partial<IntentPlan> = {}) => home.outcome({ ...out, outputs, ...more })
    expect(pays([credit(a, $(60n))])).toBe('accepted')
    expect(pays([credit(a, $(61n))], take(61n))).toBe('predicate:rejected(1508)')
    expect(pays([credit(c, $(60n))])).toBe('predicate:rejected(1508)')
    expect(pays([credit(a, $(60n))], { imports: [] })).toBe('predicate:rejected(1508)')
    expect(pays([credit(a, $(60n))], { refs: [] })).toBe('import:bad_target')
    expect(pays([credit(a, $(60n))], { refs: [], imports: [] })).toBe('auth:missing_owner_signature')
    // Money that Alice was owed anyway does not count as the payment
    expect(pays([credit(a, $(60n)), credit(c, $(60n))], { signers: [a], withdrawals: [out.withdrawals![0]!, { principalId: a, resourceId: usd.resourceId, amount: 60n }] })).toBe('predicate:rejected(1501)')
    // The vault cannot be spent, nor a message
    expect(home.outcome({ signers: [c], inputs: [{ object: vault(), redeemer: UNIT }] })).toBe('predicate:rejected(1511)')
    expect(home.outcome({ signers: [a], inputs: [{ object: deposit(1n), redeemer: UNIT }] })).toBe('predicate:rejected(1501)')
  })
  it('believes no object that only looks like a message or a vault', async () => {
    const { bridge, home, away, shows, deposit, vault, open, receive } = world(), message = deposit(100n), good = receive(await shows(home, message), c)
    const plain = (ownership: NewOutput['ownership']): NewOutput => ({ datum: message.datum, ownership })
    const unjudged: NewOutput['ownership'] = { kind: 'ownedByPredicate', predicateRef: VAULT_REF, paramsDigest: new Uint8Array(32), checkOnInit: false }
    for (const fake of home.apply({ signers: [a], outputs: [plain(unjudged), plain({ kind: 'immutable' })] }))
      expect(away.outcome({ ...good, imports: [{ from: await shows(home, fake), to: { delta: 0 } }] })).toBe('predicate:rejected(1506)')
    // Nor is a vault opened closing, or by turning something else into one
    const vaultWith = (more: object, base: object | null = null) => home.outcome({ signers: [a], outputs: [{ ...open.outputs![0]!, datum: wire(['Vault', { asset: a, claim: null, closing: null, founder: a,
      away: { base: base && [1, base], domain: a, era: 0n, log: a, trust: a }, limit: u256ToBytes(1n), waitMs: 0n, ...more }]) }] })
    expect(vaultWith({})).toBe('accepted')
    // or with a state noted that nobody vouched for, or with a claim already
    expect([vaultWith({ closing: [1, { sinceMs: 0n, state: null }] }), vaultWith({}, { root: a, throughMs: 5n }), vaultWith({ claim: [1, a] })]).toEqual(Array(3).fill('predicate:rejected(1503)'))
    const [thing] = home.apply({ signers: [a], outputs: [{ ownership: owned(alice) }] })
    expect(home.outcome({ signers: [a], inputs: [{ object: thing! }], outputs: [{ ...open.outputs![0]!, successorOf: thing! }] })).toBe('predicate:rejected(1503)')
    expect(bridge.matches({ ...vault(), objectId: a })).toBe(false)
  })
  it('is explained before it is signed', async () => {
    const { bridge, home, away, vault, $, w, shows, sent, exit, receive } = world(), object = vault(), find = () => object
    const terms = { kind: 'deposit', to: b, amount: 100n }, going = reviewIntent(draft(TEST_LEDGER, bridge.deposit(object, { from: a, to: b, amount: 100n })), a, find)
    expect(going).toMatchObject({ gives: [$(100n)], receives: [], concerns: [], locks: [{ rules: { module: 'message', terms } }] })
    const { x } = await sent(), arrival = reviewIntent(draft(AWAY, receive(x, b)), b, () => null)
    expect([arrival.receives, arrival.imports.length, arrival.concerns]).toEqual([[w(100n)], 1, []])
    const back = reviewIntent(draft(TEST_LEDGER, payExit(object, await shows(away, exit(5n)), b)), b, find)
    expect(back).toMatchObject({ receives: [$(5n)], concerns: [], settles: [{ rules: { module: 'vault' }, draws: [$(5n)] }] })
    expect(reviewIntent(draft(TEST_LEDGER, payExit(object, await shows(away, exit(6n)), b)), b, () => null).concerns.map(q => q.kind)).toEqual(['unknown-input'])
    expect(home.balance(bob, { resourceId: $(1n).resourceId })).toBe(0n)
  })
})

describe('a bridge between two ledgers that already run', () => {
  /** Both have a history, and nothing in it knows of the other. Ids are those that any replica works out. */
  function running() {
    const usd = asset(TEST_LEDGER, a, { name: 'usd' }), $ = (amount: bigint): ResourceEntry => ({ resourceId: usd.resourceId, amount })
    const home = new TestLedger(everyone, { programs: [guard] }), away = new TestLedger(everyone, {}, AWAY), gold = asset(AWAY, c, { name: 'gold' })
    away.programs = 'open'
    home.apply(defineAsset(usd, [{ to: a, entry: $(1000n), toAccount: true }]))
    away.apply(defineAsset(gold, [{ to: c, entry: { resourceId: gold.resourceId, amount: 7n }, toAccount: true }]))
    away.apply({ signers: [c], programs: [guard] })
    const [peer] = away.apply(openPeer({ home: TEST_LEDGER, trust }, c)) as [VersionedObject]
    const terms = (opened: VersionedObject, more: object = {}): BridgeTerms => ({ home: { ...TEST_LEDGER, resourceId: usd.resourceId, vault: opened.objectId }, away: { ...L2, ...more }, peer: peer.objectId })
    const open = () => home.apply(openVault({ resourceId: usd.resourceId, away: L2, trust, limit: 500n, waitMs: WAIT }, c))[0]!
    /** What makes the claim of `bridge` one that the away ledger knows. */
    const define = (bridge: Bridge) => { away.apply({ signers: [c], programs: [bridge.policy.program] }); away.apply({ signers: [c], definitions: [bridge.claim] }) }
    const shows = (l: TestLedger, what: ObjectRef) => l.export(what, committee, members.slice(0, 3))
    return { usd, home, away, peer, terms, open, define, shows, $ }
  }
  it('goes from nothing to a claim that is burned and paid', async () => {
    const { usd, home, away, peer, terms, open, define, shows, $ } = running(), opened = open(), bridge = new Bridge(terms(opened))
    // Before the vault has its claim nothing goes in, and only its founder says which it is
    expect(bridge.matches(opened)).toBe(false)
    const early = { signers: [a], refs: [opened], withdrawals: [{ principalId: a, ...$(100n) }], outputs: [bridge.messages.deposit({ vault: opened.objectId, from: a, to: b, amount: 100n }), credit(accountOf(opened), $(100n))] }
    expect(home.outcome(early as IntentPlan)).toBe('predicate:rejected(1509)')
    expect(home.outcome({ ...beginVault(opened, bridge.claim.resourceId), signers: [a] })).toBe('predicate:rejected(1511)')
    const [vault] = home.apply(beginVault(opened, bridge.claim.resourceId)) as [VersionedObject]
    expect([bridge.matches(vault), bridge.meets(peer)]).toEqual([true, true])
    // Once: neither its founder nor anybody else says it again
    expect(home.outcome(beginVault(vault, usd.resourceId))).toBe('predicate:rejected(1511)')
    define(bridge)
    const [message] = home.apply(bridge.deposit(vault, { from: a, to: b, amount: 100n })) as [VersionedObject]
    away.apply(bridge.receive(peer, await shows(home, message), c))
    expect(away.balance(bob, bridge.claim)).toBe(100n)
    const [exit] = away.apply(bridge.exit({ from: b, to: b, amount: 60n })) as [VersionedObject]
    home.apply(payExit(vault, await shows(away, exit), c))
    expect([home.balance(bob, usd), away.balance(bob, bridge.claim), away.state.supply.get(toHex(bridge.claim.resourceId))!.circulating]).toEqual([60n, 40n, 40n])
  })
  it('lets several vaults share what a ledger knows of home, and pays for no claim but its own', async () => {
    const { home, away, peer, terms, open, define, shows } = running(), [one, two] = [open(), open()], [first, second] = [new Bridge(terms(one)), new Bridge(terms(two))]
    // The same but for its decimals is another claim, by another policy or not
    const finer = new Bridge(terms(one, { decimals: 2 }))
    expect(new Set([first, second, finer].map(x => toHex(x.claim.resourceId))).size).toBe(3)
    const [mine, theirs] = [[one, first], [two, second]].map(([v, x]) => home.apply(beginVault(v as VersionedObject, (x as Bridge).claim.resourceId))[0]!) as [VersionedObject, VersionedObject]
    expect([first.matches(theirs), finer.matches(mine), second.matches(theirs)]).toEqual([false, false, true])
    define(first); define(second)
    away.apply({ signers: [c], definitions: [finer.claim] })
    const [here, there] = [first, second].map((x, i) => home.apply(x.deposit([mine, theirs][i]!, { from: a, to: b, amount: 50n }))[0]!) as [VersionedObject, VersionedObject]
    // A deposit in one vault mints nothing of the other's claim
    expect(away.outcome(second.receive(peer, await shows(home, here), c))).toBe('predicate:rejected(1506)')
    away.apply(first.receive(peer, await shows(home, here), c))
    away.apply(second.receive(peer, await shows(home, there), c))
    const [exit] = away.apply(second.exit({ from: b, to: b, amount: 50n })) as [VersionedObject], x = await shows(away, exit)
    expect([home.outcome(payExit(mine, x, c)), home.outcome(payExit(theirs, x, c))]).toEqual(['predicate:rejected(1508)', 'accepted'])
    // `finer` is minted by the very same policy against the vault's deposits, but the vault pays nothing for it, and what is minted there takes nothing from the claim
    const [more] = home.apply(first.deposit(mine, { from: a, to: b, amount: 5n })) as [VersionedObject]
    away.apply(finer.receive(peer, await shows(home, more), c))
    expect(away.outcome(first.receive(peer, await shows(home, more), c))).toBe('accepted')
    const [wrong] = away.apply(finer.exit({ from: b, to: b, amount: 5n })) as [VersionedObject]
    expect(home.outcome(payExit(mine, await shows(away, wrong), c))).toBe('predicate:rejected(1508)')
  })
  it('goes by the peer it named and by no other, whatever that says', async () => {
    const { home, away, peer, terms, open, define, shows } = running(), opened = open(), bridge = new Bridge(terms(opened)), [vault] = home.apply(beginVault(opened, bridge.claim.resourceId)) as [VersionedObject]
    define(bridge)
    // Mallory's committee signs a deposit that never was, and an object of the very same form believes it
    const forged = home.apply(bridge.deposit(vault, { from: a, to: b, amount: 1n }))[0]!, x = await home.export(forged, stranger, others)
    const [liar] = away.apply(openPeer({ home: TEST_LEDGER, trust: committeeConfigHash(stranger) }, a)) as [VersionedObject], good = bridge.receive(peer, x, a)
    for (const refs of [[peer], [liar], [peer, liar]]) expect(away.outcome({ ...good, refs })).toBe('predicate:rejected(1506)')
    // An object under the named id that its founder kept for themselves is none either
    const [own] = away.apply({ signers: [c], outputs: [{ ownership: owned(carol), datum: liar.datum }] }) as [VersionedObject], fooled = new Bridge({ ...terms(opened), peer: own.objectId })
    define(fooled)
    expect(fooled.meets(own)).toBe(false)
    expect(away.outcome({ ...good, refs: [own], guards: policyOf(fooled.claim), deltas: [{ entry: { resourceId: fooled.claim.resourceId, amount: 1n }, direction: 'mint', capability: null, redeemer: UNIT }], outputs: [credit(b, { resourceId: fooled.claim.resourceId, amount: 1n })] })).toMatch(/^predicate:/)
    // Nobody changes the true one but the committee it believes: not who made it, and not to another home
    expect(away.outcome({ signers: [c], inputs: [{ object: peer, redeemer: UNIT }], outputs: [{ ownership: peer.ownership, datum: liar.datum, successorOf: peer, redeemer: UNIT }] })).toBe('predicate:rejected(1511)')
  })
})

describe('the way out of a ledger that went silent', () => {
  it('pays everyone from the last state it signed', async () => {
    const { bridge, home, away, pass, usd, vault, kept, sent, exit, begin, balance, shows, deposit, $ } = world()
    await sent()
    const claim = bridge.claim.resourceId
    away.apply(pay({ from: b, to: c, resourceId: claim, amount: 30n }))
    const [inObject] = away.apply(payOut({ from: c, to: c, resourceId: claim, amount: 10n }))
    const leaving = exit(20n), late = deposit(40n, c)
    pass(10n)
    const [bobs, carols, coin, out] = [await balance(b), await balance(c), await shows(away, inObject!), await shows(away, leaving)]
    const missing = await shows(away, bridge.unminted(late))
    await begin()
    // While others may still show a later state, nothing is paid and nothing taken in
    expect(home.outcome(payExit(vault(), out, a))).toBe('predicate:rejected(1510)')
    expect(home.outcome(takeClaim(vault(), bobs, b))).toBe('predicate:rejected(1510)')
    expect(home.outcome(bridge.deposit(vault(), { from: a, to: b, amount: 1n }))).toBe('predicate:rejected(1509)')
    home.now += WAIT
    home.apply(payExit(vault(), out, a))
    home.apply(takeClaim(vault(), bobs, b))
    home.apply(takeClaim(vault(), carols, c))
    home.apply(takeClaim(vault(), coin, c))
    home.apply(returnDeposit(vault(), late, missing, b))
    expect([kept(), home.balance(bob, usd), home.balance(carol, usd), home.balance(alice, usd)]).toEqual([0n, 70n, 30n, 900n])
    // Each only once, however often
    home.apply({ signers: [a], withdrawals: [{ principalId: a, resourceId: usd.resourceId, amount: 500n }], outputs: [credit(accountOf(vault()), $(500n))] })
    expect([payExit(vault(), out, c), takeClaim(vault(), bobs, b), takeClaim(vault(), coin, c)].map(p => home.outcome(p)))
      .toEqual(Array(3).fill('import:already_used'))
    expect(home.outcome(returnDeposit(vault(), late, missing, a))).toBe('object:already_consumed')
  })
  it('pays a claim only to its owner, in full, and from the final state alone', async () => {
    const { home, away, pass, vault, sent, balance, begin, $, bridge, shows, exit } = world(), { message: arrived } = await sent()
    const old = await balance(b)
    pass(5n)
    exit(10n)
    const last = await balance(b)
    await begin()
    home.now += WAIT
    const plan = takeClaim(vault(), last, b)
    expect(home.outcome({ ...plan, signers: [a] })).toBe('predicate:rejected(1508)')
    expect(home.outcome({ ...plan, withdrawals: [{ ...plan.withdrawals![0]!, amount: 91n }], outputs: [credit(b, $(91n))] })).toBe('predicate:rejected(1508)')
    expect(home.outcome(takeClaim(vault(), old, b))).toBe('predicate:rejected(1508)')
    expect(home.outcome(plan)).toBe('accepted')
    // A deposit that was minted has no proof that it was not
    expect(() => shows(away, bridge.unminted(arrived))).toThrow('ROW_IN_STATE')
    expect(home.outcome(returnDeposit(vault(), arrived, null, a))).toBe('predicate:rejected(1508)')
    // The final state's root says all that is in it, so it matters no more who signs a proof from it; another state does
    const mine = (at?: Partial<ExecutionSignable>) => away.export({ kind: 'account', principalId: b, resourceId: bridge.claim.resourceId, balance: 90n }, stranger, others, at)
    expect([home.outcome(takeClaim(vault(), await mine(), b)), home.outcome(takeClaim(vault(), await mine({ executedThroughMs: 9999n }), b))]).toEqual(['accepted', 'predicate:rejected(1508)'])
  })
  it('gives way to a later state, and opens again when the ledger turns out to be alive', async () => {
    const { home, away, vault, sent, balance, something, exit, shows } = world()
    await sent()
    const old = await balance(b)
    away.now += 5n
    const out = await shows(away, exit(100n, b, a)), later = await something(1)
    home.apply(payExit(vault(), out, a))
    // Bob, who has left, tries to be paid again with the state from before
    home.now += 100n
    home.apply(startClosing(vault(), old, b, home.now))
    const stale = await away.export({ kind: 'unused', actor: a, importId: a }, committee, members, { executedThroughMs: old.attestation.executedThroughMs })
    expect(home.outcome(showState(vault(), stale, c))).toBe('predicate:rejected(1511)')
    expect(home.outcome(showState(vault(), await away.export({ kind: 'unused', actor: a, importId: a }, stranger, others), c))).toBe('predicate:rejected(1511)')
    home.apply(showState(vault(), later, c))
    expect(readVault(vault())!.closing).toMatchObject({ sinceMs: home.now, state: { throughMs: away.now } })
    // Not by a state that is yet to come: nothing true would be later than that for as long
    away.now = home.now + 1n
    const alive = await something(2)
    expect(home.outcome(showState(vault(), alive, c))).toBe('predicate:rejected(1511)')
    home.now += 1n
    home.apply(showState(vault(), alive, c))
    expect(readVault(vault())!.closing).toBeNull()
    // The same proof does not close it again; a newer one could, for as long as he has something there
    expect(home.outcome(startClosing(vault(), old, b, home.now))).toBe('import:already_used')
  })
  it('is final once the time is up', async () => {
    const { home, away, vault, sent, begin, something } = world()
    await sent(); await begin()
    home.now += WAIT
    away.now += WAIT * 2n
    expect(home.outcome(showState(vault(), await something(1), c))).toBe('predicate:rejected(1511)')
  })
  it('is only for those with something there, from about now', async () => {
    const { home, away, vault, sent, balance, something } = world(), { message } = await sent()
    const mine = await balance(b), start = (x: LedgerImport, by: Uint8Array, at = home.now) => home.outcome(startClosing(vault(), x, by, at))
    expect([start(mine, b), start(mine, c), start(await something(1), b), start(mine, b, home.now + 700_000n)]).toEqual(['accepted', ...Array(3).fill('predicate:rejected(1511)')])
    expect([a, b].map(by => home.outcome(startClosing(vault(), { deposit: message }, by, home.now)))).toEqual(['accepted', 'predicate:rejected(1511)'])
    expect(away.balance(alice, { resourceId: message.objectId })).toBe(0n)
    // Nor from a state that is yet to come, after which no true one could be shown
    const ahead = await balance(b, { executedThroughMs: home.now + 1n })
    expect(start(ahead, b)).toBe('predicate:rejected(1511)')
    home.now += 1n
    expect(start(ahead, b)).toBe('accepted')
  })
  it('returns deposits when the ledger never signed anything', async () => {
    const { home, usd, vault, deposit, kept, something } = world(), [one, two] = [deposit(100n), deposit(50n, c, a)]
    home.apply(startClosing(vault(), { deposit: one }, a, home.now))
    // Any state at all takes the place of none
    expect(home.outcome(showState(vault(), await something(1, { executedThroughMs: 1n }), c))).toBe('accepted')
    home.now += WAIT
    home.apply(returnDeposit(vault(), one, null, c))
    home.apply(returnDeposit(vault(), two, null, c))
    expect([kept(), home.balance(alice, usd)]).toEqual([0n, 1000n])
  })
})

describe('a ledger whose committee changes', () => {
  type Group = typeof members
  const hash = (g: Group) => committeeConfigHash(committeeOf(g)), three = (g: Group) => g.slice(0, 3)
  const by = (l: TestLedger, what: ObjectRef | ImportedRow, g: Group, at?: Partial<ExecutionSignable>) => l.export(what, committeeOf(g), g, at)
  const no = (code: number) => `predicate:rejected(${code})`
  const stateOf = (l: TestLedger, throughMs = l.now) => ({ root: l.state.root, throughMs })
  function changing() {
    const w = world()
    /** The away ledger's committee `from` signs that `to` follows it for the vault, and that the away ledger's state now is the last it stands by. */
    const hands = (era: bigint, from: Group, to: Group, more: Partial<Handover> = {}, signers = three(from), ref: LedgerRef = TEST_LEDGER) =>
      signHandover(ref, { contract: w.vault().objectId, era, from: committeeOf(from), last: stateOf(w.away), to: committeeOf(to), ...more }, signers)
    const change = (era: bigint, from: Group, to: Group) => {
      const said = hands(era, from, to)
      w.home.apply(followHandover(w.vault(), said, b))
      w.pass(10n)
      return said
    }
    const holds = (who: Uint8Array): ImportedRow => ({ kind: 'account', principalId: who, resourceId: w.bridge.claim.resourceId, balance: w.away.balance([alice, bob, carol].find(s => s.principalId === who)!, w.bridge.claim) })
    const nothing = (i: number): ImportedRow => ({ kind: 'unused', actor: sha256(Uint8Array.of(i)), importId: sha256(Uint8Array.of(i)) })
    const tries = (said: ReturnType<typeof hands>) => w.home.outcome(followHandover(w.vault(), said, a))
    return { ...w, hands, change, holds, nothing, tries, again: (plan: IntentPlan) => w.home.outcome(plan) }
  }

  it('keeps its vault, which from then on believes the new committee alone', async () => {
    const { home, away, pass, vault, usd, sent, exit, change, holds, again, kept } = changing()
    await sent()
    const [paid, proven] = [exit(10n, b, a), exit(20n, b, a)], old = [await by(away, paid, members), await by(away, proven, members)] as const
    home.apply(payExit(vault(), old[0], b))
    pass(10n)
    const last = stateOf(away)
    change(0n, members, others)
    expect(readVault(vault())).toMatchObject({ away: { trust: hash(others), era: 1n, base: last }, closing: null })
    // What the old committee had proven, or signs now, counts no more
    const now = exit(5n)
    expect([old[1], await by(away, now, members), await by(away, now, third)].map(y => home.outcome(payExit(vault(), y, b)))).toEqual(Array(3).fill(no(1508)))
    expect([home.outcome(startClosing(vault(), await by(away, holds(b), members), b, home.now)), home.outcome(payExit(vault(), await by(away, now, others), b))]).toEqual([no(1511), 'accepted'])
    // The exit it had proven is paid on the new one's word, once
    home.apply(payExit(vault(), await by(away, proven, others), b))
    expect(again(payExit(vault(), await by(away, proven, others, { executedThroughMs: 5000n }), b))).toBe('import:already_used')
    // and what was paid on the old one's word is not paid again
    expect(again(payExit(vault(), await by(away, paid, others), b))).toBe('import:already_used')
    expect([kept(), home.balance(alice, usd)]).toEqual([70n, 930n])
    // The new one can hand over in turn
    pass(10n)
    change(1n, others, third)
    expect(readVault(vault())!.away).toMatchObject({ trust: hash(third), era: 2n })
  })
  it('pays an exit from the state the handover names, whoever is silent since', async () => {
    const { home, away, vault, sent, exit, hands, usd } = changing()
    await sent()
    const leaving = exit(20n, b, a), y = await by(away, leaving, members)
    home.apply(followHandover(vault(), hands(0n, members, others), c))
    home.apply(payExit(vault(), y, c))
    expect(home.balance(alice, usd)).toBe(920n)
  })
  it('cannot be won back by the old committee, nor handed over a second time', async () => {
    const { away, vault, sent, hands, change, tries } = changing()
    await sent()
    // Signed and then thought better of: the vault never gets to see it
    const passedOver = hands(0n, members, third), said = change(0n, members, others)
    const all = () => [passedOver, said, hands(0n, members, third), hands(1n, members, third), hands(1n, others, third, {}, members), hands(1n, others, members)].map(tries)
    // The new committee's word is needed, for the next in turn, by its own name
    expect(all()).toEqual([...Array(5).fill(no(1512)), 'accepted'])
    // Believed again by a handover of its own, the first committee is not bound to what it passed over
    change(1n, others, members)
    expect([passedOver, said, hands(1n, members, third)].map(tries)).toEqual(Array(3).fill(no(1512)))
    // Nor can it name a state from before the last handover; the very same one, when nothing happened since, it can
    const { base } = readVault(vault())!.away
    expect([hands(2n, members, third, { last: stateOf(away, 5n) }), hands(2n, members, third, { last: base! })].map(tries)).toEqual([no(1511), 'accepted'])
    change(2n, members, third)
    expect(readVault(vault())!.away).toMatchObject({ trust: hash(third), era: 3n })
  })
  it('changes nothing else, and only as signed', async () => {
    const { home, away, vault, hands, sent, exit } = changing()
    await sent()
    const said = hands(0n, members, others), plan = followHandover(vault(), said, a), v = readVault(vault())!, w = readVault({ ...vault(), datum: plan.outputs![0]!.datum! })!
    const to = (away: object, more = {}) => {
      const p = { ...w.away, ...away }, base = p.base && [1, p.base]
      return home.outcome({ ...plan, outputs: [{ ...plan.outputs![0]!, datum: wire(['Vault', { asset: v.resourceId, claim: [1, v.claim], closing: null, founder: v.founder, limit: u256ToBytes(v.limit), waitMs: v.waitMs,
        away: { base, domain: p.domainIdHash, era: p.era, log: p.logId, trust: p.trust }, ...more }]) }] })
    }
    expect(to({})).toBe('accepted')
    expect([to({ trust: hash(third) }), to({ era: 2n }), to({ base: null }), to({ base: { root: a, throughMs: 1n } }), to({ logId: a }), to({}, { limit: u256ToBytes(999n) }),
      to({}, { waitMs: 1n }), to({}, { claim: [1, a] }), to({}, { founder: a }), to({}, { closing: [1, { sinceMs: home.now, state: null }] })]).toEqual(Array(10).fill(no(1511)))
    // Nor without the statement, by some other one, or by a proof of the away ledger's state
    expect([home.outcome({ ...plan, statements: [] }), home.outcome({ ...plan, statements: [signStatement(TEST_LEDGER, a, UNIT, members)] }),
      home.outcome({ ...plan, statements: [], imports: [{ from: await by(away, exit(1n), members), to: vault() }] })]).toEqual(Array(3).fill(no(1511)))
  })
  it('names no last state that is yet to come, or nothing the new committee signs would count until then', async () => {
    const { home, away, vault, peer, bridge, hands, tries, sent } = changing()
    await sent()
    // A moment too early, and microseconds taken for milliseconds
    const [soon, never] = [home.now + 1n, home.now * 1000n].map(ms => hands(0n, members, others, { last: stateOf(away, ms) })) as [ReturnType<typeof hands>, ReturnType<typeof hands>]
    expect([soon, never].map(tries)).toEqual(Array(2).fill(no(1512)))
    home.now += 1n
    expect([soon, never].map(tries)).toEqual(['accepted', no(1512)])
    // The same for what the other ledger believes about this one
    const told = hands(0n, members, others, { contract: bridge.terms.peer, last: stateOf(home, away.now + 1n) }, members, AWAY), follow = () => away.outcome(followHandover(peer(), told, b))
    expect(follow()).toBe(no(1512))
    away.now += 1n
    expect([follow(), readVault(vault())!.away.era]).toEqual(['accepted', 0n])
  })
  it('needs more than two thirds of the weight that hands over, however it is put together', async () => {
    const { home, vault, hands, tries, sent } = changing()
    await sent()
    const each = (who: Group, more = {}) => who.flatMap(m => hands(0n, members, others, more, [m]))
    // Together or one by one; a member who signs twice counts once
    expect([hands(0n, members, others), hands(0n, members, others, {}, members), each(three(members)), [...hands(0n, members, others, {}, members.slice(0, 2)), ...hands(0n, members, others, {}, members.slice(1, 3))]].map(tries)).toEqual(Array(4).fill('accepted'))
    expect([hands(0n, members, others, {}, members.slice(0, 2)), each(members.slice(0, 2)), [...hands(0n, members, others, {}, members.slice(0, 2)), ...each(members.slice(0, 2))],
      // Strangers' signatures weigh nothing, and those under something else are not for this
      hands(0n, members, others, {}, [...members.slice(0, 2), ...others, carol]),
      ].map(tries)).toEqual(Array(4).fill(no(1512)))
    const mixed = [...each(members.slice(0, 2)), ...each(members.slice(2), { to: committeeOf(third) })]
    expect(home.outcome({ ...followHandover(vault(), hands(0n, members, others), a), statements: mixed })).toBe(no(1511))
    // By weight, not by heads: 5 of 7 are enough, 4 are not
    const heavy = committeeOf([{ ...members[0]!, weight: 4n }, ...members.slice(1).map(m => ({ ...m, weight: 1n }))]), x = changing()
    const [open] = x.home.apply(openVault({ resourceId: x.usd.resourceId, away: L2, trust: committeeConfigHash(heavy), limit: 9n, waitMs: WAIT }, c)) as [VersionedObject]
    const signed = (who: Group) => x.home.outcome(followHandover(open, x.hands(0n, members, others, { contract: open.objectId, from: heavy }, who), a))
    expect([signed(members.slice(0, 1)), signed(members.slice(1)), signed(members.slice(0, 2))]).toEqual([no(1512), no(1512), 'accepted'])
  })
  it('can hand over with as many members as a committee may have, and none is made with more', () => {
    const { home, usd, hands } = changing(), many = Array.from({ length: MAX_COMMITTEE }, (_, i) => testSigner('one of many ' + i)), from = committeeOf(many)
    home.signers.push(...many)
    const [open] = home.apply(openVault({ resourceId: usd.resourceId, away: L2, trust: committeeConfigHash(from), limit: 9n, waitMs: WAIT }, c)) as [VersionedObject]
    const signed = (n: number) => home.outcome(followHandover(open, hands(0n, many, others, { contract: open.objectId, from }, many.slice(0, n)), a))
    expect([signed(38), signed(39), signed(58)]).toEqual([no(1512), 'accepted', 'accepted'])
    // Not when it wants to hand over, but when it is made, or put together by hand and asked for its first signature
    const none = 'one of more than 58 could never hand over'
    expect(() => committeeOf([...many, alice])).toThrow(none)
    expect(() => settlementQC({ members: [...from.members, ...from.members] }, 'execution', () => undefined)).toThrow(none)
  }, 60_000)
  it('hands over to the wrong hands by nobody alone', async () => {
    const { home, away, vault, bridge, usd, sent, exit, hands, tries, kept, w } = changing(), [one] = members as [Group[number]]
    await sent()
    // A member, or who founded the vault, wants it for a committee of their own
    const mine = [one], own = committeeOf(mine)
    const says = (more: Partial<Handover>, signers: Group = mine) => hands(0n, members, mine, more, signers)
    expect([says({}), says({}, [carol]), says({ from: own }), says({ from: own }, [carol]),
      // with the members' names, but weights of their own choice; with names left out; or for their own name often
      says({ from: { members: committeeOf(members).members.map(m => ({ ...m, weight: m.principalId === one.principalId ? 100n : 1n })) } }),
      says({ from: { members: committeeOf(members).members.slice(0, 1) } }), says({ from: { members: Array(4).fill(own.members[0]) } })].map(tries)).toEqual(Array(7).fill(no(1512)))
    // The committee's word for another vault, for another turn, or for another ledger does not serve either
    const v = vault(), on = (said: ReturnType<typeof hands>) => home.outcome(followHandover(v, said, a)), ours = { contract: v.objectId }
    const [other] = home.apply(openVault({ resourceId: usd.resourceId, away: L2, trust, limit: 9n, waitMs: WAIT }, c)) as [VersionedObject]
    expect([hands(0n, members, mine, { contract: other.objectId }), hands(1n, members, mine, ours)].map(on)).toEqual(Array(2).fill(no(1512)))
    expect(on(hands(0n, members, mine, ours, three(members), AWAY))).toBe('statement:wrong_domain')
    // Two that are for different vaults do not go in one transition by one statement
    const both = followHandover(v, hands(0n, members, others, ours), a), second = followHandover(other, hands(0n, members, others, { contract: other.objectId }), a)
    expect(home.outcome({ ...both, inputs: [...both.inputs!, ...second.inputs!], outputs: [...both.outputs!, ...second.outputs!] })).toBe(no(1512))
    // Without a statement the vault takes nothing from them: not a state they sign, nor themselves as who opened it or issues the claim
    const stolen = await by(away, exit(100n, b, one.principalId), mine)
    expect([home.outcome(payExit(v, stolen, one.principalId)), home.outcome(startClosing(v, stolen, one.principalId, home.now))]).toEqual([no(1508), no(1511)])
    expect(away.outcome({ signers: [c], guards: policyOf(bridge.claim), deltas: [{ entry: w(5n), direction: 'mint', capability: null, redeemer: UNIT }], outputs: [credit(c, w(5n))] })).toBe(no(1506))
    expect(kept()).toBe(100n)
  })
  it('hands over while a vault is closing without an older state winning', async () => {
    const { home, away, vault, sent, holds, nothing, hands, tries } = changing()
    await sent()
    const early = hands(0n, members, others)
    away.now += 10n
    const last = await by(away, holds(b), members), same = hands(0n, members, others)
    home.now += 50n
    home.apply(startClosing(vault(), last, b, home.now))
    const closing = readVault(vault())!.closing!, before = home.state
    // One that names an older state than the one shown is refused, one that names the state shown is not
    expect(tries(early)).toBe(no(1511))
    home.apply(followHandover(vault(), same, a))
    expect(readVault(vault())).toMatchObject({ away: { trust: hash(others), base: closing.state }, closing })
    away.now += 1n
    expect(home.outcome(showState(vault(), await by(away, nothing(1), members), a))).toBe(no(1511))
    home.apply(showState(vault(), await by(away, nothing(1), others), a))
    expect(readVault(vault())!.closing!.state!.throughMs).toBe(away.now)
    // A later state takes the place of the one shown; from after closing began, it opens the vault
    home.state = before
    home.apply(followHandover(vault(), hands(0n, members, third), a))
    expect(readVault(vault())!.closing).toMatchObject({ sinceMs: closing.sinceMs, state: { throughMs: away.now } })
    home.state = before
    away.now = home.now += 5n
    const alive = hands(0n, members, third)
    home.apply(followHandover(vault(), alive, a))
    expect(readVault(vault())).toMatchObject({ away: { trust: hash(third) }, closing: null })
    // Too late, once the time is up
    home.state = before
    home.now += WAIT
    expect(tries(alive)).toBe(no(1511))
  })
  it('leaves the way out when it hands over to a committee that never answers', async () => {
    const { home, away, vault, usd, sent, holds, nothing, hands, deposit, kept, bridge, again } = changing()
    await sent()
    const nobody = third, late = deposit(40n, c)
    const [bobs, missing] = [await by(away, holds(b), members), await by(away, bridge.unminted(late), members)]
    home.apply(followHandover(vault(), hands(0n, members, nobody), a))
    // The old committee signs what suits it; that is not shown
    away.now += 50n
    const { base } = readVault(vault())!.away, before = home.state
    expect(home.outcome(startClosing(vault(), await by(away, holds(b), members), b, home.now))).toBe(no(1511))
    // Bob starts with the state the handover names, and so can Alice, who only has a deposit under way
    home.apply(startClosing(vault(), bobs, b, home.now))
    const { closing } = readVault(vault())!
    expect(closing!.state).toEqual(base)
    home.state = before
    home.apply(startClosing(vault(), { deposit: late }, a, home.now))
    expect(readVault(vault())!.closing).toEqual(closing)
    expect(home.outcome(showState(vault(), await by(away, nothing(1), members), a))).toBe(no(1511))
    home.now += WAIT
    home.apply(takeClaim(vault(), bobs, b))
    home.apply(returnDeposit(vault(), late, missing, b))
    expect([kept(), home.balance(bob, usd), home.balance(alice, usd)]).toEqual([0n, 100n, 900n])
    expect(again(takeClaim(vault(), bobs, b))).toBe('import:already_used')
  })
  it('takes no more than what is in the vault, whatever a committee signs', async () => {
    const { home, away, bridge, vault, sent, exit, change, again } = changing()
    await sent()
    change(0n, members, others)
    // A committee that signs a state nobody reached: claims from nowhere, and an exit of them
    const claim = bridge.claim.resourceId
    away.state = away.state.with([...balanceKey(b, claim), encodeBalance(10_000n)],
      [topic('supply', claim), 'supply', new Uint8Array(), encodeLedgerCbor(encodeSupplyRecord({ totalMinted: 10_000n, totalBurned: 0n, circulating: 10_000n }))])
    const [most, all] = [await by(away, exit(101n), others), await by(away, exit(100n), others)]
    expect(again(payExit(vault(), most, b))).toBe('account:insufficient')
    home.apply(payExit(vault(), all, b))
    expect(again(payExit(vault(), await by(away, exit(1n), others), b))).toBe('account:insufficient')
  })
  it('lets nobody have an allowance over what it holds, alone or along with something it accepts', async () => {
    const { home, away, vault, usd, sent, exit, hands, holds, kept } = changing()
    await sent()
    const from = () => ({ object: vault(), redeemer: UNIT, signers: [b] }), terms = { to: b, resourceIds: [usd.resourceId] }
    const grants = () => [allow({ ...terms, from: from() }), empower({ from: from(), to: b, scope: 'any' })]
    const leaving = await by(away, exit(10n, b), members), handover = hands(0n, members, others)
    const good = () => [payExit(vault(), leaving, b), followHandover(vault(), handover, b)]
    const closing = startClosing(vault(), await by(away, holds(b), members), b, home.now)
    for (const plan of [...good(), closing]) {
      expect(home.outcome(plan)).toBe('accepted')
      for (const g of grants()) expect(home.outcome({ ...plan, outputs: [...plan.outputs ?? [], ...g.outputs!] })).toBe(no(1501))
    }
    for (const g of grants()) {
      expect(home.outcome(g)).toBe(no(1501))
      expect(home.outcome({ ...g, refs: [] })).toBe('capability:grantor_unsigned')
    }
    // Nor once it is closing, or has closed for good
    home.apply(closing)
    for (const g of grants()) expect(home.outcome(g)).toBe(no(1501))
    home.now += WAIT
    for (const g of grants()) expect(home.outcome(g)).toBe(no(1501))
    expect(kept()).toBe(100n)
  })
  it('has its deposits believed away by the same rules', async () => {
    const { home, away, bridge, start, peer, receive, deposit, hands, usd } = changing(), first = deposit(10n)
    // The home ledger's committee hands over too, for the peer away and on that ledger
    const told = (era: bigint, from: Group, to: Group, signers = three(from)) => hands(era, from, to, { contract: bridge.terms.peer, last: stateOf(home) }, signers, AWAY), last = stateOf(home), said = told(0n, members, others)
    const [proven, early] = [await by(home, first, members), await by(home, deposit(20n), members)]
    away.apply(receive(proven, b))
    expect(away.outcome(followHandover(peer(), told(0n, members, others, members.slice(0, 2)), b))).toBe(no(1512))
    away.apply(followHandover(peer(), said, b))
    expect(readPeer(peer())).toEqual({ logId: TEST_LEDGER.logId, domainIdHash: sha256(utf8(TEST_LEDGER.domainId)), trust: hash(others), era: 1n, base: last })
    home.now += 10n
    const later = deposit(30n), outcomes = (xs: LedgerImport[]) => xs.map(y => away.outcome(receive(y, b)))
    expect(outcomes([early, await by(home, later, members), await by(home, later, others), await by(home, first, others)])).toEqual([no(1506), no(1506), 'accepted', 'import:already_used'])
    expect(away.outcome(followHandover(peer(), told(1n, members, third), b))).toBe(no(1512))
    // Without the peer as it is now, or by one somebody made that still believes the old committee, nothing is minted
    const x = await by(home, later, members), fresh = { ownership: start.ownership, datum: start.datum, redeemer: UNIT }, [theirs] = away.apply({ signers: [b], outputs: [fresh] })
    expect(away.outcome({ ...receive(x, b), refs: [] })).toBe(no(1506))
    expect(away.outcome({ ...receive(x, b), refs: [theirs!] })).toBe(no(1506))
    expect(() => bridge.receive(theirs!, x, b)).toThrow('another peer')
    expect(away.outcome(bridge.receive(start, x, b))).toBe('object:not_found')
    const [thing] = away.apply({ signers: [b], outputs: [{ ownership: owned(bob) }] })
    expect(away.outcome({ signers: [b], inputs: [{ object: thing! }], outputs: [{ ...fresh, successorOf: thing! }] })).toBe(no(1503))
    expect(away.outcome({ signers: [c], inputs: [{ object: peer(), redeemer: UNIT }] })).toBe(no(1511))
    expect(home.balance(alice, usd)).toBe(940n)
  })
  it('is explained before it is signed', () => {
    const { vault, hands, peer } = changing(), object = vault()
    expect(reviewIntent(draft(TEST_LEDGER, followHandover(object, hands(0n, members, others), b)), b, () => object)).toMatchObject({ gives: [], receives: [], concerns: [],
      locks: [{ rules: { module: 'vault', terms: { away: { trust: hash(others) } } } }] })
    expect(readPeer(peer())).toMatchObject({ trust, era: 0n, base: null })
  })
})
