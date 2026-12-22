import { describe, expect, it } from 'vitest'
import { committeeConfigHash, committeeOf, sha256, u256ToBytes, utf8, type ExecutionSignable, type ImportedRow, type LedgerImport, type ObjectRef, type ResourceEntry, type VersionedObject } from '@chronolog-ledger/core'
import {
  accountOf, asset, Bridge, buildIntent, credit, defineAsset, openVault, pay, payExit, payOut, readMessage, readVault, returnDeposit, reviewIntent, showState, startClosing,
  takeClaim, VAULT_REF, vault as guard, type IntentPlan, type LedgerRef, type NewOutput,
} from './index.js'
import { wire } from './codec.js'
import { owned, TEST_LEDGER, TestLedger, testSigner } from './testing.js'

const [alice, bob, carol] = ['alice', 'bob', 'carol'].map(testSigner) as [ReturnType<typeof testSigner>, ReturnType<typeof testSigner>, ReturnType<typeof testSigner>]
const members = [1, 2, 3, 4].map(n => testSigner('member ' + n)), committee = committeeOf(members), trust = committeeConfigHash(committee)
const others = [5, 6, 7, 8].map(n => testSigner('member ' + n)), stranger = committeeOf(others)
const [a, b, c] = [alice, bob, carol].map(s => s.principalId) as [Uint8Array, Uint8Array, Uint8Array]
const L2 = { logId: sha256(utf8('other-log')), domainId: 'market', issuer: c, name: 'usd from home' }, AWAY: LedgerRef = { logId: L2.logId, domainId: L2.domainId, authorityCutMs: 1n }
const UNIT = wire({ _unit: true }), WAIT = 3_600_000n, ANOTHER = sha256(utf8('another command'))

/** Alice has 1000 usd in her account at home, where a vault for the other ledger is open. */
function world(more: { limit?: bigint; trusts?: Uint8Array | null } = {}) {
  const usd = asset(TEST_LEDGER, a, { name: 'usd' }), trusts = more.trusts === undefined ? trust : more.trusts
  const home = new TestLedger([alice, bob, carol], { programs: [guard] })
  home.apply(defineAsset(usd, [{ to: a, entry: { resourceId: usd.resourceId, amount: 1000n }, toAccount: true }]))
  const open = openVault({ resourceId: usd.resourceId, away: L2, trust: trusts, limit: more.limit ?? 500n, waitMs: WAIT }, c)
  const [first] = home.apply(open) as [VersionedObject]
  const bridge = new Bridge({ home: { ...TEST_LEDGER, resourceId: usd.resourceId, vault: first.objectId }, away: L2, trust: trusts })
  const away = new TestLedger([alice, bob, carol], { programs: [guard, bridge.policy.program], resources: [bridge.claim] }, AWAY)
  const $ = (amount: bigint): ResourceEntry => ({ resourceId: usd.resourceId, amount }), w = (amount: bigint): ResourceEntry => ({ resourceId: bridge.claim.resourceId, amount })
  const shows = (l: TestLedger, what: ObjectRef | ImportedRow, at: Partial<ExecutionSignable> = {}) => l.export(what, committee, members.slice(0, 3), at)
  const vault = () => [...home.state.objects.keys()].map(k => home.state.objects.get(k)!).find(o => readVault(o))!
  const kept = () => home.state.accounts.get(Buffer.from(accountOf(first)).toString('hex') + Buffer.from(usd.resourceId).toString('hex'))?.balance ?? 0n
  const deposit = (amount: bigint, to = b, from = a) => home.apply(bridge.deposit(vault(), { from, to, amount }))[0]!
  /** Alice sends 100 to Bob on the away ledger, where it is minted. */
  async function sent() {
    const message = deposit(100n), x = await shows(home, message)
    away.apply(bridge.receive(x, c))
    return { message, x }
  }
  const exit = (amount: bigint, from = b, to = from) => away.apply(bridge.exit({ from, to, amount }))[0]!
  const balance = (who: Uint8Array, at?: Partial<ExecutionSignable>) => shows(away, { kind: 'account', principalId: who, resourceId: bridge.claim.resourceId,
    balance: away.balance([alice, bob, carol].find(s => s.principalId === who)!, bridge.claim) }, at)
  /** Nothing in particular of the away ledger's state, to show the state by. */
  const something = (n: number, at?: Partial<ExecutionSignable>) => shows(away, { kind: 'unused', actor: sha256(Uint8Array.of(n)), importId: sha256(Uint8Array.of(n)) }, at)
  const begin = async (by = b) => home.apply(startClosing(vault(), await balance(by), by, home.now))
  const supply = () => away.state.supply.get(Buffer.from(bridge.claim.resourceId).toString('hex'))!.circulating
  return { usd, bridge, home, away, open, vault, kept, $, w, shows, deposit, sent, exit, balance, something, begin, supply }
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
    expect(home.outcome(payExit(vault(), x, a))).toBe('intent:duplicate_already_committed')
    expect(home.outcome({ ...payExit(vault(), x, a), commandId: ANOTHER })).toBe('import:already_used')
  })
  it('uses a message once, whichever later state proves it, and only where it was meant', async () => {
    const { bridge, home, away, shows, sent, usd } = world(), { message, x } = await sent()
    expect(away.outcome({ ...bridge.receive(x, a), commandId: ANOTHER })).toBe('import:already_used')
    home.now += 50n
    home.apply(pay({ from: a, to: c, resourceId: usd.resourceId, amount: 1n }))
    const again = await shows(home, message)
    expect(again.attestation.domainStateRoot).not.toEqual(x.attestation.domainStateRoot)
    expect(away.outcome({ ...bridge.receive(again, a), commandId: ANOTHER })).toBe('import:already_used')
  })
  it('lets nobody use up what is for someone else', async () => {
    const { bridge, away, home, shows, deposit } = world(), x = await shows(home, deposit(100n))
    const [mine] = away.apply({ signers: [c], outputs: [{ ownership: owned(carol) }] })
    const waste = (to: NonNullable<IntentPlan['imports']>[number]['to'], more: Partial<IntentPlan> = {}) => away.outcome({ signers: [c], commandId: sha256(utf8('waste')), imports: [{ from: x, to }], ...more })
    expect(waste(mine!, { inputs: [{ object: mine! }] })).toBe('import:bad_target')
    expect(waste({ delta: 0 })).toBe('import:bad_target')
    expect(waste({ delta: 0 }, { deltas: [{ entry: { resourceId: bridge.claim.resourceId, amount: 1n }, direction: 'burn', capability: null, redeemer: UNIT }] })).not.toBe('accepted')
    away.apply(bridge.receive(x, c))
    expect(away.balance(bob, bridge.claim)).toBe(100n)
  })
  it('believes only the committee its terms name, about what is in the state', async () => {
    const { bridge, home, away, shows, sent, deposit } = world(), { x } = await sent(), message = deposit(50n), good = await shows(home, message)
    const plan = (y: LedgerImport) => away.outcome(bridge.receive(y, c))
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
  it('can go by the committees its log configured instead', async () => {
    const { bridge, home, away, shows, deposit } = world({ trusts: null }), x = await shows(home, deposit(50n))
    expect(away.outcome(bridge.receive(x, c))).toBe('predicate:rejected(1506)')
    away.sources = [{ ...TEST_LEDGER, committeeConfigHash: trust }]
    expect(away.outcome(bridge.receive(x, c))).toBe('accepted')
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
    expect(away.outcome({ signers: [a], deltas: [{ entry: w(5n), direction: 'mint', capability: null, redeemer: UNIT }], outputs: [credit(a, w(5n))] })).toBe('predicate:rejected(1506)')
  })
  it('mints exactly what was sent, for whom it was sent to, and pays out exactly what was burned', async () => {
    const { bridge, home, away, shows, deposit, w, $, vault, exit, usd } = world(), plan = bridge.receive(await shows(home, deposit(100n)), c), [mint] = plan.deltas!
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
    const { bridge, home, away, shows, deposit, vault, open } = world(), message = deposit(100n), good = bridge.receive(await shows(home, message), c)
    const plain = (ownership: NewOutput['ownership']): NewOutput => ({ datum: message.datum, ownership })
    const unjudged: NewOutput['ownership'] = { kind: 'ownedByPredicate', predicateRef: VAULT_REF, paramsDigest: new Uint8Array(32), checkOnInit: false }
    for (const fake of home.apply({ signers: [a], outputs: [plain(unjudged), plain({ kind: 'immutable' })] }))
      expect(away.outcome({ ...good, imports: [{ from: await shows(home, fake), to: { delta: 0 } }] })).toBe('predicate:rejected(1506)')
    // Nor is a vault opened closing, or by turning something else into one
    const closing = wire(['Vault', { asset: a, awayDomain: a, awayLog: a, claim: a, closing: [1, { sinceMs: 0n, state: null }], limit: u256ToBytes(1n), trust: null, waitMs: 0n }])
    expect(home.outcome({ signers: [a], outputs: [{ ...open.outputs![0]!, datum: closing }] })).toBe('predicate:rejected(1503)')
    const [thing] = home.apply({ signers: [a], outputs: [{ ownership: owned(alice) }] })
    expect(home.outcome({ signers: [a], inputs: [{ object: thing! }], outputs: [{ ...open.outputs![0]!, successorOf: thing! }] })).toBe('predicate:rejected(1503)')
    expect(bridge.matches({ ...vault(), objectId: a })).toBe(false)
  })
  it('is explained before it is signed', async () => {
    const { bridge, home, away, vault, $, w, shows, sent, exit } = world(), object = vault(), find = () => object
    const terms = { kind: 'deposit', to: b, amount: 100n }, going = reviewIntent(buildIntent(TEST_LEDGER, bridge.deposit(object, { from: a, to: b, amount: 100n })), a, find)
    expect(going).toMatchObject({ gives: [$(100n)], receives: [], concerns: [], locks: [{ rules: { module: 'message', terms } }] })
    const { x } = await sent(), arrival = reviewIntent(buildIntent(AWAY, bridge.receive(x, b)), b, () => null)
    expect([arrival.receives, arrival.imports.length, arrival.concerns]).toEqual([[w(100n)], 1, []])
    const back = reviewIntent(buildIntent(TEST_LEDGER, payExit(object, await shows(away, exit(5n)), b)), b, find)
    expect(back).toMatchObject({ receives: [$(5n)], concerns: [], settles: [{ rules: { module: 'vault' }, draws: [$(5n)] }] })
    expect(reviewIntent(buildIntent(TEST_LEDGER, payExit(object, await shows(away, exit(6n)), b)), b, () => null).concerns.map(q => q.kind)).toEqual(['unknown-input'])
    expect(home.balance(bob, { resourceId: $(1n).resourceId })).toBe(0n)
  })
})

describe('the way out of a ledger that went silent', () => {
  it('pays everyone from the last state it signed', async () => {
    const { bridge, home, away, usd, vault, kept, sent, exit, begin, balance, shows, deposit, $ } = world()
    await sent()
    const claim = bridge.claim.resourceId
    away.apply(pay({ from: b, to: c, resourceId: claim, amount: 30n }))
    const [inObject] = away.apply(payOut({ from: c, to: c, resourceId: claim, amount: 10n }))
    const leaving = exit(20n), late = deposit(40n, c)
    away.now += 10n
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
    home.apply({ signers: [a], commandId: sha256(utf8('gift')), withdrawals: [{ principalId: a, resourceId: usd.resourceId, amount: 500n }], outputs: [credit(accountOf(vault()), $(500n))] })
    expect([payExit(vault(), out, c), takeClaim(vault(), bobs, b), takeClaim(vault(), coin, c)].map(p => home.outcome({ ...p, commandId: ANOTHER })))
      .toEqual(Array(3).fill('import:already_used'))
    expect(home.outcome({ ...returnDeposit(vault(), late, missing, a), commandId: ANOTHER })).toBe('object:already_consumed')
  })
  it('pays a claim only to its owner, in full, and from the final state alone', async () => {
    const { home, away, vault, sent, balance, begin, $, bridge, shows, exit } = world(), { message: arrived } = await sent()
    const old = await balance(b)
    away.now += 5n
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
    await expect(shows(away, bridge.unminted(arrived))).rejects.toThrow('ROW_IN_STATE')
    expect(home.outcome(returnDeposit(vault(), arrived, null, a))).toBe('predicate:rejected(1508)')
    // The same state signed by a committee of one's own is nobody's
    const own = await away.export({ kind: 'account', principalId: b, resourceId: bridge.claim.resourceId, balance: 90n }, stranger, others)
    expect(home.outcome(takeClaim(vault(), own, b))).toBe('predicate:rejected(1508)')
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
    away.now = home.now + 1n
    home.apply(showState(vault(), await something(2), c))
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
