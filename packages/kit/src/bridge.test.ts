import { describe, expect, it } from 'vitest'
import { committeeConfigHash, committeeOf, sha256, u256ToBytes, utf8, type ExecutionSignable, type ImportedRow, type LedgerImport, type ObjectRef, type ResourceEntry, type VersionedObject } from '@chronolog-ledger/core'
import {
  accountOf, allow, announceHandover, asset, Bridge, buildIntent, credit, defineAsset, empower, followHandover, HANDOVER_ROLE, hold, openVault, pay, payExit, payOut, placeHold, readHold, readMessage, readPeer, readVault, releaseExpired, returnDeposit, reviewIntent, showState, startClosing,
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
  const home = new TestLedger([alice, bob, carol], { programs: [guard, hold] })
  home.apply(defineAsset(usd, [{ to: a, entry: { resourceId: usd.resourceId, amount: 1000n }, toAccount: true }]))
  const open = openVault({ resourceId: usd.resourceId, away: L2, trust: trusts, limit: more.limit ?? 500n, waitMs: WAIT }, c)
  const [first] = home.apply(open) as [VersionedObject]
  const bridge = new Bridge({ home: { ...TEST_LEDGER, resourceId: usd.resourceId, vault: first.objectId }, away: L2, trust: trusts })
  const away = new TestLedger([alice, bob, carol], { programs: [guard, bridge.policy.program], resources: [bridge.claim], objects: [bridge.peer] }, AWAY)
  const peer = () => away.state.objects.get(Buffer.from(bridge.peer.objectId).toString('hex'))!, receive = (x: LedgerImport, by: Uint8Array) => bridge.receive(peer(), x, by)
  const $ = (amount: bigint): ResourceEntry => ({ resourceId: usd.resourceId, amount }), w = (amount: bigint): ResourceEntry => ({ resourceId: bridge.claim.resourceId, amount })
  const shows = (l: TestLedger, what: ObjectRef | ImportedRow, at: Partial<ExecutionSignable> = {}) => l.export(what, committee, members.slice(0, 3), at)
  const vault = () => [...home.state.objects.keys()].map(k => home.state.objects.get(k)!).find(o => readVault(o))!
  const kept = () => home.state.accounts.get(Buffer.from(accountOf(first)).toString('hex') + Buffer.from(usd.resourceId).toString('hex'))?.balance ?? 0n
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
  return { usd, bridge, peer, receive, home, away, open, vault, kept, $, w, shows, deposit, sent, exit, balance, something, begin, supply }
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
    const { bridge, home, away, shows, sent, usd, receive } = world(), { message, x } = await sent()
    expect(away.outcome({ ...receive(x, a), commandId: ANOTHER })).toBe('import:already_used')
    home.now += 50n
    home.apply(pay({ from: a, to: c, resourceId: usd.resourceId, amount: 1n }))
    const again = await shows(home, message)
    expect(again.attestation.domainStateRoot).not.toEqual(x.attestation.domainStateRoot)
    expect(away.outcome({ ...receive(again, a), commandId: ANOTHER })).toBe('import:already_used')
  })
  it('lets nobody use up what is for someone else', async () => {
    const { bridge, away, home, shows, deposit, receive } = world(), x = await shows(home, deposit(100n))
    const [mine] = away.apply({ signers: [c], outputs: [{ ownership: owned(carol) }] })
    const waste = (to: NonNullable<IntentPlan['imports']>[number]['to'], more: Partial<IntentPlan> = {}) => away.outcome({ signers: [c], commandId: sha256(utf8('waste')), imports: [{ from: x, to }], ...more })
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
  it('can go by the committees its log configured instead', async () => {
    const { bridge, home, away, shows, deposit, receive } = world({ trusts: null }), x = await shows(home, deposit(50n))
    expect(away.outcome(receive(x, c))).toBe('predicate:rejected(1506)')
    away.sources = [{ ...TEST_LEDGER, committeeConfigHash: trust }]
    expect(away.outcome(receive(x, c))).toBe('accepted')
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
    const vaultWith = (more: object, base: object | null = null) => home.outcome({ signers: [a], outputs: [{ ...open.outputs![0]!, datum: wire(['Vault', { asset: a, claim: a, closing: null,
      away: { base: base && [1, base], domain: a, era: 0n, log: a, trust: null }, limit: u256ToBytes(1n), waitMs: 0n, ...more }]) }] })
    expect(vaultWith({})).toBe('accepted')
    // or with a state noted that nobody vouched for
    expect([vaultWith({ closing: [1, { sinceMs: 0n, state: null }] }), vaultWith({}, { root: a, throughMs: 5n })]).toEqual(Array(2).fill('predicate:rejected(1503)'))
    const [thing] = home.apply({ signers: [a], outputs: [{ ownership: owned(alice) }] })
    expect(home.outcome({ signers: [a], inputs: [{ object: thing! }], outputs: [{ ...open.outputs![0]!, successorOf: thing! }] })).toBe('predicate:rejected(1503)')
    expect(bridge.matches({ ...vault(), objectId: a })).toBe(false)
  })
  it('is explained before it is signed', async () => {
    const { bridge, home, away, vault, $, w, shows, sent, exit, receive } = world(), object = vault(), find = () => object
    const terms = { kind: 'deposit', to: b, amount: 100n }, going = reviewIntent(buildIntent(TEST_LEDGER, bridge.deposit(object, { from: a, to: b, amount: 100n })), a, find)
    expect(going).toMatchObject({ gives: [$(100n)], receives: [], concerns: [], locks: [{ rules: { module: 'message', terms } }] })
    const { x } = await sent(), arrival = reviewIntent(buildIntent(AWAY, receive(x, b)), b, () => null)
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

describe('a ledger whose committee changes', () => {
  type Group = typeof members
  const third = [9, 10, 11, 12].map(n => testSigner('member ' + n)), hash = (g: Group) => committeeConfigHash(committeeOf(g))
  const by = (l: TestLedger, what: ObjectRef | ImportedRow, g: Group, at?: Partial<ExecutionSignable>) => l.export(what, committeeOf(g), g, at)
  const no = (code: number) => `predicate:rejected(${code})`
  /** Carol is an administrator of both logs. */
  function changing(more: Parameters<typeof world>[0] = {}) {
    const w = world(more)
    w.home.roles = w.away.roles = [[c, HANDOVER_ROLE]]
    const announce = (l: TestLedger, era: bigint, from: Group, to: Group) => l.apply(announceHandover({ era, from: hash(from), to: hash(to) }, c))[0]!
    /** The away ledger's committee `from` signs that `to` follows it, and the vault follows. */
    const change = async (era: bigint, from: Group, to: Group) => {
      const message = announce(w.away, era, from, to), x = await by(w.away, message, from)
      w.home.apply(followHandover(w.vault(), x, b))
      w.away.now += 10n
      return { message, x }
    }
    const holds = (who: Uint8Array): ImportedRow => ({ kind: 'account', principalId: who, resourceId: w.bridge.claim.resourceId, balance: w.away.balance([alice, bob, carol].find(s => s.principalId === who)!, w.bridge.claim) })
    const nothing = (i: number): ImportedRow => ({ kind: 'unused', actor: sha256(Uint8Array.of(i)), importId: sha256(Uint8Array.of(i)) })
    return { ...w, announce, change, holds, nothing, again: (plan: IntentPlan) => w.home.outcome({ ...plan, commandId: ANOTHER }) }
  }

  it('keeps its vault, which from then on believes the new committee alone', async () => {
    const { home, away, vault, usd, sent, exit, change, holds, again, kept, announce } = changing()
    await sent()
    const [paid, proven] = [exit(10n, b, a), exit(20n, b, a)], old = [await by(away, paid, members), await by(away, proven, members)] as const
    home.apply(payExit(vault(), old[0], b))
    away.now += 10n
    const { x } = await change(0n, members, others), v = vault()
    expect(readVault(v)).toMatchObject({ away: { trust: hash(others), era: 1n, base: { root: x.attestation.domainStateRoot, throughMs: x.attestation.executedThroughMs } }, closing: null })
    expect(readMessage(x.row.kind === 'object' ? x.row.object : v)).toEqual({ kind: 'handover', era: 0n, from: trust, to: hash(others) })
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
    away.now += 10n
    const next = await by(away, announce(away, 1n, others, third), others)
    home.apply(followHandover(vault(), next, a))
    expect(readVault(vault())!.away).toMatchObject({ trust: hash(third), era: 2n })
  })
  it('pays an exit from the state that announced the handover, whoever is silent since', async () => {
    const { home, away, vault, sent, exit, announce, usd } = changing()
    await sent()
    const leaving = exit(20n, b, a), message = announce(away, 0n, members, others)
    const [x, y] = [await by(away, message, members), await by(away, leaving, members)]
    home.apply(followHandover(vault(), x, c))
    home.apply(payExit(vault(), y, c))
    expect(home.balance(alice, usd)).toBe(920n)
  })
  it('cannot be won back by the old committee, nor handed over a second time', async () => {
    const { home, away, vault, sent, announce, change, again } = changing()
    await sent()
    // Announced and then thought better of: the vault never gets to see it
    const passedOver = announce(away, 0n, members, third), { x, message } = await change(0n, members, others)
    const tries = async (who: Group) => {
      const made = [announce(away, 0n, members, third), announce(away, 1n, members, third), announce(away, 1n, others, members), passedOver, message]
      return await Promise.all(made.map(async m => again(followHandover(vault(), await by(away, m, who), a))))
    }
    expect(await tries(members)).toEqual([no(1511), no(1511), no(1511), no(1511), 'import:already_used'])
    // The new committee's word is needed, for the next in turn, by its own name
    expect(await tries(others)).toEqual([no(1511), no(1511), 'accepted', no(1511), 'import:already_used'])
    expect(again(followHandover(vault(), x, a))).toBe('import:already_used')
    // Believed again by a handover of its own, the first committee is not bound to what it passed over
    away.now += 10n
    await change(1n, others, members)
    expect(await tries(members)).toEqual([no(1511), no(1511), no(1511), no(1511), 'import:already_used'])
    // A state from before the last handover is not news either
    expect(home.outcome(followHandover(vault(), await by(away, announce(away, 2n, members, third), members, { executedThroughMs: 5n }), a))).toBe(no(1511))
    await change(2n, members, third)
    expect(readVault(vault())!.away).toMatchObject({ trust: hash(third), era: 3n })
  })
  it('changes nothing else, and only as announced', async () => {
    const { home, away, vault, announce, sent, exit } = changing()
    await sent()
    const x = await by(away, announce(away, 0n, members, others), members), plan = followHandover(vault(), x, a), v = readVault(vault())!, w = readVault({ ...vault(), datum: plan.outputs![0]!.datum! })!
    const to = (away: object, more = {}) => {
      const p = { ...w.away, ...away }, base = p.base && [1, p.base]
      return home.outcome({ ...plan, outputs: [{ ...plan.outputs![0]!, datum: wire(['Vault', { asset: v.resourceId, claim: v.claim, closing: null, limit: u256ToBytes(v.limit), waitMs: v.waitMs,
        away: { base, domain: p.domainIdHash, era: p.era, log: p.logId, trust: p.trust && [1, p.trust] }, ...more }]) }] })
    }
    expect(to({})).toBe('accepted')
    expect([to({ trust: hash(third) }), to({ trust: null }), to({ era: 2n }), to({ base: null }), to({ base: { root: a, throughMs: 1n } }), to({ logId: a }), to({}, { limit: u256ToBytes(999n) }),
      to({}, { waitMs: 1n }), to({}, { closing: [1, { sinceMs: home.now, state: null }] })]).toEqual(Array(9).fill(no(1511)))
    // Nor without the proof, by another message, or by one that others signed
    expect([home.outcome({ ...plan, imports: [] }), home.outcome({ ...plan, imports: [{ from: await by(away, exit(1n), members), to: vault() }] }), home.outcome(followHandover(vault(), await by(away, x.row.kind === 'object' ? x.row.object : vault(), others), a))]).toEqual(Array(3).fill(no(1511)))
    // A vault that goes by its log's authority is not handed over
    const free = changing({ trusts: null })
    free.home.sources = [{ ...AWAY, committeeConfigHash: trust }]
    expect(free.home.outcome(followHandover(free.vault(), await by(free.away, free.announce(free.away, 0n, members, others), members), a))).toBe(no(1511))
  })
  it('is announced only by an administrator of the ledger', async () => {
    const { home, away, vault } = changing(), m = { era: 0n, from: trust, to: hash(others) }
    expect([announceHandover(m, c), announceHandover(m, b), announceHandover({ ...m, to: trust }, c)].map(p => away.outcome(p))).toEqual(['accepted', no(1512), no(1503)])
    away.roles = []
    expect(away.outcome(announceHandover(m, c))).toBe(no(1512))
    // An object that says the same and was not judged is none
    const [told] = announceHandover(m, b).outputs!, [fake] = away.apply({ signers: [b], outputs: [{ datum: told!.datum!, ownership: { kind: 'immutable' } }] })
    const proof = await by(away, fake!, members), as = { ...proof, row: { kind: 'object' as const, object: { ...fake!, ownership: told!.ownership } } }
    expect(home.outcome({ ...followHandover(vault(), as, a), imports: [{ from: proof, to: vault() }] })).toBe(no(1511))
  })
  it('hands over while a vault is closing without an older state winning', async () => {
    const { home, away, vault, sent, holds, nothing, announce } = changing()
    await sent()
    const early = await by(away, announce(away, 0n, members, others), members)
    away.now += 10n
    const last = await by(away, holds(b), members), same = await by(away, early.row.kind === 'object' ? early.row.object : vault(), members)
    home.now += 50n
    home.apply(startClosing(vault(), last, b, home.now))
    const closing = readVault(vault())!.closing!, before = home.state
    expect(home.outcome(followHandover(vault(), early, a))).toBe(no(1511))
    // Everything the old committee signed after the announcement holds it as well, the state shown among it
    home.apply(followHandover(vault(), same, a))
    expect(readVault(vault())).toMatchObject({ away: { trust: hash(others), base: closing.state }, closing })
    away.now += 1n
    expect(home.outcome(showState(vault(), await by(away, nothing(1), members), a))).toBe(no(1511))
    home.apply(showState(vault(), await by(away, nothing(1), others), a))
    expect(readVault(vault())!.closing!.state!.throughMs).toBe(away.now)
    // A later state with the announcement takes the place of the one shown; from after closing began, it opens the vault
    home.state = before
    const more = announce(away, 0n, members, third)
    home.apply(followHandover(vault(), await by(away, more, members), a))
    expect(readVault(vault())!.closing).toMatchObject({ sinceMs: closing.sinceMs, state: { throughMs: away.now } })
    home.state = before
    away.now = home.now + 5n
    const alive = await by(away, more, members)
    home.apply(followHandover(vault(), alive, a))
    expect(readVault(vault())).toMatchObject({ away: { trust: hash(third) }, closing: null })
    // Too late, once the time is up
    home.state = before
    home.now += WAIT
    expect(home.outcome(followHandover(vault(), alive, a))).toBe(no(1511))
  })
  it('leaves the way out when it hands over to a committee that never answers', async () => {
    const { home, away, vault, usd, sent, holds, nothing, announce, deposit, kept, bridge, again } = changing()
    await sent()
    const nobody = third, message = announce(away, 0n, members, nobody), late = deposit(40n, c)
    const [x, bobs, missing] = [await by(away, message, members), await by(away, holds(b), members), await by(away, bridge.unminted(late), members)]
    home.apply(followHandover(vault(), x, a))
    // The old committee signs what suits it; that is not shown
    away.now += 50n
    const { base } = readVault(vault())!.away, before = home.state
    expect(home.outcome(startClosing(vault(), await by(away, holds(b), members), b, home.now))).toBe(no(1511))
    // Bob starts with the state of the announcement, and so can Alice, who only has a deposit under way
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
    await change(0n, members, others)
    // A committee that signs a state nobody reached: claims from nowhere, and an exit of them
    away.state.accounts.set(Buffer.from(b).toString('hex') + Buffer.from(bridge.claim.resourceId).toString('hex'), { balance: 10_000n })
    away.state.supply.set(Buffer.from(bridge.claim.resourceId).toString('hex'), { resourceId: bridge.claim.resourceId, totalMinted: 10_000n, totalBurned: 0n, circulating: 10_000n })
    const [most, all] = [await by(away, exit(101n), others), await by(away, exit(100n), others)]
    expect(again(payExit(vault(), most, b))).toBe('account:insufficient')
    home.apply(payExit(vault(), all, b))
    expect(again(payExit(vault(), await by(away, exit(1n), others), b))).toBe('account:insufficient')
  })
  it('lets nobody have an allowance over what it holds, alone or along with something it accepts', async () => {
    const { home, away, vault, usd, sent, exit, announce, holds, kept } = changing()
    await sent()
    const from = () => ({ object: vault(), redeemer: UNIT, signers: [b] }), terms = { to: b, resourceIds: [usd.resourceId] }
    const grants = () => [allow({ ...terms, from: from() }), empower({ from: from(), to: b, scope: 'any' })]
    const leaving = await by(away, exit(10n, b), members), handover = await by(away, announce(away, 0n, members, others), members)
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
    const { home, away, bridge, peer, receive, deposit, announce, usd } = changing(), first = deposit(10n), message = announce(home, 0n, members, others)
    const [proven, told, early] = [await by(home, first, members), await by(home, message, members), await by(home, deposit(20n), members)]
    away.apply(receive(proven, b))
    away.apply(followHandover(peer(), told, b))
    expect(readPeer(peer())).toEqual({ logId: TEST_LEDGER.logId, domainIdHash: sha256(utf8(TEST_LEDGER.domainId)), trust: hash(others), era: 1n, base: { root: told.attestation.domainStateRoot, throughMs: home.now } })
    home.now += 10n
    const later = deposit(30n), outcomes = (xs: LedgerImport[]) => xs.map(y => away.outcome({ ...receive(y, b), commandId: ANOTHER }))
    expect(outcomes([early, await by(home, later, members), await by(home, later, others), await by(home, first, others)])).toEqual([no(1506), no(1506), 'accepted', 'import:already_used'])
    expect(away.outcome(followHandover(peer(), await by(home, announce(home, 1n, members, third), members), b))).toBe(no(1511))
    // Without the peer as it is now, or by one somebody made, nothing is minted
    const x = await by(home, later, members), fresh = { ownership: bridge.peer.ownership, datum: bridge.peer.datum, redeemer: UNIT }
    expect(away.outcome({ ...receive(x, b), refs: [] })).toBe(no(1506))
    expect(away.outcome(bridge.receive(bridge.peer, x, b))).toBe('object:not_found')
    expect(away.outcome({ signers: [b], outputs: [fresh] })).toBe(no(1503))
    const [thing] = away.apply({ signers: [b], outputs: [{ ownership: owned(bob) }] })
    expect(away.outcome({ signers: [b], inputs: [{ object: thing! }], outputs: [{ ...fresh, successorOf: thing! }] })).toBe(no(1503))
    expect(away.outcome({ signers: [c], inputs: [{ object: peer(), redeemer: UNIT }] })).toBe(no(1511))
    expect(home.balance(alice, usd)).toBe(940n)
  })
  it('is explained before it is signed', async () => {
    const { away, vault, announce, peer } = changing(), x = await by(away, announce(away, 0n, members, others), members), object = vault()
    const said = reviewIntent(buildIntent(AWAY, announceHandover({ era: 0n, from: trust, to: hash(others) }, c)), c, () => null)
    expect(said).toMatchObject({ concerns: [], gives: [], locks: [{ rules: { module: 'message', terms: { kind: 'handover', era: 0n } } }] })
    expect(reviewIntent(buildIntent(TEST_LEDGER, followHandover(object, x, b)), b, () => object)).toMatchObject({ gives: [], receives: [], concerns: [],
      locks: [{ rules: { module: 'vault', terms: { away: { trust: hash(others) } } } }] })
    expect(readPeer(peer())).toMatchObject({ trust, era: 0n, base: null })
  })
})
