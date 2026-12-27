import {
  admitCommit, assetPrincipal, compareBytes, contentRef, equalBytes, FINDING, Finding, fromHex, lawsId, ledgerConfig, onceId, rulesHash, sha256, shownSize, statementDigest, statementType, toCbor, Transaction, thingId, toHex, TransitionIntent, txId, utf8, codec,
  type AdmissionPolicy, type Freeze, type IntentBody, type RowTerms, type SignedStatement,
} from '@chronolog-ledger/core'
import { rulesOf } from '@chronolog-ledger/ledger-program/world'
import { admitLawModule, commitLawCheck, convictLawModule, signLawClaim, signLawRefutation, signStatement, type Asking, type Signer, type Taking } from '@chronolog-ledger/kit'
import {
  alice, answer, bob, by, bySort, bytesOf, carol, coin, dave, destroy, destroyUnit, encode, fixed, give, has, LEDGER, make, makeUnit, obedient, random, Scenario, shownRows, SIGNERS, tell, times, unit, unitId, YES,
  type Draft, type Holding, type Plan, type Random, type Start, type StepOptions,
} from './ledger-fixtures.js'

/**
 * What the kernel decides, one reason at a time: each refusal beside a transition that differs from it in one thing and is accepted. Rows and their
 * terms are in `row-scenarios.ts`. What the programs of `crates/contracts` answer is theirs, and tested where they are; here a thing answers what a
 * scenario tells it to (`tell`).
 */
export const U64_MAX = 2n ** 64n - 1n
const MOST = 2n ** 128n - 1n, MINUTE = 60_000n
const NOTE = statementType('chronolog-ledger/conformance/note/v1')
/** Things that are there from the start: one with money, one with nothing. */
export const CHEST = fixed(41), SHELF = fixed(42)
const [NAME, OTHER] = [utf8('name'), utf8('other')]
/** A module that can do nothing, and so answers nothing. */
export const EMPTY_MODULE = Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0)

/**
 * Alice issues usd, art and something of which there may be 50. She has 100 usd and two pieces of art, Carol 20 usd, Bob 7 gold, of which there will
 * never be more. The chest has 9 usd and 4 gold, and issues points.
 */
export function world() {
  const usd = coin(alice, 'usd'), art = coin(alice, 'art', { kind: 'non-fungible' }), capped = coin(alice, 'capped', { supply: 50n }), gold = coin(bob, 'gold', { supply: 'fixed' }), points = coin(CHEST, 'points')
  const genesis = { programs: [obedient.bytes], assets: [usd, art, capped, gold, points], things: [{ thing: CHEST, program: obedient.id, state: [[NAME, encode('chest')]] }, { thing: SHELF, program: obedient.id }],
    accounts: [has(alice, usd, 100n), has(carol, usd, 20n), has(bob, gold, 7n), has(CHEST, usd, 9n), has(CHEST, gold, 4n), ...[1, 2].map(n => ({ ...has(alice, art, 1n), unit: unitId(n) }))] } satisfies Start
  return { usd, art, capped, gold, points, genesis }
}
type World = ReturnType<typeof world>
/** Alice pays Bob from the 100 she has. */
const pay = (w: World, ...amounts: bigint[]): Plan => ({ takes: amounts.map(n => give(alice, w.usd, n, bob)) })
/** Alice signs, and that is all. */
export const nothing: Plan = by(alice)
const some = (n: number) => times(n, i => sha256(utf8('some ' + i))).sort(bySort)
const statement = (payload: unknown, signers: readonly Signer[], more: Partial<typeof LEDGER> = {}) => signStatement({ ...LEDGER, ...more }, NOTE, codec.value, toCbor(payload), signers)
const once = (n: number, until: number | null = null) => ({ id: onceId(until, new Uint8Array(28).fill(n)) })
const flip = (x: Uint8Array) => Uint8Array.from(x, (v, i) => i === 5 ? v ^ 1 : v)

/** Stages 0 and 1: decoding, and the intent's shape and bounds. */
export function syntax(): Scenario[] {
  const w = world(), s = new Scenario('syntax', w.genesis), good = pay(w, 100n), asking: Plan = { asks: [tell(CHEST)], ...by(alice) }
  const bad = (name: string, code: string, edit: (b: Draft) => void, plan: Plan = good) => s.run(name, plan, code, { edit })
  const raw = s.branch('bytes')
  raw.run('a whole transition out of its window', { ...good, validUntilMs: 1n }, 'bounds:over@1')
  const whole = raw.steps[0]!.intent, unread = 'codec:invalid_cbor@0'
  raw.add('cut short', whole.slice(0, -1), unread)
  raw.add('with a byte more', Uint8Array.from([...whole, 0]), unread)
  raw.add('empty', new Uint8Array(), unread)
  raw.add('another value', encode({ body: 1n }), unread)
  raw.run('a statement that is none', good, unread, { statements: [encode([])] })

  bad('another log', 'intent:wrong_domain@1', b => { b.logId = fixed(2) })
  bad('another domain', 'intent:wrong_domain@1', b => { b.domainId = 'other' })
  // Good under these rules alone, or also under later ones
  const these = rulesHash(rulesOf(LEDGER, ledgerConfig({ checkable: null, ...s.binding })))
  s.run('signed for just these rules', { ...nothing, rules: these })
  s.run('signed for other rules alone', { ...good, rules: fixed(3) }, 'intent:other_rules@1')
  s.run('signed for these rules, under others', { ...good, rules: these }, 'intent:other_rules@1', { binding: { maxFuel: s.binding.maxFuel - 1n } })
  s.run('before its window', { ...good, validFromMs: s.now + 1n }, 'bounds:not_yet@1')
  s.run('after its window', { ...good, validUntilMs: s.now - 1n }, 'bounds:over@1')

  const over = 'bounds:exceeded@1', shape = 'intent:malformed_inputs@1'
  bad('17 statements', over, b => { b.statements = some(17) })
  bad('9 definitions', over, b => { b.definitions = times(9, i => coin(alice, 'd' + i).definition) })
  bad('5 programs', over, b => { b.programs = times(5, i => Uint8Array.from([...EMPTY_MODULE, i])) })
  s.run('17 signers', good, over, { tamper: i => ({ body: { ...i.body, signers: some(17) }, signatures: times(17, () => i.signatures[0]!) }) })
  bad('more work than the ledger lets one ask for', over, b => { b.asks[0]!.fuel = Number(s.binding.maxFuel) }, asking)
  bad('as much as there are numbers for, twice', over, b => { for (const x of b.asks) x.fuel = 0xffff_ffff }, { ...asking, asks: [tell(CHEST), tell(SHELF)] })

  // What it shows of another log it names, as many bytes as the program is given of it
  const row = shownRows(1, 100), size = shownSize([row])
  s.run('a byte more of another log than it says', { ...good, shown: [row], shows: size - 1 }, 'bounds:shown@1')
  s.run('something of another log, and nothing said of it', { ...good, shown: [shownRows(0, 0)], shows: 0 }, 'bounds:shown@1')
  s.run('as much as it says', { ...nothing, shown: [row], shows: size })
  s.run('less than it says', { ...nothing, shows: size })

  const both = by(alice, bob)
  bad('signers out of order', shape, b => { b.signers.reverse() }, both)
  bad('a signer twice', shape, b => { b.signers = [alice.principalId, alice.principalId] })
  s.run('a signature too many', good, shape, { tamper: i => ({ ...i, signatures: [...i.signatures, ...i.signatures] }) })
  s.run('no signature', good, shape, { tamper: i => ({ ...i, signatures: [] }) })
  bad('a statement twice', shape, b => { b.statements = [fixed(3), fixed(3)] })
  s.run('in its window', { ...good, validFromMs: s.now, validUntilMs: s.now + 10n })
  return [raw, s]
}

/** Stage 2: every signature. */
export function signatures(): Scenario {
  const w = world(), a = new Scenario('signatures', w.genesis), good = pay(w, 100n), both = by(alice, bob), invalid = 'auth:invalid_signature@2'
  a.run('a changed signature', good, invalid, { tamper: i => ({ ...i, signatures: i.signatures.map(x => flip(x!)) }) })
  a.run('the signature of another transition', good, invalid, { tamper: i => ({ ...i, signatures: a.signed(pay(w, 99n)).signatures }) })
  // Who signed the entry has signed what it holds. Everybody else signs the body
  const empty = (i: TransitionIntent) => ({ ...i, signatures: i.signatures.map(() => null) })
  a.run('entered by its signer', nothing, 'accepted', { author: alice.principalId })
  a.run('entered by one of its signers', both, 'accepted', { author: bob.principalId })
  a.run('entered by somebody else', nothing, 'accepted', { author: bob.principalId })
  a.run('entered by its signer and signed once more', good, 'auth:signed_twice@2', { author: alice.principalId, tamper: () => a.signed(good) })
  a.run('unsigned, entered by somebody else', good, 'auth:not_signed@2', { author: bob.principalId, tamper: empty })
  a.run('unsigned, entered by nobody known', good, 'auth:not_signed@2', { tamper: empty })
  a.run('entered by one of its signers, unsigned by the other', both, 'auth:not_signed@2', { author: alice.principalId, tamper: empty })
  a.run('a statement of who entered it', { ...nothing, statements: [statement(['yes'], [alice])] }, 'accepted', { author: alice.principalId })

  const st = statement(['yes'], [alice, bob]), mismatch = 'statement:mismatch@2', malformed = 'statement:malformed@2'
  const says = (name: string, code: string, x: SignedStatement) => a.run(name, { ...good, statements: [x] }, code)
  a.run('a statement not carried', { ...good, statements: [st] }, mismatch, { statements: [] })
  a.run('a statement not named', good, mismatch, { statements: [st] })
  a.run('another statement than named', { ...good, statements: [st] }, mismatch, { statements: [statement(['no'], [alice, bob])] })
  says('a statement for another domain', 'statement:wrong_domain@2', statement(['yes'], [alice], { domainId: 'other' }))
  says('a statement for another log', 'statement:wrong_domain@2', statement(['yes'], [alice], { logId: fixed(2) }))
  says('a statement nobody signs', malformed, statement(['yes'], []))
  says('a statement short of a signature', malformed, { ...st, signatures: st.signatures.slice(1) })
  says('a statement of 4,097 bytes', malformed, statement('x'.repeat(4094), [alice]))
  says('a statement that 17 sign', malformed, { core: { ...st.core, signers: some(17) }, signatures: times(17, () => st.signatures[0]!) })
  const turned = { ...st, core: { ...st.core, signers: [...st.core.signers].reverse() } }
  says('a statement with its signers out of order', malformed, turned)
  says('a statement with a changed signature', invalid, { ...st, signatures: st.signatures.map(flip) })

  const found = (signers: Signer[] = []) => signStatement(LEDGER, FINDING, Finding, { kind: 'carried', input: fixed(1) }, signers), proof = encode({ _unit: true })
  const finds = (name: string, code: string, x: SignedStatement, evidence: Uint8Array[]) => a.run(name, { ...good, statements: [x] }, code, { evidence })
  finds('a finding somebody signs', malformed, found([alice]), [proof])
  finds('a finding with nothing to show it', 'finding:mismatch@5', found(), [])
  finds('evidence for nothing', 'finding:mismatch@5', st, [proof])
  finds('a finding that its evidence does not show', 'finding:not_found@5', found(), [proof])
  a.run('two statements', { ...good, statements: [st, statement(['before'], [carol])] })
  return a
}

/** Once and no more, in whose name, and for how long it can be tried (Spec 14 §3). */
export function marks(): Scenario[] {
  const w = world(), s = new Scenario('once', w.genesis), done = 'once:done@1', other = 'once:not_by_its_account@4'
  const first: Plan = { ...pay(w, 10n), once: once(77) }
  s.run('a payment', first)
  s.run('the same again', first, done)
  s.run('another under its id', { ...pay(w, 11n), once: once(77) }, done)
  s.run('with one signer more', { ...first, signers: [bob.principalId], once: { ...once(77), at: alice.principalId } }, done)
  s.run('the same id of another signer', { ...by(bob), once: once(77) })
  s.run('in the name of who does not sign', { ...nothing, once: { at: bob.principalId } }, 'intent:no_say@1')
  s.run('of a thing that is not asked', { ...nothing, once: { at: CHEST } }, 'intent:no_say@1')
  const asked: Plan = { asks: [tell(CHEST, { once: true })], once: { ...once(78), at: CHEST } }
  s.run('of a thing that is asked, and does not take it', { ...asked, asks: [tell(CHEST)] }, other)
  s.run('nor for another one that does', { ...asked, asks: [tell(CHEST), tell(SHELF, { once: true })] }, other)
  s.run('of a thing that takes it, and nobody signs', asked)
  s.run('that again', asked, done)
  s.run('that again by somebody', { ...asked, ...by(alice) }, done)
  s.run('of a signer beside it', { ...asked, ...by(alice), once: { ...once(78), at: alice.principalId } })
  s.run('of a thing that begins here', { ...nothing, asks: [tell(null)] }, 'intent:no_say@1', { edit: b => { b.once.at = thingId(txId(b as IntentBody), 0) } })

  const t = new Scenario('marks', w.genesis), PERIOD = 32 * 24 * 60, ms = (minute: number) => BigInt(minute) * MINUTE
  const one = (until: number, n: number, more: Partial<Plan> = {}): Plan => ({ ...nothing, once: once(n, until), validUntilMs: ms(until), ...more })
  t.now = ms(10)
  t.run('with no end of its own', one(20, 1), 'once:window@1', { edit: b => { b.validUntilMs = null } })
  t.run('with an end after that of its id', one(20, 1), 'once:window@1', { edit: b => { b.validUntilMs = ms(20) + 1n } })
  t.run('with the same end', one(20, 1))
  t.run('that again', one(20, 1), done)
  t.run('that again with an earlier end', one(20, 1, { validUntilMs: ms(19) }), done)
  t.run('the same with a later end is something else', one(21, 1))
  t.run('further ahead than marks are kept', one(PERIOD + 11, 2), 'once:too_far@1')
  t.run('as far ahead as they are, in the next period', one(PERIOD + 10, 2))
  t.run('the first at its last moment', one(20, 1), done, { time: ms(20) })
  t.run('and after it', one(20, 1), 'bounds:over@1', { time: ms(20) + 1n })
  t.now = ms(PERIOD + 9)
  t.run('the second, in its own period', one(PERIOD + 10, 2), done)
  t.run('one more there', one(PERIOD + 10, 3))
  t.run('one of the period after, where the first were', one(2 * PERIOD + 1, 4))
  t.run('that again', one(2 * PERIOD + 1, 4), done)
  t.run('the one before it is still known', one(PERIOD + 10, 3), done)
  t.run('one for good', { ...nothing, once: once(5) })
  t.now = ms(9 * PERIOD)
  t.run('long after', { ...nothing, once: once(5) }, done)
  t.run('and one of that time', one(9 * PERIOD + 5, 1))
  t.run('that again', one(9 * PERIOD + 5, 1), done)
  return [s, t]
}

/** What a transition adds: assets and programs. */
export function definitions(): Scenario[] {
  const w = world(), s = new Scenario('definitions', w.genesis), euro = coin(bob, 'euro'), invalid = 'resource:invalid_descriptor@3', twice = 'resource:already_defined@3'
  const define = (name: string, code: string, d: IntentBody['definitions'][number], who: Signer = bob) => s.run(name, { ...by(who), definitions: [d] }, code)
  define('units with decimals', invalid, { ...euro.definition, kind: 'non-fungible', displayDecimals: 2 })
  define('of another log', invalid, { ...euro.definition, originLogId: fixed(2) })
  define('of another domain', invalid, { ...euro.definition, originDomainId: 'other' })
  define('not signed by its issuer', 'resource:issuer_unsigned@3', euro.definition, alice)
  define('defined before', twice, w.usd.definition, alice)
  s.run('defined twice', { ...by(bob), definitions: [euro.definition, euro.definition] }, twice)
  s.run('with its first supply', { ...by(bob), definitions: [euro.definition], takes: [make(euro, 5n, bob)] })
  define('defined by the transition before', twice, euro.definition)
  s.run('more of it later', { takes: [make(euro, 5n, carol)] })
  const rare = coin(dave, 'rare', { supply: 'fixed' }), few = coin(dave, 'few', { supply: 3n })
  s.run('more than there may be', { ...by(dave), definitions: [few.definition], takes: [make(few, 4n, dave)] }, 'supply:too_large@5')
  s.run('a fixed one with all there will be', { ...by(dave), definitions: [rare.definition], takes: [make(rare, 5n, dave)] })
  s.run('one more', { takes: [make(rare, 1n, dave)] }, 'supply:fixed@3')
  s.run('of a thing that is not asked', { ...nothing, definitions: [coin(CHEST, 'shares').definition] }, 'resource:issuer_unsigned@3')
  s.run('of a thing that is asked', { ...nothing, asks: [tell(CHEST)], definitions: [coin(CHEST, 'shares').definition] })

  const small = EMPTY_MODULE, closed = new Scenario('closed to programs', w.genesis)
  closed.run('a program', { ...nothing, programs: [small] }, 'program:closed@3')
  const open = new Scenario('open to programs', { ...w.genesis, programs: [], things: [] }, { programs: 'open' })
  open.run('no program', { ...nothing, programs: [encode('x')] }, 'program:invalid@3')
  open.run('one of 256 KiB and a byte', { ...nothing, programs: [Uint8Array.from([...small, ...new Uint8Array((256 << 10) - 7)])] }, 'program:invalid@3')
  open.run('one of 256 KiB', { ...nothing, programs: [Uint8Array.from([...small, ...new Uint8Array((256 << 10) - 8)])] })
  open.run('a thing of a program the ledger lacks', { ...nothing, asks: [tell(null)] }, 'ask:unknown_program@4')
  open.run('one that can do nothing, asked', { ...nothing, asks: [{ thing: null, program: contentRef(small), input: small }], programs: [small] }, 'ask:no_answer@4')
  const [thing] = open.run('a program and a thing that has it', { ...nothing, asks: [tell(null)], programs: [obedient.bytes] }).things
  open.run('the program once more', { ...nothing, programs: [obedient.bytes] })
  open.run('and the thing asked', { asks: [tell(thing!)] })
  return [s, closed, open]
}

/** Making and destroying. */
export function supplies(): Scenario[] {
  const w = world(), s = new Scenario('supplies', w.genesis), little = 'row:too_little@5', kind = 'supply:wrong_kind@3', large = 'supply:too_large@5'
  const takes = (...takes: Taking[]): Plan => ({ takes })
  s.run('over the cap', takes(make(w.capped, 51n, alice)), large)
  s.run('over it in two parts', takes(make(w.capped, 50n, alice), make(w.capped, 1n, bob)), large)
  s.run('at the cap', takes(make(w.capped, 50n, alice)))
  s.run('and one', takes(make(w.capped, 1n, alice)), large)
  s.run('ten destroyed, which makes room', takes(destroy(alice, w.capped, 10n)))
  s.run('and ten made', takes(make(w.capped, 10n, bob)))
  s.run('an amount of what has units', takes(make(w.art, 2n, alice)), kind)
  s.run('a unit of what has amounts', takes(makeUnit(w.usd, 1, alice)), kind)
  s.run('destroyed as an amount, and has units', takes(give(alice, unit(w.art, 1), 1n, { supply: w.art.resourceId })), kind)
  s.run('destroyed as something else', takes(give(alice, w.usd, 1n, { supply: w.gold.resourceId })), 'supply:wrong_asset@3')
  s.run('a unit destroyed as another', takes(give(alice, unit(w.art, 1), 1n, { supply: w.art.resourceId, unit: unitId(2) })), 'supply:wrong_asset@3')
  s.run('made of what nobody defined', takes(make({ resourceId: fixed(9), issuer: alice.principalId }, 1n, alice)), 'supply:unknown_resource@3')
  s.run('destroyed of what nobody defined', takes(give(alice, w.usd, 1n, { supply: fixed(9) })), 'supply:unknown_resource@3')
  s.run('made of a fixed supply', takes(make(w.gold, 1n, bob)), 'supply:fixed@3')
  s.run('destroyed of one', takes(destroy(bob, w.gold, 1n)))
  s.run('made by somebody else than its issuer', takes(make({ ...w.usd, issuer: bob.principalId }, 1n, bob)), 'supply:not_allowed@3')
  s.run('made on the word of who has none', { ...nothing, takes: [make(w.usd, 1n, alice)] }, 'supply:not_allowed@3', { edit: b => { b.takes[0]!.by = alice.principalId } })
  s.run('made of what a thing issues, by who signs', takes(make({ ...w.points, issuer: alice.principalId }, 1n, alice)), 'supply:not_allowed@3')
  s.run('a unit that exists', takes(makeUnit(w.art, 1, alice)), little)
  s.run('a unit twice', takes(makeUnit(w.art, 3, alice), makeUnit(w.art, 3, bob)), little)
  s.run('two of a unit', takes({ ...makeUnit(w.art, 3, alice), amount: 2n }), little)
  s.run('a new unit', takes(makeUnit(w.art, 3, alice)))
  s.run('a unit given away', takes(give(alice, unit(w.art, 2), 1n, bob)))
  s.run('and once more', takes(give(alice, unit(w.art, 2), 1n, carol)), little)
  s.run('a unit that is another\'s, destroyed', takes(destroyUnit(alice, w.art, 2)), little)
  s.run('destroyed', takes(destroyUnit(alice, w.art, 3)))
  s.run('a unit that was destroyed', takes(makeUnit(w.art, 3, alice)), little)
  s.run('more destroyed than she has', takes(destroy(alice, w.usd, 101n)), little)
  s.run('what is another\'s, destroyed', { ...nothing, takes: [destroy(carol, w.usd, 1n)], once: { at: alice.principalId } }, 'intent:no_say@1', { edit: b => { b.signers = [alice.principalId] } })
  s.run('destroyed and made at once', takes(destroy(alice, w.usd, 40n), make(w.usd, 10n, bob)))
  s.run('what is made, spent before it is there', takes(make(w.usd, 10n, alice), give(alice, w.usd, 61n, bob)), little)

  const all = new Scenario('as much as there can be', { assets: [w.usd], accounts: [has(alice, w.usd, 100n)] }), print = (n: bigint, who = alice) => takes(make(w.usd, n, who))
  all.run('one more than any number', print(MOST + 1n), 'row:malformed@1')
  all.run('one too many with what there is', print(MOST - 99n), little)
  all.run('all there can be', print(MOST - 100n))
  all.run('and one', print(1n, bob), little)
  all.run('half of it destroyed', takes(destroy(alice, w.usd, 1n << 127n)))
  all.run('and made again', print(1n << 127n, bob))
  all.run('and one more', print(1n, bob), little)
  return [s, all]
}

/** Accounts: who pays out of one, and what is left. */
export function accounts(): Scenario {
  const w = world(), s = new Scenario('accounts', w.genesis), unsigned = 'intent:no_say@1', little = 'row:too_little@5'
  const send = (n: bigint, from = alice, who = bob): Plan => ({ takes: [give(from, w.usd, n, who)] }), signedBy = (who: Signer) => ({ edit: (b: Draft) => { b.signers = [who.principalId] } })
  s.run('that nobody signs', { ...send(10n), once: { at: bob.principalId } }, unsigned, signedBy(bob))
  s.run('on the word of who signs, from another\'s', { takes: [give(alice, w.usd, 10n, bob, { by: bob.principalId })] }, unsigned)
  s.run('one of two owners signs', { takes: [give(alice, w.usd, 9n, bob), give(carol, w.usd, 1n, bob)] }, unsigned, signedBy(alice))
  s.run('what nobody defined', { takes: [give(alice, { resourceId: fixed(9) }, 10n, bob)] }, little)
  s.run('a collection as an amount', { takes: [give(alice, w.art, 1n, bob)] }, little)
  s.run('more than there is', send(101n), little)
  s.run('more than there is, in two parts', { takes: [give(alice, w.usd, 60n, bob), give(alice, w.usd, 41n, carol)] }, little)
  s.run('from an account that never was', send(1n, dave), little)
  s.run('spending what it pays in', { takes: [give(carol, w.usd, 20n, alice), give(alice, w.usd, 110n, bob)] }, little)
  s.run('and in the other order', { takes: [give(alice, w.usd, 110n, bob), give(carol, w.usd, 20n, alice)] }, little)
  s.run('a payment', send(30n))
  s.run('two payments to one account', { takes: [give(alice, w.usd, 4n, bob), give(alice, w.usd, 6n, bob)] })
  s.run('out and back in', { takes: [give(alice, w.usd, 60n, alice)] })
  s.run('all of it, and no row left', send(60n))
  s.run('one more', send(1n), little)
  s.run('two owners trade', { takes: [give(bob, w.gold, 7n, carol), give(carol, w.usd, 20n, bob)] })
  s.run('a piece of art for money', { takes: [give(alice, unit(w.art, 1), 1n, bob), give(bob, w.usd, 25n, alice)] })
  s.run('made into an account', { takes: [make(w.usd, 5n, carol)] })
  s.run('destroyed from one', { takes: [destroy(alice, w.usd, 25n)] })
  s.run('to a thing', { takes: [give(carol, w.usd, 5n, CHEST)] })
  return s
}

const free = (of: { resourceId: Uint8Array }, more: Partial<RowTerms> = {}): RowTerms => ({ by: null, of: of.resourceId, least: 0n, per: null, only: null, from: 0n, until: { kind: 'days', number: 30n }, bound: false, ...more })
/** Things: what an entry may ask of them, and that whatever they answer they give away their own and nothing else (Spec 04). */
export function things(): Scenario[] {
  const w = world(), s = new Scenario('things', w.genesis), shape = 'ask:malformed@1', beyond = 'ask:beyond@4', none = 'ask:no_answer@4', chest = tell(CHEST)
  const bad = (name: string, code: string, edit: (b: Draft) => void, a: Asking = chest) => s.run(name, { asks: [a] }, code, { edit })
  const state = (at: number, value: Uint8Array | null) => ({ at, value }), reads = [NAME, OTHER]
  bad('asked twice', shape, b => { b.asks.push(b.asks[0]!) })
  bad('17 of them', 'bounds:exceeded@1', b => { for (let i = 0; i < 16; i++) b.asks.push({ ...b.asks[0]!, thing: fixed(60 + i) }) })
  bad('told 16 KiB and a byte', shape, b => { b.asks[0]!.input = new Uint8Array((16 << 10) + 1) })
  bad('a row under no key', shape, b => { b.asks[0]!.reads = [{ at: null, key: new Uint8Array() }] })
  bad('a key of 65 bytes', shape, b => { b.asks[0]!.reads = [{ at: null, key: new Uint8Array(65) }] })
  bad('a row twice', shape, b => { b.asks[0]!.reads = times(2, () => ({ at: null, key: NAME })) })
  bad('its own row as somebody else\'s', shape, b => { b.asks[0]!.reads = [{ at: CHEST, key: NAME }] })
  bad('17 rows', shape, b => { b.asks[0]!.reads = times(17, i => ({ at: null, key: Uint8Array.of(i) })) })
  bad('17 that it may pay', shape, b => { b.asks[0]!.pays = times(17, i => ({ of: w.usd.resourceId, to: fixed(i) })) })
  bad('17 rows to lay', shape, b => { b.asks[0]!.lays = 17 })
  s.run('65 rows for all of them', { asks: [chest, tell(SHELF), ...times(3, () => tell(null))] }, shape, { edit: b => { b.asks.forEach((a, i) => { a.lays = i === 4 ? 1 : 16 }) } })
  s.run('something that is no thing', { asks: [tell(alice.principalId)] }, 'ask:absent@3')
  s.run('one that has another program', { asks: [{ ...chest, program: fixed(8) }] }, 'ask:other_program@3')
  s.run('a new one of a program that is none here', { ...nothing, asks: [{ ...tell(null), program: fixed(8) }] }, 'ask:unknown_program@4')
  s.run('it says no, with its number', { asks: [tell(CHEST, {}, { input: answer({ no: 1505 }) })] }, 'ask:no(1505)@4')
  s.run('two of them, and the second says no', { asks: [chest, tell(SHELF, {}, { input: answer({ no: 2 }) })] }, 'ask:no(2)@4')
  s.run('it says nothing that is an answer', { asks: [tell(CHEST, {}, { input: encode('yes') })] }, none)
  s.run('it has no time to answer', { asks: [tell(CHEST, {}, { fuel: 1 })] }, none)
  s.run('it says yes to nothing', { asks: [chest] })

  // What it lets go
  const pays = (n: bigint, to: Signer | Uint8Array, more: Partial<Taking> = {}, a: Asking = chest): Plan => ({ takes: [give(a, w.usd, n, to, more)] })
  s.run('more than it has', pays(10n, bob), 'row:too_little@5')
  s.run('to somebody the entry does not name', pays(1n, bob), beyond, { edit: b => { b.asks[0]!.pays[0]!.to = carol.principalId } })
  s.run('in something the entry does not name', pays(1n, bob), beyond, { edit: b => { b.asks[0]!.pays[0]!.of = w.gold.resourceId } })
  s.run('more than maxGives allows', pays(2n, bob), 'ask:exceeded_cap@4', { edit: b => { b.asks[0]!.maxGives = [{ of: w.usd.resourceId, max: 1n }] } })
  const rows = (a: Partial<typeof YES>, more: Partial<Asking> = {}): Plan => ({ asks: [tell(CHEST, {}, { input: answer(a), pays: [{ of: w.usd.resourceId, to: bob.principalId }], ...more })] })
  const own = { owner: CHEST, resourceId: w.usd.resourceId }, gives = (more: object = {}) => ({ row: 0, amount: 1n, to: { kind: 'one' as const, principalId: bob.principalId }, laid: null, ...more })
  s.run('from a row the entry does not name', rows({ takes: [gives({ row: 1 })] }, { rows: [own] }), beyond)
  s.run('what is Alice\'s', rows({ takes: [gives()] }, { rows: [{ ...own, owner: alice.principalId }] }), 'row:not_allowed@5')
  s.run('nothing', rows({ takes: [gives({ amount: 0n })] }, { rows: [own] }), none)
  s.run('to the place of an ask', rows({ takes: [gives({ to: { kind: 'ask', index: 0 } })] }, { rows: [own] }), none)
  s.run('two at once, each its own', { takes: [give(chest, w.usd, 4n, bob), give(chest, w.usd, 2n, SHELF)] })
  s.run('to itself', { takes: [give(chest, w.usd, 1n, CHEST)] })
  s.run('of two things that trade', { takes: [give(tell(SHELF), w.usd, 1n, CHEST), give(chest, w.gold, 1n, SHELF)] })
  s.run('to a thing that begins here', { takes: [give(alice, w.usd, 1n, tell(null))] })
  s.run('of one that begins here, which has nothing yet', { ...nothing, asks: [tell(null, {}, { input: answer({ takes: [gives()] }), rows: [{ ...own, owner: alice.principalId }], pays: [{ of: w.usd.resourceId, to: bob.principalId }] })] }, 'row:not_allowed@5')

  // Rows it lays, and what it must get
  const laid = { terms: free(w.gold), form: null }
  s.run('a row more than it may lay', pays(1n, CHEST, { laid }), beyond, { edit: b => { b.asks[0]!.lays = 0 } })
  s.run('a row whose terms name an ask', rows({ takes: [gives({ laid: { terms: free(w.gold, { by: { kind: 'ask', index: 0 } }), form: null, lanes: null, standing: null } })] }, { rows: [own], lays: 1 }), none)
  const [, row] = s.run('a row it lays, beside one that Alice does', { takes: [give(alice, w.usd, 1n, alice, { laid }), give(chest, w.usd, 1n, CHEST, { laid })] }).rows
  if (!s.lying(row!)) throw new Error('not laid')
  s.run('Bob takes that', { takes: [{ from: { rowId: row!, resourceId: w.usd.resourceId }, amount: 1n, by: bob.principalId, to: bob.principalId }] })
  const wants = (n: bigint, gets: bigint): Plan => ({ takes: [give(bob, w.gold, gets, CHEST)], wants: [{ by: chest, of: w.gold.resourceId, amount: n }] })
  s.run('less than it wants', wants(3n, 2n), 'row:underpaid@5')
  s.run('what it wants', wants(2n, 2n))
  s.run('a want of nothing', rows({ wants: [{ of: w.gold.resourceId, amount: 0n, form: null }] }), none)

  // Its supply
  const point = { supply: w.points.resourceId }, issue = (n: bigint, a: Asking = chest): Plan => ({ takes: [{ from: point, amount: n, by: a, to: bob.principalId }] })
  s.run('points made', issue(5n))
  s.run('points of the chest, made by the shelf', issue(5n, tell(SHELF)), 'supply:not_allowed@4')
  s.run('usd, which Alice issues', { takes: [{ from: { supply: w.usd.resourceId }, amount: 1n, by: chest, to: bob.principalId }] }, 'supply:not_allowed@4')
  s.run('points Bob destroys', { takes: [destroy(bob, w.points, 2n)] })
  s.run('usd destroyed, and its supply not named', { takes: [destroy(chest, w.usd, 1n)] }, beyond)
  s.run('usd destroyed beside some that Alice makes', { takes: [make(w.usd, 1n, alice), destroy(chest, w.usd, 1n)] })
  s.run('usd destroyed as something else', { takes: [make(w.capped, 0n, alice)], asks: [tell(CHEST, {}, { input: answer({ takes: [gives({ to: { kind: 'supply', resourceId: w.usd.resourceId, unit: null } })] }), rows: [{ owner: CHEST, resourceId: w.gold.resourceId }] })] }, 'supply:wrong_asset@4',
    { edit: b => { b.rows = [{ kind: 'balance', owner: CHEST, resourceId: w.gold.resourceId }, { kind: 'supply', resourceId: w.usd.resourceId, unit: null }]; b.takes[0]!.row = 1; b.takes[0]!.amount = 1n; b.takes[0]!.by = assetPrincipal(w.usd.resourceId) } })
  s.run('one row made into a supply', rows({ takes: [gives({ to: { kind: 'supply', resourceId: w.points.resourceId, unit: null } })] }, { rows: [point] }), beyond)

  // Its state
  const writes = (all: ReturnType<typeof state>[], more: Partial<Asking> = {}, yes: Partial<typeof YES> = {}): Plan => ({ asks: [tell(CHEST, { state: all, ...yes }, { reads, ...more })] })
  s.run('a value of nothing', writes([state(0, new Uint8Array())]), none)
  s.run('a value of 4,097 bytes', writes([state(0, new Uint8Array(4097))]), none)
  s.run('the same row twice', writes([state(0, NAME), state(0, null)]), none)
  s.run('rows out of order', writes([state(1, NAME), state(0, null)]), none)
  s.run('a row it did not ask for', writes([state(2, NAME)]), beyond)
  s.run('somebody else\'s row', writes([state(1, NAME)], { reads: [NAME, { at: SHELF, key: NAME }] }), beyond)
  s.run('two rows, one of 4,096 bytes', writes([state(0, null), state(1, new Uint8Array(4096))]))
  if (s.said(CHEST, NAME) || s.said(CHEST, OTHER)?.length !== 4096) throw new Error('not written')
  s.run('a row that is not there, away', writes([state(0, null)]))

  // It begins, changes its program and ends
  const [born] = s.run('one that begins with a state', { ...nothing, asks: [tell(null, { state: [state(0, NAME)] }, { reads: [NAME] })] }).things
  if (!equalBytes(s.said(born!)!, obedient.id) || !equalBytes(s.said(born!, NAME)!, NAME)) throw new Error('not begun')
  s.run('it becomes something that is no program', { asks: [tell(born!, { becomes: fixed(8) })] }, beyond)
  s.run('it becomes a program that the entry does not bring', { asks: [tell(born!, { becomes: obedient.id })] }, beyond)
  s.run('over, and becomes something', { asks: [tell(born!, { over: true, becomes: obedient.id })] }, none)
  s.run('it is over', { asks: [tell(born!, { over: true, state: [state(0, null)] }, { reads: [NAME] })] })
  s.run('and asked again', { asks: [tell(born!)] }, 'ask:absent@3')

  const open = new Scenario('a thing with another program', w.genesis, { programs: 'open' }), next = Uint8Array.from([...obedient.bytes, 0, 2, 1, 120]), program = contentRef(next)
  const changes: Plan = { asks: [tell(CHEST, { becomes: program })], programs: [next] }
  open.run('it changes', changes)
  if (equalBytes(program, obedient.id) || !equalBytes(open.said(CHEST)!, program)) throw new Error('not changed')
  open.run('asked as what it was', { asks: [chest] }, 'ask:other_program@3')
  open.run('asked as what it is', { takes: [give({ ...chest, program }, w.usd, 9n, bob)] })
  return [s, open]
}

/** A statement whose payload is these bytes, written by hand: nothing but the reader looks at what is in it. */
export function encodings(): Scenario {
  const w = world(), s = new Scenario('encodings', w.genesis), refused = 'codec:invalid_cbor@0'
  // A statement as it is written, but that its payload may be anything
  const { id, str, raw, list, record, signature } = codec, Loose = record({ core: record({ logId: id, domainId: str, typeId: id, signers: list(id), payload: raw }), signatures: list(signature) })
  for (const [name, code, hex] of [
    ['a number as a key', refused, 'a10000'], ['bytes as a key', refused, 'a1410000'], ['true as a key', refused, 'a1f500'], ['null as a key', refused, 'a1f600'], ['an array as a key', refused, 'a18000'],
    ['a text and a number as keys, the shorter first', refused, 'a26161001903e800'], ['a key twice', refused, 'a2616100616100'], ['keys in another order', refused, 'a2616200616100'], ['the longer key first', refused, 'a262616100616200'],
    ['a number in more bytes than it needs', refused, '1801'], ['a negative number', refused, '20'], ['a fraction', refused, 'f93c00'], ['a list without its length', refused, '9fff'],
    ['a byte order mark inside a text', 'accepted', '6461efbbbf'],
  ] as const) {
    const { core, signatures } = statement(null, [alice]), payload = fromHex(hex), says = Loose.encode({ core: { ...core, payload }, signatures: code === 'accepted' ? [alice.sign(statementDigest({ ...core, payload }))] : signatures })
    s.run(name, nothing, code, { statements: [says], edit: b => { if (code === 'accepted') b.statements = [statementDigest({ ...core, payload })] } })
  }
  return s
}

/**
 * What a transition counts before it is run (Spec 03 §2.2), each at the least the ledger's limit may be for it and at one
 * less. The prices are written out here, so that a wrong one shows even if every engine has it.
 */
export function counted(): Scenario[] {
  const w = world(), s = new Scenario('work', w.genesis), out: Scenario[] = [], over = 'bounds:exceeded@1'
  /** In instructions, of which a unit of fuel is 10,000. */
  const FUEL = 10_000n, ENTRY = 5_000_000n, BYTE = 1_000n, EVIDENCE = 2_000n, ROW = 1_000_000n, ASK = 150_000_000n, fuel = (n: bigint) => (n + FUEL - 1n) / FUEL
  const at = (name: string, plan: Plan, o: StepOptions, least: (bytes: bigint) => bigint, [under, enough]: readonly [string, string] = [over, 'accepted']) => {
    const b = s.branch(name), probe = s.branch(name)
    probe.run(name, plan, null, o)
    const most = fuel(ENTRY + least(BigInt(bytesOf(probe.steps.at(-1)!))))
    b.run('one less than it counts', plan, under, { ...o, binding: { ...o.binding, maxFuel: most - 1n } })
    b.run('exactly what it counts', plan, enough, { ...o, binding: { ...o.binding, maxFuel: most } })
    out.push(b)
  }
  at('two payments out of one account', pay(w, 60n, 40n), {}, bytes => BYTE * bytes + ROW * (1n + 2n))
  at('two wants and a definition', { ...nothing, takes: [give(bob, w.gold, 5n, alice)], wants: [1n, 2n].map(amount => ({ by: alice.principalId, of: w.gold.resourceId, amount })), definitions: [coin(alice, 'more').definition] }, {},
    bytes => BYTE * bytes + ROW * (1n + 1n + 2n + 1n))
  at('a program', { ...nothing, programs: [EMPTY_MODULE] }, { binding: { programs: 'open' } }, bytes => BYTE * bytes + ASK)
  at('a thing that pays two and lays a row', { takes: [give(tell(CHEST, {}, { fuel: 350, reads: [NAME, OTHER] }), w.usd, 1n, bob), give(tell(CHEST), w.usd, 1n, carol), give(tell(CHEST), w.usd, 1n, CHEST, { laid: { terms: free(w.gold), form: null } })] }, {},
    bytes => 2n * BYTE * bytes + ROW * 1n + ASK + 350n * FUEL + ROW * (2n + 2n + 1n))
  const told = [shownRows(3, 200), shownRows(0, 0)], shown = BigInt(shownSize(told))
  at('rows of another log that nobody is told', { ...nothing, shown: told }, {}, bytes => BYTE * (bytes + shown))
  at('rows of another log for two things', { ...nothing, asks: [tell(CHEST), tell(SHELF)], shown: told }, {}, bytes => 3n * BYTE * (bytes + shown) + 2n * (ASK + 200n * FUEL))
  at('room for rows that never came', { ...nothing, asks: [tell(CHEST)], shows: 70_000 }, {}, bytes => 2n * BYTE * (bytes + 70_000n) + ASK + 200n * FUEL)
  at('no more than its bytes', nothing, {}, bytes => BYTE * bytes, ['bounds:exceeded@0', 'accepted'])
  const finding: SignedStatement = { core: { ...LEDGER, typeId: FINDING, signers: [], payload: Finding.encode({ kind: 'carried', input: fixed(1) }) }, signatures: [] }
  // What costs too much by its bytes alone is not even read
  const shows = (name: string, evidence: Uint8Array, shown: bigint) => at(name, { ...nothing, statements: [finding] }, { evidence: [evidence] },
    bytes => BYTE * bytes + EVIDENCE * BigInt(evidence.length) + shown, [shown ? over : 'bounds:exceeded@0', 'finding:not_found@5'])
  // Whatever a step says of itself: reading that would be work before anything is counted
  const worth = 200_000n * FUEL, small = Transaction.encode({ intent: s.signed(nothing), statements: [] })
  shows('evidence that is nothing', encode(new Uint8Array(1000)), 0n)
  shows('a step shown', encode({ kind: 'step', input: encode({ transaction: small }) }), worth)
  shows('a refusal shown', encode({ kind: 'refused', transaction: small }), worth)
  shows('another kind of evidence that carries one', encode({ kind: 'carried', transaction: small }), 0n)
  shows('a step without its input', encode({ kind: 'step', transaction: small }), worth)
  // What cannot be read counts as an entry of its bytes, and nothing of what they may say
  const broken = s.branch('unreadable'), intent = TransitionIntent.encode(s.signed(nothing)).slice(0, -1)
  broken.add('a byte short', intent, 'codec:invalid_cbor@0')
  const size = fuel(ENTRY + BYTE * BigInt(bytesOf(broken.steps[0]!)))
  broken.add('at the limit', intent, 'codec:invalid_cbor@0', { binding: { maxFuel: size } })
  broken.add('over the limit', intent, 'bounds:exceeded@0', { binding: { maxFuel: size - 1n } })
  return [...out, broken]
}

/** On-log admission by L + 1 checker claims, law-governed asks, and conviction (Spec 17 §5–§6). */
export function admissions(): Scenario[] {
  const w = world()
  const checkers = [alice, bob, carol].sort((a, b) => compareBytes(a.principalId, b.principalId)) as [Signer, Signer, Signer]
  const [c1, c2, c3] = checkers
  const policy: AdmissionPolicy = { liars: 1, checkers: checkers.map(c => c.principalId) }
  // The way out that the laws name: the same program with a section more, so with another id
  const exitBytes = Uint8Array.from([...obedient.bytes, 0, 2, 1, 121]), exit = contentRef(exitBytes), rest = sha256(utf8('conformance-laws-v1'))
  const laws = lawsId(exit, rest), otherLaws = sha256(utf8('conformance-laws-v2'))
  const mod = obedient.id, proof = sha256(utf8('conformance-proof-v1'))
  const m1 = sha256(utf8('marks')), badMarks = sha256(utf8('marks-wrong'))
  const bundle = { laws, module: mod, proof }
  const claim1 = { checker: c1.principalId, marks: m1, statement: signLawClaim(LEDGER, c1, { ...bundle, marks: m1 }) }
  const claim2 = { checker: c2.principalId, marks: m1, statement: signLawClaim(LEDGER, c2, { ...bundle, marks: m1 }) }
  const lazy = { checker: c3.principalId, marks: badMarks, statement: signLawClaim(LEDGER, c3, { ...bundle, marks: badMarks }) }
  const badClaim2 = { checker: c2.principalId, marks: badMarks, statement: signLawClaim(LEDGER, c2, { ...bundle, marks: badMarks }) }

  const disabled = new Scenario('admissions disabled', w.genesis)
  disabled.run('commit when admission is off', commitLawCheck(c1.principalId, { ...bundle, marks: m1 }), 'admit:disabled@3')

  const s = new Scenario('admissions', w.genesis, { admission: policy, programs: 'open' })
  const lawAsk = (thing: Uint8Array | null, askLaws: Uint8Array | null = laws, more: Partial<Asking> = {}) =>
    tell(thing, { state: [{ at: 0, value: encode('kept') }] }, { reads: [NAME], laws: askLaws, ...more })

  // Refusals before admission
  s.run('duplicate target in one intent', {
    ...by(c1),
    admissions: [
      { kind: 'commit', laws, module: mod, checker: c1.principalId, commitment: admitCommit(laws, mod, proof, c1.principalId, m1) },
      { kind: 'commit', laws, module: mod, checker: c1.principalId, commitment: admitCommit(laws, mod, proof, c1.principalId, badMarks) },
    ],
  }, 'admit:malformed@1')
  s.run('commit by somebody not enrolled', commitLawCheck(dave.principalId, { ...bundle, marks: m1 }), 'admit:not_checker@3')
  s.run('commit not signed by its checker', {
    ...by(c2),
    admissions: [{ kind: 'commit', laws, module: mod, checker: c1.principalId, commitment: admitCommit(laws, mod, proof, c1.principalId, m1) }],
  }, 'admit:not_signed@3')
  s.run('ask before admission', { ...by(alice), asks: [lawAsk(null)] }, 'program:not_admitted@3')
  s.run('non-law thing asked with laws', { ...by(alice), asks: [lawAsk(CHEST)] }, 'ask:other_laws@3')
  s.run('admit with too few claims', admitLawModule(bundle, [claim1], { submitter: alice.principalId }), 'admit:too_few_claims@3')
  s.run('convict before admission', convictLawModule({ laws, module: mod }, signLawRefutation(LEDGER, [c1, c2], { ...bundle, reason: 'bad' }), { submitter: alice.principalId }), 'admit:not_admitted@3')

  // Phase 1: commit by c1, check uncommitted & duplicate commit
  s.run('first checker commits', commitLawCheck(c1.principalId, { ...bundle, marks: m1 }))
  s.run('same checker commits twice', commitLawCheck(c1.principalId, { ...bundle, marks: m1 }), 'admit:already_done@3')
  s.run('admit before second checker commits', admitLawModule(bundle, [claim1, claim2], { submitter: alice.principalId }), 'admit:uncommitted@3')
  s.run('second checker commits', commitLawCheck(c2.principalId, { ...bundle, marks: m1 }))
  s.run('admit with mismatched marks', admitLawModule(bundle, [claim1, badClaim2], { submitter: alice.principalId }), 'admit:other_marks@3')
  const both = [claim1, { ...badClaim2, marks: m1 }]
  s.run('admit with a claim that signs other marks', admitLawModule(bundle, both, { submitter: alice.principalId }), 'admit:invalid_claim@3')
  s.run('somebody commits marks of no run', commitLawCheck(c3.principalId, { ...bundle, marks: badMarks }))
  s.run('and lets nothing in with them', admitLawModule(bundle, [claim1, lazy], { submitter: alice.principalId }), 'admit:other_marks@3')

  // Phase 2: admit by L + 1 = 2 claims
  s.run('admit by L + 1 claims', admitLawModule(bundle, [claim1, claim2], { submitter: alice.principalId }))
  s.run('admit again', admitLawModule(bundle, [claim1, claim2], { submitter: alice.principalId }), 'admit:already_done@3')

  // Law-governed thing creation, asking, and wrong-laws refusal
  const [thing] = s.run('start a law-governed thing', { ...by(alice), asks: [lawAsk(null)] }).things
  s.run('ask the law-governed thing', { ...by(alice), asks: [lawAsk(thing!)] })
  s.run('ask it without its laws', { ...by(alice), asks: [lawAsk(thing!, null)] }, 'ask:other_laws@3')
  s.run('ask it under other laws', { ...by(alice), asks: [lawAsk(thing!, otherLaws)] }, 'ask:other_laws@3')

  // Conviction stops the module permanently
  const refutation = signLawRefutation(LEDGER, [c2, c3], { ...bundle, reason: 'proof failed' })
  s.run('convict by L + 1 checkers', convictLawModule({ laws, module: mod }, refutation, { submitter: alice.principalId }))
  s.run('convict twice', convictLawModule({ laws, module: mod }, refutation, { submitter: alice.principalId }), 'admit:already_done@3')
  s.run('ask after conviction', { ...by(alice), asks: [lawAsk(thing!)] }, 'program:convicted@3')

  // Then the way out answers that the laws have named, and nothing else does
  const out = (own: Uint8Array = mod, more: Partial<Asking> = {}, of: Uint8Array = rest) => lawAsk(thing!, laws, { program: exit, instead: { program: own, rest: of }, ...more })
  s.run('the way out before the ledger has it', { ...by(alice), asks: [out()] }, 'ask:unknown_program@4')
  s.run('one that the laws don\'t name', { ...by(alice), asks: [out(mod, { program: mod })] }, 'ask:malformed@1')
  s.run('other laws beside it', { ...by(alice), asks: [out(mod, {}, proof)] }, 'ask:malformed@1')
  s.run('a way out under no laws', { ...by(alice), asks: [out(mod, { laws: null })] }, 'ask:malformed@1')
  s.run('a way out of a new thing', { ...by(alice), asks: [out(mod, { thing: null })] }, 'ask:malformed@1')
  s.run('of a program that the thing hasn\'t', { ...by(alice), asks: [out(exit)] }, 'ask:other_program@3')
  s.run('of a thing without laws', { ...by(alice), asks: [out(mod, { thing: CHEST })] }, 'ask:other_laws@3')
  s.run('the way out as itself', { ...by(alice), asks: [lawAsk(thing!, laws, { program: exit })] }, 'ask:other_program@3')
  s.run('the way out answers', { ...by(alice), asks: [out()], programs: [exitBytes] })
  s.run('and the thing keeps its program', { ...by(alice), asks: [lawAsk(thing!)] }, 'program:convicted@3')
  s.run('it puts in one that was convicted', { ...by(alice), asks: [lawAsk(thing!, laws, { program: exit, instead: { program: mod, rest }, input: answer({ becomes: mod }) })], programs: [obedient.bytes] }, 'program:convicted@4')

  // Before anybody is convicted there is no way out
  const t = new Scenario('no way out of what was not convicted', w.genesis, { admission: policy })
  t.run('first commits', commitLawCheck(c1.principalId, { ...bundle, marks: m1 }))
  t.run('second commits', commitLawCheck(c2.principalId, { ...bundle, marks: m1 }))
  t.run('admitted', admitLawModule(bundle, [claim1, claim2], { submitter: alice.principalId }))
  const [kept] = t.run('begun', { ...by(alice), asks: [lawAsk(null)] }).things
  t.run('the way out', { ...by(alice), asks: [out(mod, { thing: kept! })] }, 'program:not_convicted@3')

  // Going over to other laws (Spec 17 §8): by the thing's own word, to those that the entry names, with a program that was let in under them
  const g = new Scenario('going over to other laws', w.genesis, { admission: policy, programs: 'open' })
  const admit = (under: Uint8Array) => {
    const it = { laws: under, module: mod, proof }
    for (const c of [c1, c2]) g.run('commits', commitLawCheck(c.principalId, { ...it, marks: m1 }))
    g.run('admitted', admitLawModule(it, [c1, c2].map(c => ({ checker: c.principalId, marks: m1, statement: signLawClaim(LEDGER, c, { ...it, marks: m1 }) })), { submitter: alice.principalId }))
  }
  const over = (thing: Uint8Array | null, to: Uint8Array | null, says: Uint8Array | null = to, more: Partial<Asking> = {}, yes: Parameters<typeof answer>[0] = {}) => lawAsk(thing, laws, { nextLaws: to, input: answer({ laws: says, ...yes }), ...more })
  admit(laws)
  const [goes] = g.run('begun', { ...by(alice), asks: [lawAsk(null)] }).things as [Uint8Array]
  g.run('to laws that its program was not let in under', { ...by(alice), asks: [over(goes, otherLaws)] }, 'program:not_admitted@4')
  admit(otherLaws)
  g.run('to some that the entry doesn\'t name', { ...by(alice), asks: [over(goes, null, otherLaws)] }, 'ask:beyond@4')
  g.run('to others than it names', { ...by(alice), asks: [over(goes, otherLaws, rest)] }, 'ask:beyond@4')
  g.run('to those that it has', { ...by(alice), asks: [over(goes, laws)] }, 'ask:malformed@1')
  g.run('as it begins', { ...by(alice), asks: [over(null, otherLaws)] }, 'ask:malformed@1')
  g.run('as it ends', { ...by(alice), asks: [over(goes, otherLaws, otherLaws, {}, { over: true })] }, 'ask:no_answer@4')
  g.run('named, and it says nothing of them', { ...by(alice), asks: [over(goes, otherLaws, null)] })
  g.run('with a program that was not let in', { ...by(alice), asks: [over(goes, otherLaws, otherLaws, {}, { becomes: exit })], programs: [exitBytes] }, 'program:not_admitted@4')
  g.run('it goes over', { ...by(alice), asks: [over(goes, otherLaws)] })
  g.run('and is under the others alone', { ...by(alice), asks: [lawAsk(goes)] }, 'ask:other_laws@3')
  g.run('where it goes on', { ...by(alice), asks: [lawAsk(goes, otherLaws)] })
  g.run('convicted under the first', convictLawModule({ laws, module: mod }, signLawRefutation(LEDGER, [c2, c3], { ...bundle, reason: 'proof failed' }), { submitter: alice.principalId }))
  g.run('which doesn\'t stop it', { ...by(alice), asks: [lawAsk(goes, otherLaws)] })
  g.run('but bars the way back', { ...by(alice), asks: [lawAsk(goes, otherLaws, { nextLaws: laws, input: answer({ laws }) })] }, 'program:convicted@4')
  g.run('one without laws takes some', { ...by(alice), asks: [lawAsk(CHEST, null, { nextLaws: otherLaws, input: answer({ laws: otherLaws }) })] })
  g.run('and has them from then on', { ...by(alice), asks: [lawAsk(CHEST, null)] }, 'ask:other_laws@3')
  return [disabled, s, t, g]
}

/** Who can be frozen in what, by whom, and what still goes on then (Spec 13 §6). */
export function freezes(): Scenario[] {
  const w = world(), note = coin(alice, 'note', { freezer: dave.principalId }), stamp = coin(alice, 'stamp', { kind: 'non-fungible', freezer: CHEST }), why = fixed(77)
  const genesis = { ...w.genesis, assets: [...w.genesis.assets, note, stamp], accounts: [...w.genesis.accounts, has(bob, note, 50n), has(carol, note, 50n), has(CHEST, note, 50n), { ...has(bob, stamp, 1n), unit: unitId(1) }] } satisfies Start
  const f = (owner: Uint8Array, more: Partial<Freeze> = {}): Freeze => ({ owner, resourceId: note.resourceId, unit: null, freeze: true, reason: why, ...more })
  const ofBob = f(bob.principalId), free = { ...ofBob, freeze: false }, frozen = 'asset:frozen@5'
  const s = new Scenario('freezes', genesis)
  s.run('nobody that is frozen released', { ...by(dave), freezes: [free] }, 'freeze:not_frozen@5')
  s.run('by the issuer, who is not the freezer', { ...by(alice), freezes: [ofBob] }, 'freeze:not_allowed@5')
  s.run('of what nobody can freeze', { ...by(alice, dave), freezes: [f(bob.principalId, { resourceId: w.gold.resourceId })] }, 'freeze:not_freezable@5')
  s.run('of what there is not', { ...by(dave), freezes: [f(bob.principalId, { resourceId: fixed(9) })] }, 'supply:unknown_resource@5')
  s.run('a unit of what has none', { ...by(dave), freezes: [f(bob.principalId, { unit: unitId(1) })] }, 'supply:wrong_kind@5')
  s.run('the same one twice', { ...by(dave), freezes: [ofBob, free] }, 'freeze:malformed@1')
  s.run('nine at once', { ...by(dave), freezes: times(9, i => f(fixed(100 + i))) }, 'bounds:exceeded@1')
  // Before it: one row anybody can buy, one bound for a day, one that Carol alone can take until then
  const terms = (more: Partial<RowTerms>): RowTerms => ({ by: null, only: null, of: w.usd.resourceId, per: null, least: 0n, from: 0n, until: { kind: 'day', number: 1000n }, bound: false, ...more }), lay = (more: Partial<RowTerms>) => ({ laid: { terms: terms(more), form: null } })
  const [open, bound] = s.run('rows laid while nobody is frozen', { takes: [give(bob, note, 5n, bob, lay({})), give(bob, note, 6n, bob, lay({ by: { kind: 'one', principalId: carol.principalId }, bound: true, until: { kind: 'day', number: 2n } }))] }).rows as [Uint8Array, Uint8Array]
  const from = (rowId: Uint8Array, amount: bigint, who: Signer, to: Signer, owner = bob): Taking => ({ from: { rowId, resourceId: note.resourceId, owner: owner.principalId }, amount, to: to.principalId, by: who.principalId })
  s.run('a row whose holder is not named', { takes: [from(open, 1n, carol, carol)] }, 'freeze:holder_not_named@5', { edit: b => { b.holders = [] } })
  s.run('a row that is said to be of another', { takes: [from(open, 1n, carol, carol, dave)] }, 'freeze:holder_not_named@5')
  s.run('a holder named twice', { takes: [from(open, 1n, carol, carol)] }, 'freeze:malformed@1', { edit: b => { b.holders.push(b.holders[0]!) } })
  s.run('a holder of what nobody can freeze', nothing, 'freeze:malformed@1', { edit: b => { b.holders = [{ owner: bob.principalId, resourceId: w.usd.resourceId }] } })
  s.run('taken from a row, with its holder named', { takes: [from(open, 1n, carol, carol)] })
  s.run('frozen in the entry in which they pay', { takes: [give(bob, note, 1n, carol)], freezes: [ofBob], ...by(dave) })

  s.run('a payment by who is frozen', { takes: [give(bob, note, 1n, carol)] }, frozen)
  s.run('and in the entry that releases them', { takes: [give(bob, note, 1n, carol)], freezes: [free], ...by(dave) }, frozen)
  s.run('a row laid by who is frozen', { takes: [give(bob, note, 1n, bob, lay({}))] }, frozen)
  s.run('destroyed by who is frozen', { takes: [destroy(bob, note, 1n)] }, frozen)
  s.run('one of two holders is frozen', { takes: [give(carol, note, 1n, alice), give(bob, note, 1n, alice)] }, frozen)
  s.run('taken from their open row', { takes: [from(open, 1n, carol, carol)] }, frozen)
  s.run('their open row, back to them', { takes: [from(open, 1n, bob, bob)] })
  s.run('from their account to themselves', { takes: [give(bob, note, 2n, bob)] })
  s.run('what they had bound before', { takes: [from(bound, 2n, carol, carol)] })
  s.run('what they are paid', { takes: [give(carol, note, 3n, bob)] })
  s.run('what is made for them', { takes: [make(note, 3n, bob)] })
  s.run('another asset of theirs', { takes: [give(bob, w.gold, 1n, carol)] })
  s.run('frozen again, for another reason', { ...by(dave), freezes: [{ ...ofBob, reason: fixed(78) }] })
  s.run('released by themselves', { ...by(bob), freezes: [free] }, 'freeze:not_allowed@5')
  s.branch('two days on').on(3).run('what was bound is theirs again, and frozen', { takes: [from(bound, 1n, bob, carol)] }, frozen)
  s.run('released', { ...by(dave), freezes: [free] })
  s.run('and pays again', { takes: [give(bob, note, 1n, carol)] })

  const t = s.branch('by a thing'), chest = (once: boolean) => ({ asks: [tell(CHEST, { once })] }), one = f(bob.principalId, { resourceId: stamp.resourceId, unit: unitId(1) })
  t.run('a thing that only says yes', { ...nothing, ...chest(false), freezes: [one] }, 'freeze:not_allowed@5')
  t.run('one unit, by a thing that decides about all of it', { ...nothing, ...chest(true), freezes: [one] })
  t.run('the unit is paid on', { takes: [give(bob, unit(stamp, 1), 1n, carol)] }, frozen)
  t.run('the unit is destroyed', { takes: [destroyUnit(bob, stamp, 1)] }, frozen)
  t.run('another unit', { takes: [makeUnit(stamp, 2, bob)] })
  t.run('which can go', { takes: [give(bob, unit(stamp, 2), 1n, carol)] })
  t.run('a thing is frozen', { ...by(dave), freezes: [f(CHEST)] })
  t.run('and pays', { ...nothing, takes: [give(tell(CHEST), note, 1n, carol)] }, frozen)
  t.run('defined with its freezer, who freezes at once', { ...by(carol, dave), definitions: [coin(carol, 'late', { freezer: dave.principalId }).definition], freezes: [f(bob.principalId, { resourceId: coin(carol, 'late', { freezer: dave.principalId }).resourceId })] })
  return [s, t]
}

/** Every scenario with an expected outcome for each step. */
export const vectors = (): Scenario[] => [...syntax(), signatures(), ...marks(), ...definitions(), ...supplies(), accounts(), ...things(), encodings(), ...counted(), ...admissions(), ...freezes()]

// ---- Generated transitions --------------------------------------------------------------------

/** A ledger and `length` transitions on it that mostly make sense, each changed a little now and then. */
export function generated(seed: number, length: number): Scenario {
  const r = random(seed), known = world(), note = coin(alice, 'note', { freezer: alice.principalId }), w = { ...known, note, genesis: { ...known.genesis, assets: [...known.genesis.assets, note] } }, entering = random(seed + 0x20000)
  const s = new Scenario('generated ' + seed, { ...w.genesis, accounts: [...w.genesis.accounts.map(a => ({ ...a, amount: 'unit' in a ? 1n : a.amount * 5n })), ...[carol, dave].map(who => has(who, w.gold, 30n)), ...[bob, carol, dave, CHEST].map(who => has(who, note, 40n))] }, { programs: r.chance(0.5) ? 'open' : 'genesis' })
  const things: Uint8Array[] = [CHEST, SHELF], minted = { unit: 10 }, past: Plan[] = []
  for (let i = 0; i < length; i++) {
    // What a thing that is over still had is nobody's
    const live = things.filter(t => s.said(t))
    const plan = past.length && r.chance(0.04) ? r.pick(past) : generatedPlan(r, w, live, s.accounts().filter(x => [...live, ...SIGNERS.map(p => p.principalId)].some(id => equalBytes(id, x.owner))), minted), edit = r.chance(0.12) ? change(r) : undefined
    s.now += BigInt(r.below(300))
    const signs = s.body(plan).signers
    // Mostly somebody who signs it enters it, and now and then a signature is there that should not be, or none where one should
    const author = entering.chance(0.2) ? undefined : (entering.chance(0.9) && SIGNERS.find(x => signs.some(id => equalBytes(id, x.principalId))) || entering.pick(SIGNERS)).principalId
    const slip = entering.chance(0.05) ? entering.pick([(x: Uint8Array | null) => x && null, (x: Uint8Array | null) => x ?? new Uint8Array(3309)]) : undefined
    const done = s.run('step', plan, null, { ...(edit ? { edit } : {}), ...(author ? { author } : {}), ...(slip ? { tamper: (i: TransitionIntent) => ({ ...i, signatures: i.signatures.map(slip) }) } : {}) })
    if (s.last?.code !== 'accepted') continue
    if (!edit) past.push(plan)
    things.push(...done.things)
  }
  return s
}
function generatedPlan(r: Random, w: World & { readonly note: ReturnType<typeof coin> }, things: readonly Uint8Array[], held: readonly Holding[], minted: { unit: number }): Plan {
  // The question for each thing is made once, with all that this plan wants of it
  const asked = new Map<string, Asking>(), thing = (id: Uint8Array) => things.find(t => equalBytes(t, id))
  const ask = (id: Uint8Array): Asking => {
    const known = asked.get(toHex(id))
    if (known) return known
    const says = !r.chance(0.3) ? {} : { state: [{ at: 0, value: r.chance(0.7) ? encode(r.below(5)) : null }], ...(r.chance(0.1) ? { over: true } : {}) }, no = r.chance(0.04)
    const a = tell(id, says, { reads: [NAME], fuel: r.chance(0.03) ? 1 : 200, ...(no ? { input: () => answer({ no: 7 }) } : {}) })
    asked.set(toHex(id), a)
    return a
  }
  const party = (id: Uint8Array) => thing(id) ? ask(id) : { principalId: id }, somebody = () => r.chance(0.25) && things.length ? r.pick(things) : r.pick(SIGNERS).principalId
  // Mostly within what an account holds, and one more now and then
  const takes = (r.chance(0.8) ? r.some(held, 3) : []).flatMap((x): Taking[] => {
    const all = r.chance(0.06) ? x.amount + 1n : 1n + BigInt(r.below(Number(x.amount))), collection = [1, 2, ...times(minted.unit, i => i)].find(n => equalBytes(unit(w.art, n).resourceId, x.resourceId))
    return (all > 1n && r.chance(0.4) ? [all / 2n, all - all / 2n] : [all]).map(amount => {
      const burns = r.chance(0.12) && !thing(x.owner), back = collection === undefined ? { supply: x.resourceId } : { supply: w.art.resourceId, unit: unitId(r.chance(0.95) ? collection : 1) }
      return give(party(x.owner), x, amount, burns ? back : somebody())
    })
  })
  if (r.chance(0.35)) {
    const of = r.pick([w.usd, w.usd, w.art, w.capped, w.points, w.gold])
    if (of === w.points) { if (thing(CHEST)) takes.push({ ...make(of, BigInt(1 + r.below(30)), somebody()), by: ask(CHEST) }) }
    else takes.push(of === w.art ? makeUnit(of, r.chance(0.9) ? minted.unit++ : 1, somebody()) : make(of, BigInt(1 + r.below(30)), somebody()))
  }
  const asks = things.length && r.chance(0.3) ? [ask(r.pick(things))] : [], definitions = r.chance(0.05) ? [coin(alice, 'made ' + r.below(4)).definition] : []
  if (r.chance(0.12)) {
    const begins = tell(null, { state: [{ at: 0, value: encode('new') }] }, { reads: [NAME] })
    asks.push(begins)
    const from = held.find(x => !thing(x.owner))
    if (from && r.chance(0.7)) takes.push(give({ principalId: from.owner }, from, 1n, begins))
  }
  const wants = r.chance(0.15) ? [{ by: r.pick(SIGNERS).principalId, of: r.pick([w.usd, w.gold]).resourceId, amount: BigInt(1 + r.below(20)) }] : []
  const freezes = r.chance(0.12) ? [{ owner: somebody(), resourceId: r.chance(0.95) ? w.note.resourceId : w.gold.resourceId, unit: null, freeze: r.chance(0.6), reason: fixed(77) }] : []
  return { takes, wants, asks, definitions, freezes, programs: r.chance(0.05) ? [r.chance(0.8) ? EMPTY_MODULE : encode('x')] : [],
    // Somebody signs in any case, so that there is an account to keep the mark
    signers: [...(definitions.length || freezes.length && r.chance(0.9) || r.chance(0.3) || !takes.length ? [alice.principalId] : []), ...(r.chance(0.1) ? [r.pick(SIGNERS).principalId] : []), r.pick(SIGNERS).principalId], ...(r.chance(0.2) ? { once: once(200 + r.below(20)) } : {}) }
}
/** One change to a body that a wallet would not make. */
const change = (r: Random): ((b: Draft) => void) => r.pick<(b: Draft) => void>([
  b => { const t = b.takes[0]; if (t) t.amount += 1n },
  b => { b.takes.pop() },
  b => { for (const t of b.takes) t.amount = 0n },
  b => { b.takes.reverse() },
  b => { b.rows.reverse() },
  b => { b.rows.push(...b.rows.slice(0, 1)) },
  b => { for (const t of b.takes) t.by = r.pick(SIGNERS).principalId },
  b => { for (const t of b.takes) t.to = { kind: 'ask', index: r.below(3) } },
  b => { b.asks.pop() },
  b => { b.asks.reverse() },
  b => { for (const a of b.asks) a.pays.pop() },
  b => { for (const a of b.asks) a.reads = [] },
  b => { for (const a of b.asks) a.program = fixed(9) },
  b => { for (const a of b.asks) a.thing = r.pick([null, CHEST, r.pick(SIGNERS).principalId]) },
  b => { for (const a of b.asks) a.fuel = r.below(50) },
  b => { b.wants.push({ to: r.pick(SIGNERS).principalId, of: fixed(9), amount: 1n, form: null }) },
  b => { b.once.at = r.pick([CHEST, r.pick(SIGNERS).principalId]) },
  b => { b.definitions = [] },
  b => { b.freezes.push(...b.freezes) },
  b => { b.holders.push({ owner: r.pick(SIGNERS).principalId, resourceId: r.pick([fixed(9), fixed(8)]) }) },
  b => { b.validUntilMs = BigInt(r.below(4000)) },
])
