import {
  assetPrincipal, BookInput, codec, compareBytes, EMPTY_OWN_BYTES, equalBytes, fromHex, onceId, Own, ownOf, Payload, rulesHash, sha256, shownSize, statementDigest, statementType, toCbor, toHex, txId, utf8,
  type Definition, type Freeze, type Give, type SignedStatement, type Word,
} from '@chronolog-ledger/core'
import { rulesOf } from '@chronolog-ledger/ledger-program/world'
import { signStatement, terms, type Asking, type Giving, type Signer, type SignedEntry } from '@chronolog-ledger/kit'
import { program } from '@chronolog-ledger/kit/testing'
import {
  alice, answer, bob, by, bySort, carol, coin, configOf, dave, DECIDES, destroy, destroyUnit, encode, fixed, give, has, LEDGER, make, makeUnit, obedient, random, Scenario, shownRows, SIGNERS, tell, times, unit, unitId,
  type Draft, type Holding, type Keeps, type Plan, type Random, type Start, type StepOptions,
} from './ledger-fixtures.js'

/**
 * What a ledger's rules and its money book decide, one reason at a time: each refusal beside an entry that differs from it in one thing and is accepted. More of gives,
 * wants and what is set aside is in `give-scenarios.ts`. What the contracts of `crates/contracts` answer is theirs, and tested where they are; here a thing answers
 * what a scenario tells it to (`tell`).
 */
export const U64_MAX = 2n ** 64n - 1n
const MOST = 2n ** 128n - 1n, MINUTE = 60_000n
const NOTE = statementType('chronolog-ledger/conformance/note/v1')
/** Accounts that have their program from the start: one with money, one with nothing. */
export const CHEST = fixed(41), SHELF = fixed(42)
const [NAME, OTHER] = [utf8('name'), utf8('other')]
/** The name of a program that nobody has. */
export const NO_PROGRAM = fixed(8)

/**
 * Alice issues usd, art and something of which there may be 50. She has 100 usd and two pieces of art, Carol 20 usd, Bob 7 gold, of which there will
 * never be more. The chest has 9 usd and 4 gold, and issues points.
 */
export function world() {
  const usd = coin(alice, 'usd'), art = coin(alice, 'art', { kind: 'non-fungible' }), capped = coin(alice, 'capped', { supply: 50n }), gold = coin(bob, 'gold', { supply: 'fixed' }), points = coin(CHEST, 'points')
  const genesis = { assets: [usd, art, capped, gold, points], standing: [{ at: CHEST, program: obedient.id, state: [[NAME, encode('chest')]] }, { at: SHELF, program: obedient.id }],
    accounts: [has(alice, usd, 100n), has(carol, usd, 20n), has(bob, gold, 7n), has(CHEST, usd, 9n), has(CHEST, gold, 4n), ...[1, 2].map(n => ({ ...has(alice, art, 1n), unit: unitId(n) }))] } satisfies Start
  return { usd, art, capped, gold, points, genesis }
}
type World = ReturnType<typeof world>
/** Alice pays Bob from the 100 she has. */
const pay = (w: World, ...amounts: bigint[]): Plan => ({ gives: amounts.map(n => give(alice, w.usd, n, bob)) })
/** Something set aside for `owner`, under an id that is the same in every run. */
const aside = (name: string, t: Pick<terms.Terms, 'owner' | 'of' | 'amount'> & Partial<terms.Terms>) => terms.aside(program('terms').id, terms.said(t), sha256(utf8(name)))
/** Alice signs, and that is all. */
export const nothing: Plan = by(alice)
const some = (n: number) => times(n, i => sha256(utf8('some ' + i))).sort(bySort)
const statement = (payload: unknown, signers: readonly Signer[], more: Partial<typeof LEDGER> = {}) => signStatement({ ...LEDGER, ...more }, NOTE, codec.value, toCbor(payload), signers)
const onceOf = (n: number, until: number | null = null) => ({ id: onceId(until, new Uint8Array(28).fill(n)) })
const flip = (x: Uint8Array) => Uint8Array.from(x, (v, i) => i === 5 ? v ^ 1 : v)

/** Stage 1: decoding, and the shape and bounds of a deal. */
export function syntax(): Scenario[] {
  const w = world(), s = new Scenario('syntax', w.genesis), good = pay(w, 100n), asking: Plan = { asks: [tell(CHEST)], ...by(alice) }
  const bad = (name: string, code: string, edit: NonNullable<StepOptions['edit']>, plan: Plan = good) => s.run(name, plan, code, { edit })
  const raw = s.branch('bytes')
  raw.run('a whole entry out of its window', { ...good, validUntilMs: 1n }, 'bounds:over@1')
  const whole = raw.steps[0]!.payload, unread = 'codec:invalid_cbor@1'
  raw.add('cut short', whole.slice(0, -1), unread)
  raw.add('with a byte more', Uint8Array.from([...whole, 0]), unread)
  raw.add('empty', new Uint8Array(), unread)
  raw.add('another value', encode({ own: 1n }), unread)
  raw.run('a statement that is none', good, unread, { statements: [encode([])] })
  // What was signed names the rules' part by its hash
  raw.run('beside what the rules were told of another deal', good, 'intent:malformed_inputs@1', { wraps: p => ({ ...p, own: Own.encode({ ...ownOf(p.own), rules: fixed(3) }) }) })
  // One thing has one form. Which book is meant and what that needs can be said, as while another one is announced
  raw.run('that writes out that the rules are told nothing', good, unread, { wraps: p => ({ ...p, own: EMPTY_OWN_BYTES }) })
  raw.run('that says itself which book it means, and what that needs', good, 'accepted', { says: true })
  raw.run('beside what the rules can\'t read', good, unread, { wraps: p => ({ ...p, own: encode([]) }) })
  raw.run('a new book, where the rules name none', { ...good, book: true }, 'book:stays@1')

  bad('another log', 'intent:wrong_domain@1', b => { b.logId = fixed(2) })
  bad('another domain', 'intent:wrong_domain@1', b => { b.domainId = 'other' })
  // Good under these rules alone, or also under later ones
  const these = rulesHash(rulesOf(LEDGER, configOf(s.binding)))
  s.run('signed for just these rules', { ...nothing, rules: these })
  s.run('signed for other rules alone', { ...good, rules: fixed(3) }, 'intent:other_rules@1')
  s.run('signed for these rules, under others', { ...good, rules: these }, 'intent:other_rules@1', { binding: { maxFuel: s.binding.maxFuel - 1n } })
  s.run('before its window', { ...good, validFromMs: s.now + 1n }, 'bounds:not_yet@1')
  s.run('after its window', { ...good, validUntilMs: s.now - 1n }, 'bounds:over@1')

  const over = 'bounds:exceeded@1', shape = 'intent:malformed_inputs@1'
  bad('17 statements', over, b => { b.statements = some(17) })
  bad('9 definitions', over, b => { b.definitions = times(9, i => coin(alice, 'd' + i).definition) })
  s.run('17 signers', good, over, { tamper: e => ({ ...e, deal: { ...e.deal, signers: some(17) }, signatures: times(17, () => e.signatures[0]!) }) })
  bad('more work than the ledger lets one ask for', over, b => { b.asks[0]!.fuel = Number(s.binding.bookMaxFuel) }, asking)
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
  s.run('a signature too many', good, shape, { tamper: e => ({ ...e, signatures: [...e.signatures, ...e.signatures] }) })
  s.run('no signature', good, shape, { tamper: e => ({ ...e, signatures: [] }) })
  bad('a statement twice', shape, b => { b.statements = [fixed(3), fixed(3)] })
  s.run('in its window', { ...good, validFromMs: s.now, validUntilMs: s.now + 10n })
  return [raw, s]
}

/** Stage 2: every signature. */
export function signatures(): Scenario {
  const w = world(), a = new Scenario('signatures', w.genesis), good = pay(w, 100n), both = by(alice, bob), invalid = 'auth:invalid_signature@2'
  a.run('a changed signature', good, invalid, { tamper: e => ({ ...e, signatures: e.signatures.map(x => flip(x!)) }) })
  a.run('the signature of another deal', good, invalid, { tamper: e => ({ ...e, signatures: a.signed(pay(w, 99n)).signatures }) })
  // Whoever wrote the entry has signed what it holds. Everybody else signs the deal
  const empty = (e: SignedEntry) => ({ ...e, signatures: e.signatures.map(() => null) })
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

  a.run('two statements', { ...good, statements: [st, statement(['before'], [carol])] })
  return a
}

/** Once and no more, in whose name, and for how long it can be tried (Spec 14 §3). */
export function marks(): Scenario[] {
  const w = world(), s = new Scenario('once', w.genesis), done = 'once:done@1', other = 'once:not_by_its_account@4'
  const first: Plan = { ...pay(w, 10n), once: onceOf(77) }
  s.run('a payment', first)
  s.run('the same again', first, done)
  s.run('another under its id', { ...pay(w, 11n), once: onceOf(77) }, done)
  s.run('with one signer more', { ...first, signers: [bob.principalId], once: { ...onceOf(77), at: alice.principalId } }, done)
  s.run('the same id of another signer', { ...by(bob), once: onceOf(77) })
  s.run('in the name of who does not sign', { ...nothing, once: { at: bob.principalId } }, 'intent:no_say@1')
  s.run('of a thing that is not asked', { ...nothing, once: { at: CHEST } }, 'intent:no_say@1')
  const asked: Plan = { asks: [tell(CHEST, DECIDES)], once: { ...onceOf(78), at: CHEST } }
  s.run('of a thing that is asked, and does not take it', { ...asked, asks: [tell(CHEST)] }, other)
  s.run('nor for another one that does', { ...asked, asks: [tell(CHEST), tell(SHELF, DECIDES)] }, other)
  s.run('of a thing that takes it, and nobody signs', asked)
  s.run('that again', asked, done)
  s.run('that again by somebody', { ...asked, ...by(alice) }, done)
  s.run('of a signer beside it', { ...asked, ...by(alice), once: { ...onceOf(78), at: alice.principalId } })
  const young = tell(null, DECIDES)
  s.run('of one that begins here and takes it', { ...nothing, asks: [young], once: { ...onceOf(79), at: young.at } })

  const t = new Scenario('marks', w.genesis), PERIOD = 32 * 24 * 60, ms = (minute: number) => BigInt(minute) * MINUTE
  const one = (until: number, n: number, more: Partial<Plan> = {}): Plan => ({ ...nothing, once: onceOf(n, until), validUntilMs: ms(until), ...more })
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
  t.run('one for good', { ...nothing, once: onceOf(5) })
  t.now = ms(9 * PERIOD)
  t.run('long after', { ...nothing, once: onceOf(5) }, done)
  t.run('and one of that time', one(9 * PERIOD + 5, 1))
  t.run('that again', one(9 * PERIOD + 5, 1), done)
  return [s, t]
}

/** Assets that an entry adds. */
export function definitions(): Scenario[] {
  const w = world(), s = new Scenario('definitions', w.genesis), euro = coin(bob, 'euro'), invalid = 'resource:invalid_descriptor@3', twice = 'resource:already_defined@3'
  const define = (name: string, code: string, d: Definition, who: Signer = bob) => s.run(name, { ...by(who), definitions: [d] }, code)
  define('units with decimals', invalid, { ...euro.definition, kind: 'non-fungible', displayDecimals: 2 })
  define('of another log', invalid, { ...euro.definition, originLogId: fixed(2) })
  define('of another domain', invalid, { ...euro.definition, originDomainId: 'other' })
  define('not signed by its issuer', 'resource:issuer_unsigned@3', euro.definition, alice)
  define('defined before', twice, w.usd.definition, alice)
  s.run('defined twice', { ...by(bob), definitions: [euro.definition, euro.definition] }, twice)
  s.run('with its first supply', { ...by(bob), definitions: [euro.definition], gives: [make(euro, 5n, bob)] })
  define('defined by the entry before', twice, euro.definition)
  s.run('more of it later', { gives: [make(euro, 5n, carol)] })
  const rare = coin(dave, 'rare', { supply: 'fixed' }), few = coin(dave, 'few', { supply: 3n })
  s.run('more than there may be', { ...by(dave), definitions: [few.definition], gives: [make(few, 4n, dave)] }, 'supply:too_large@5')
  s.run('a fixed one with all there will be', { ...by(dave), definitions: [rare.definition], gives: [make(rare, 5n, dave)] })
  s.run('one more', { gives: [make(rare, 1n, dave)] }, 'supply:fixed@3')
  s.run('of a thing that is not asked', { ...nothing, definitions: [coin(CHEST, 'shares').definition] }, 'resource:issuer_unsigned@3')
  s.run('of a thing that is asked, and does not decide', { ...nothing, asks: [tell(CHEST)], definitions: [coin(CHEST, 'shares').definition] }, 'resource:issuer_unsigned@4')
  s.run('of a thing that decides', { ...nothing, asks: [tell(CHEST, DECIDES)], definitions: [coin(CHEST, 'shares').definition] })
  return [s]
}

/** Making and destroying. */
export function supplies(): Scenario[] {
  const w = world(), s = new Scenario('supplies', w.genesis), little = 'deal:too_little@5', kind = 'supply:wrong_kind@3', large = 'supply:too_large@5'
  const gives = (...gives: Giving[]): Plan => ({ gives })
  s.run('over the cap', gives(make(w.capped, 51n, alice)), large)
  s.run('over it in two parts', gives(make(w.capped, 50n, alice), make(w.capped, 1n, bob)), large)
  s.run('at the cap', gives(make(w.capped, 50n, alice)))
  s.run('and one', gives(make(w.capped, 1n, alice)), large)
  s.run('ten destroyed, which makes room', gives(destroy(alice, w.capped, 10n)))
  s.run('and ten made', gives(make(w.capped, 10n, bob)))
  s.run('an amount of what has units', gives(make(w.art, 2n, alice)), kind)
  s.run('a unit of what has amounts', gives(makeUnit(w.usd, 1, alice)), kind)
  s.run('destroyed as an amount, and has units', gives(give(alice, unit(w.art, 1), 1n, { supply: w.art.resourceId })), kind)
  s.run('destroyed as something else', gives(give(alice, w.usd, 1n, { supply: w.gold.resourceId })), 'supply:wrong_asset@3')
  s.run('a unit destroyed as another', gives(give(alice, unit(w.art, 1), 1n, { supply: w.art.resourceId, unit: unitId(2) })), 'supply:wrong_asset@3')
  s.run('made of what nobody defined', gives(make({ resourceId: fixed(9), issuer: alice.principalId }, 1n, alice)), 'supply:unknown_resource@3')
  s.run('destroyed of what nobody defined', gives(give(alice, w.usd, 1n, { supply: fixed(9) })), 'supply:unknown_resource@3')
  s.run('made of a fixed supply', gives(make(w.gold, 1n, bob)), 'supply:fixed@3')
  s.run('destroyed of one', gives(destroy(bob, w.gold, 1n)))
  s.run('made by somebody else than its issuer', gives(make({ ...w.usd, issuer: bob.principalId }, 1n, bob)), 'supply:not_allowed@3')
  s.run('made of what a thing issues, by who signs', gives(make({ ...w.points, issuer: alice.principalId }, 1n, alice)), 'supply:not_allowed@3')
  s.run('a unit that exists', gives(makeUnit(w.art, 1, alice)), little)
  s.run('a unit twice', gives(makeUnit(w.art, 3, alice), makeUnit(w.art, 3, bob)), little)
  s.run('two of a unit', gives({ ...makeUnit(w.art, 3, alice), amount: 2n }), little)
  s.run('a new unit', gives(makeUnit(w.art, 3, alice)))
  s.run('a unit given away', gives(give(alice, unit(w.art, 2), 1n, bob)))
  s.run('and once more', gives(give(alice, unit(w.art, 2), 1n, carol)), little)
  s.run('a unit that is another\'s, destroyed', gives(destroyUnit(alice, w.art, 2)), little)
  s.run('destroyed', gives(destroyUnit(alice, w.art, 3)))
  s.run('a unit that was destroyed', gives(makeUnit(w.art, 3, alice)), little)
  s.run('more destroyed than she has', gives(destroy(alice, w.usd, 101n)), little)
  s.run('what is another\'s, destroyed', { ...nothing, gives: [destroy(carol, w.usd, 1n)], once: { at: alice.principalId } }, 'intent:no_say@1', { edit: b => { b.signers = [alice.principalId] } })
  s.run('destroyed and made at once', gives(destroy(alice, w.usd, 40n), make(w.usd, 10n, bob)))
  s.run('what is made, spent before it is there', gives(make(w.usd, 10n, alice), give(alice, w.usd, 61n, bob)), little)

  const all = new Scenario('as much as there can be', { assets: [w.usd], accounts: [has(alice, w.usd, 100n)] }), print = (n: bigint, who = alice) => gives(make(w.usd, n, who))
  all.run('one more than any number', print(MOST + 1n), 'deal:malformed@1')
  all.run('one too many with what there is', print(MOST - 99n), little)
  all.run('all there can be', print(MOST - 100n))
  all.run('and one', print(1n, bob), little)
  all.run('half of it destroyed', gives(destroy(alice, w.usd, 1n << 127n)))
  all.run('and made again', print(1n << 127n, bob))
  all.run('and one more', print(1n, bob), little)
  return [s, all]
}

/** Accounts: who pays out of one, and what is left. */
export function accounts(): Scenario {
  const w = world(), s = new Scenario('accounts', w.genesis), unsigned = 'intent:no_say@1', little = 'deal:too_little@5'
  const send = (n: bigint, from = alice, who = bob): Plan => ({ gives: [give(from, w.usd, n, who)] }), signedBy = (who: Signer) => ({ edit: (b: Draft) => { b.signers = [who.principalId] } })
  s.run('that nobody signs', { ...send(10n), once: { at: bob.principalId } }, unsigned, signedBy(bob))
  // Who is asked has a say and need not sign. What the signers give out of its account needs its signature all the same
  s.run('on the word of who signs, from the account of a thing that is asked', { asks: [tell(CHEST)], ...by(bob) }, 'word:not_signed@3',
    { edit: b => { b.from = [{ kind: 'account', owner: CHEST, resourceId: w.usd.resourceId }]; b.gives = [{ to: { kind: 'account', owner: bob.principalId }, from: 0, owed: false, amount: 1n }] } })
  s.run('one of two owners signs', { gives: [give(alice, w.usd, 9n, bob), give(carol, w.usd, 1n, bob)] }, unsigned, signedBy(alice))
  s.run('what nobody defined', { gives: [give(alice, { resourceId: fixed(9) }, 10n, bob)] }, little)
  s.run('a collection as an amount', { gives: [give(alice, w.art, 1n, bob)] }, little)
  s.run('more than there is', send(101n), little)
  s.run('more than there is, in two parts', { gives: [give(alice, w.usd, 60n, bob), give(alice, w.usd, 41n, carol)] }, little)
  s.run('from an account that never was', send(1n, dave), little)
  s.run('spending what it pays in', { gives: [give(carol, w.usd, 20n, alice), give(alice, w.usd, 110n, bob)] }, little)
  s.run('and in the other order', { gives: [give(alice, w.usd, 110n, bob), give(carol, w.usd, 20n, alice)] }, little)
  s.run('a payment', send(30n))
  s.run('two payments to one account', { gives: [give(alice, w.usd, 4n, bob), give(alice, w.usd, 6n, bob)] })
  s.run('out and back in', { gives: [give(alice, w.usd, 60n, alice)] })
  s.run('all of it, and nothing left', send(60n))
  s.run('one more', send(1n), little)
  s.run('two owners trade', { gives: [give(bob, w.gold, 7n, carol), give(carol, w.usd, 20n, bob)] })
  s.run('a piece of art for money', { gives: [give(alice, unit(w.art, 1), 1n, bob), give(bob, w.usd, 25n, alice)] })
  s.run('made into an account', { gives: [make(w.usd, 5n, carol)] })
  s.run('destroyed from one', { gives: [destroy(alice, w.usd, 25n)] })
  s.run('to a thing', { gives: [give(carol, w.usd, 5n, CHEST)] })
  return s
}

/** Contracts: what an entry may ask of them, and that whatever they answer they give away their own and nothing else (Spec 04). */
export function contracts(): Scenario[] {
  const w = world(), s = new Scenario('contracts', w.genesis), shape = 'ask:malformed@1', beyond = 'ask:beyond@4', none = 'ask:no_answer@4', chest = tell(CHEST)
  const bad = (name: string, code: string, edit: (b: Draft) => void, a: Asking = chest) => s.run(name, { asks: [a] }, code, { edit })
  const limit = 'program:work_limit@4', other = 'program:other@4', reads = [{ at: SHELF, key: NAME }, { at: SHELF, key: OTHER }]
  bad('asked twice', shape, b => { b.asks.push(b.asks[0]!) })
  bad('17 of them', 'bounds:exceeded@1', b => { for (let i = 0; i < 16; i++) b.asks.push({ ...b.asks[0]!, at: fixed(60 + i) }) })
  bad('told 16 KiB and a byte', shape, b => { b.asks[0]!.input = new Uint8Array((16 << 10) + 1) })
  bad('a row under no key', shape, b => { b.asks[0]!.reads = [{ at: SHELF, key: new Uint8Array() }] })
  bad('a key of 65 bytes', shape, b => { b.asks[0]!.reads = [{ at: SHELF, key: new Uint8Array(65) }] })
  bad('a row twice', shape, b => { b.asks[0]!.reads = times(2, () => ({ at: SHELF, key: NAME })) })
  bad('a row of its own, which it reads itself', shape, b => { b.asks[0]!.reads = [{ at: CHEST, key: NAME }] })
  bad('17 rows', shape, b => { b.asks[0]!.reads = times(17, i => ({ at: SHELF, key: Uint8Array.of(i) })) })
  bad('17 that it may pay', shape, b => { b.asks[0]!.pays = times(17, i => ({ of: w.usd.resourceId, to: fixed(i) })) })
  s.run('65 payees and rows for all of them', { asks: [chest, tell(SHELF), ...times(3, () => tell(null))] }, shape,
    { edit: b => { b.asks.forEach((a, i) => { a.pays = times(i === 4 ? 1 : 16, j => ({ of: w.usd.resourceId, to: fixed(j) })) }) } })
  s.run('something that is no thing', { asks: [tell(alice.principalId)] }, other)
  s.run('one that has another program', { asks: [{ ...chest, program: NO_PROGRAM }] }, other)
  s.run('a new one of a program that nobody has', { ...nothing, asks: [tell(null, {}, { program: NO_PROGRAM })] }, 'program:none@4')
  s.run('it says no, with its number', { asks: [tell(CHEST, {}, { input: answer({ no: 1505 }) })] }, 'no:1505@4')
  s.run('two of them, and the second says no', { asks: [chest, tell(SHELF, {}, { input: answer({ no: 2 }) })] }, 'no:2@4')
  s.run('it can\'t read what it is asked', { asks: [tell(CHEST, {}, { input: encode('yes') })] }, 'no:2@4')
  s.run('it never answers', { asks: [tell(CHEST, {}, { input: answer(null) })] }, limit)
  s.run('it says yes to nothing', { asks: [chest] })

  // What it lets go
  const pays = (n: bigint, to: Signer | Uint8Array, a: Asking = chest): Plan => ({ gives: [give(a, w.usd, n, to)] })
  s.run('more than it has', pays(10n, bob), 'deal:too_little@5')
  s.run('to somebody the entry does not name', pays(1n, bob), beyond, { edit: b => { b.asks[0]!.pays[0]!.to = carol.principalId } })
  s.run('in something the entry does not name', pays(1n, bob), beyond, { edit: b => { b.asks[0]!.pays[0]!.of = w.gold.resourceId } })
  s.run('more than maxGives allows', pays(2n, bob), 'ask:exceeded_cap@4', { edit: b => { b.asks[0]!.maxGives = [{ of: w.usd.resourceId, max: 1n }] } })
  const says = (a: Partial<Word>, more: Partial<Asking> = {}): Plan => ({ asks: [tell(CHEST, {}, { input: answer(a), pays: [{ of: w.usd.resourceId, to: bob.principalId }], ...more })] })
  const own = { owner: CHEST, resourceId: w.usd.resourceId }, gives = (more: Partial<Give> = {}): Give => ({ from: 0, amount: 1n, to: { kind: 'account', owner: bob.principalId }, owed: false, ...more })
  s.run('from an account the entry does not name', says({ gives: [gives({ from: 1 })] }, { from: [own] }), beyond)
  s.run('what is Alice\'s', says({ gives: [gives()] }, { from: [{ ...own, owner: alice.principalId }] }), beyond)
  s.run('nothing', says({ gives: [gives({ amount: 0n })] }, { from: [own] }), none)
  s.run('two at once, each its own', { gives: [give(chest, w.usd, 4n, bob), give(chest, w.usd, 2n, SHELF)] })
  s.run('to itself', { gives: [give(chest, w.usd, 1n, CHEST)] })
  s.run('of two contracts that trade', { gives: [give(tell(SHELF), w.usd, 1n, CHEST), give(chest, w.gold, 1n, SHELF)] })
  s.run('to a thing that begins here', { gives: [give(alice, w.usd, 1n, tell(null))] })
  const young = tell(null, {}, { input: answer({ gives: [gives()] }), pays: [{ of: w.usd.resourceId, to: bob.principalId }] })
  s.run('of one that begins here, which has nothing yet', { ...nothing, asks: [{ ...young, from: [{ ...own, owner: young.at }] }] }, 'deal:too_little@5')

  // What is set aside beside what Alice sets aside, and what it must get
  const set = (name: string, owner: Uint8Array) => aside(name, { owner, of: w.usd.resourceId, amount: 1n }), hers = set('set by alice', alice.principalId), its = set('set by the chest', CHEST)
  s.run('set aside by a thing, beside what Alice sets aside', { gives: [give(alice, w.usd, 1n, hers), give(chest, w.usd, 1n, its)] })
  s.run('Bob takes that', terms.takeAside(its, 1n, { to: bob.principalId }))
  const wants = (n: bigint, gets: bigint): Plan => ({ gives: [give(bob, w.gold, gets, CHEST)], wants: [{ by: chest, of: w.gold.resourceId, amount: n }] })
  s.run('less than it wants', wants(3n, 2n), 'deal:underpaid@5')
  s.run('what it wants', wants(2n, 2n))
  s.run('a want of nothing', says({ wants: [{ to: CHEST, of: w.gold.resourceId, amount: 0n }] }), none)

  // Its supply
  const point = { supply: w.points.resourceId }, issue = (n: bigint, a: Asking = chest): Plan => ({ gives: [{ from: { ...point, by: a }, amount: n, to: bob.principalId }] })
  s.run('points made', issue(5n))
  s.run('points of the chest, made by the shelf', issue(5n, tell(SHELF)), 'supply:not_allowed@4')
  s.run('usd, which Alice issues', { gives: [{ from: { supply: w.usd.resourceId, by: chest }, amount: 1n, to: bob.principalId }] }, 'supply:not_allowed@4')
  s.run('points Bob destroys', { gives: [destroy(bob, w.points, 2n)] })
  // The kit names the supply that an account gives back to, so here it is left out again
  s.run('usd destroyed, and its supply not named', { gives: [destroy(chest, w.usd, 1n)] }, beyond, { edit: b => { b.from = b.from.filter(from => from.kind === 'account') } })
  s.run('usd destroyed beside some that Alice makes', { gives: [make(w.usd, 1n, alice), destroy(chest, w.usd, 1n)] })
  s.run('usd destroyed as something else', { gives: [make(w.capped, 0n, alice)], asks: [tell(CHEST, {}, { input: answer({ gives: [gives({ to: { kind: 'supply', resourceId: w.usd.resourceId, unit: null } })] }), from: [{ owner: CHEST, resourceId: w.gold.resourceId }] })] }, 'supply:wrong_asset@4',
    { edit: b => { b.from = [{ kind: 'account', owner: CHEST, resourceId: w.gold.resourceId }, { kind: 'supply', resourceId: w.usd.resourceId, unit: null }]; b.gives[0]!.from = 1; b.gives[0]!.amount = 1n } })
  s.run('what is there made into a supply', says({ gives: [gives({ to: { kind: 'supply', resourceId: w.points.resourceId, unit: null } })] }, { from: [point] }), beyond)

  // Its state, which it writes itself. What it was told of others it has from the book
  const keeps = (keeps: Keeps, yes: Partial<Word> = {}, more: Partial<Asking> = {}): Plan => ({ asks: [tell(CHEST, yes, { keeps, ...more })] })
  s.run('a value of 4,097 bytes', keeps([[NAME, new Uint8Array(4097)]]), 'no:2@4')
  s.run('it keeps something, and then says no', { asks: [tell(CHEST, {}, { input: answer({ no: 3 }, [[NAME, NAME]]) })] }, 'no:3@4')
  s.run('it keeps something, and the deal comes to nothing', keeps([[NAME, NAME]], { wants: [{ to: CHEST, of: w.gold.resourceId, amount: 5n }] }), 'deal:underpaid@5')
  if (!equalBytes(s.said(CHEST, NAME)!, encode('chest'))) throw new Error('written by a deal that is none')
  s.run('two rows, one of 4,096 bytes', keeps([[NAME, null], [OTHER, new Uint8Array(4096)]]))
  if (s.said(CHEST, NAME) || s.said(CHEST, OTHER)?.length !== 4096) throw new Error('not written')
  s.run('a row that is not there, away', keeps([[NAME, null]]))
  s.run('the same row twice', keeps([[NAME, NAME], [NAME, OTHER]]))
  s.run('told of rows of another one, of which none is there', { asks: [tell(CHEST, {}, { reads })] })
  s.run('and what the other one writes in the same entry', { asks: [tell(CHEST, {}, { reads }), tell(SHELF, {}, { keeps: [[NAME, NAME]] })] })
  s.run('told of that', { asks: [tell(CHEST, {}, { reads })] })
  const [born] = s.run('one that begins with a state', { ...nothing, asks: [tell(null, {}, { keeps: [[NAME, NAME]] })] }).begun
  if (!equalBytes(s.programOf(born!)!, obedient.id) || !equalBytes(s.said(born!, NAME)!, NAME)) throw new Error('not begun')
  s.run('and is asked', { asks: [tell(born!, {}, { keeps: [[NAME, null]] })] })
  return [s]
}

/**
 * What a word can't be used for, and what it can say (Spec 28 §13). Bob offers three of gold for 30 usd, and the chest holds 30 that are Bob's: whoever takes the gold
 * can't have the chest give Bob their own money as the price.
 */
export function words(): Scenario {
  // The chest holds just the 30
  const w = world(), accounts = [...w.genesis.accounts.filter(a => !(equalBytes(a.owner, CHEST) && equalBytes(a.resourceId, w.usd.resourceId))), has(CHEST, w.usd, 30n)]
  const s = new Scenario('words', { ...w.genesis, accounts })
  const chest = tell(CHEST), offer = terms.aside(program('terms').id, terms.sale({ owner: bob.principalId, sum: { resourceId: w.gold.resourceId, amount: 3n }, price: { resourceId: w.usd.resourceId, amount: 30n }, per: 3n }), sha256(utf8('three of gold')))
  s.run('Bob offers three of gold for 30', { gives: [give(bob, w.gold, 3n, offer)] })
  const asked = terms.asksFor(offer, 3n, { taker: carol.principalId, to: carol.principalId, by: { signers: [carol.principalId] } })
  const takes = (owed: boolean): Plan => ({ asks: [asked], gives: [give(chest, w.usd, 30n, bob, { owed })] })
  s.run('their own money back is no price', takes(true), 'deal:underpaid@5')
  s.run('nor what somebody adds who says it is theirs already', { asks: [asked], gives: [give(alice, w.usd, 30n, bob, { owed: true })] }, 'deal:underpaid@5')
  s.run('what is owed arrives', { gives: [give(chest, w.usd, 1n, bob, { owed: true })] })
  s.run('money that pays does', { asks: [asked], gives: [give(alice, w.usd, 30n, bob)] })

  // What a thing says must be left with it
  const keeps = (amount: bigint, gives: (held: Asking) => readonly Giving[] = held => [give(held, w.usd, 4n, bob)]): Plan => {
    const held = tell(CHEST, { keeps: [{ of: w.usd.resourceId, amount }] })
    return { gives: gives(held), asks: [held] }
  }
  s.run('more left than there is', keeps(26n), 'deal:not_kept@5')
  s.run('just what is left', keeps(25n))
  s.run('with what comes in', keeps(30n, held => [give(held, w.usd, 4n, bob), give(alice, w.usd, 9n, CHEST)]))
  s.run('of an account that the deal does not give from', keeps(1n, () => [give(alice, w.usd, 1n, bob)]), 'ask:beyond@4')

  // Whom it rests on is asked before it and agrees
  const relies = (who: Uint8Array, first: Asking = tell(SHELF)): Plan => ({ asks: [first, tell(CHEST, { relies: [who] })] })
  s.run('resting on one that agrees to nothing', relies(SHELF), 'word:not_agreed@4')
  s.run('on one that agrees to the deal', relies(SHELF, tell(SHELF, DECIDES)))
  s.run('on one that agrees to what this one does', relies(SHELF, tell(SHELF, { agrees: { kind: 'to', accounts: [CHEST] } })))
  s.run('on one that agrees to what another does', relies(SHELF, tell(SHELF, { agrees: { kind: 'to', accounts: [SHELF] } })), 'word:not_agreed@4')
  const scoped = (forSigners: readonly Uint8Array[]): Plan => ({ ...by(alice), asks: [tell(SHELF, DECIDES), { ...tell(CHEST, { relies: [SHELF] }), forSigners }] })
  s.run('in an ask that hears no signature', scoped([]), 'word:not_agreed@4')
  s.run('in one that names whom it hears', scoped([alice.principalId]), 'word:not_agreed@4')
  s.run('on one that is asked after it', { asks: [tell(CHEST, { relies: [SHELF] }), tell(SHELF, DECIDES)] }, 'word:not_agreed@4')
  s.run('on a signer, who is not asked', { ...by(alice), asks: [tell(CHEST, { relies: [alice.principalId] })] }, 'word:not_agreed@4')
  s.run('a list that is no set', { asks: [tell(CHEST, { relies: [SHELF, SHELF] })] }, 'ask:no_answer@4')
  return s
}

/** A statement whose payload is these bytes, written by hand: nothing but the reader looks at what is in it. */
export function encodings(): Scenario {
  const w = world(), s = new Scenario('encodings', w.genesis), refused = 'codec:invalid_cbor@1'
  // A statement as it is written, but that its payload may be anything
  const { id, str, raw, list, record, signature } = codec, Loose = record({ core: record({ logId: id, domainId: str, typeId: id, signers: list(id), payload: raw }), signatures: list(signature) })
  for (const [name, code, hex] of [
    ['a number as a key', refused, 'a10000'], ['bytes as a key', refused, 'a1410000'], ['true as a key', refused, 'a1f500'], ['null as a key', refused, 'a1f600'], ['an array as a key', refused, 'a18000'],
    ['a text and a number as keys, the shorter first', refused, 'a26161001903e800'], ['a key twice', refused, 'a2616100616100'], ['keys in another order', refused, 'a2616200616100'], ['the longer key first', refused, 'a262616100616200'],
    ['a number in more bytes than it needs', refused, '1801'], ['a negative number', refused, '20'], ['a fraction', refused, 'f93c00'], ['a list without its length', refused, '9fff'],
    ['a tagged bignum', refused, 'c249010000000000000000'],
    ['a byte order mark inside a text', 'accepted', '6461efbbbf'],
  ] as const) {
    const { core, signatures } = statement(null, [alice]), payload = fromHex(hex), says = Loose.encode({ core: { ...core, payload }, signatures: code === 'accepted' ? [alice.sign(statementDigest({ ...core, payload }))] : signatures })
    s.run(name, nothing, code, { statements: [says], edit: b => { if (code === 'accepted') b.statements = [statementDigest({ ...core, payload })] } })
  }
  return s
}

/**
 * What an entry counts before it is run (Spec 03 §2.2), each at the least that the limit of the rules may be for it and that of the book, and at one less. The prices are written out here,
 * so that a wrong one shows even if every engine has it.
 */
export function counted(): Scenario[] {
  const w = world(), out: Scenario[] = [], over = 'bounds:exceeded@1'
  /** In instructions, of which a unit of fuel is 10,000. */
  const UNIT = 10_000n, BYTE = 1_000n, fuel = (n: bigint) => (n + UNIT - 1n) / UNIT
  const PRICES = { from: 420n, gives: 300n, parts: 130n, reads: 160n, definitions: 260n, pays: 300n, signers: 230n } as const
  /** `of`: how many there are of each. A contract counts what the deal names for it, and being told of the deal. */
  const at = (name: string, plan: Plan, of: Partial<Record<keyof typeof PRICES, bigint>>, { shown = 0n, own = 0n, ...o }: Counts = {}) => {
    const probe = new Scenario(name, w.genesis)
    probe.run(name, plan, 'accepted', o)
    const { payload } = probe.steps[0]!, { book: { input, fuel: named } } = Payload.decode(payload), bytes = BigInt(input.length), { asks } = BookInput.decode(input).deal
    // The rules count what the entry lets the book take, and that is what Chronolog said it needs
    const units = (Object.keys(PRICES) as (keyof typeof PRICES)[]).reduce((n, x) => n + PRICES[x] * (of[x] ?? 0n), 450n)
    const book = fuel(units * UNIT + BYTE * (bytes + shown)) + asks.reduce((n, x) => n + BigInt(x.fuel) + fuel(BYTE * (bytes + shown)), 0n), all = fuel((150n + 130n * own) * UNIT + BYTE * (BigInt(payload.length) + shown)) + BigInt(named)
    for (const [where, less, enough] of [['the book', { bookMaxFuel: book - 1n }, { bookMaxFuel: book }], ['the rules', { maxFuel: all - 1n }, { maxFuel: all }]] as const) {
      const low = new Scenario(`${name}, one less than it counts for ${where}`, w.genesis, less), high = new Scenario(`${name}, just what it counts for ${where}`, w.genesis, enough)
      low.run(name, plan, over, o)
      high.run(name, plan, 'accepted', o)
      out.push(low, high)
    }
  }
  const chest = tell(CHEST), shelf = tell(SHELF)
  at('no more than its bytes', nothing, { signers: 1n })
  at('two payments out of one account', pay(w, 60n, 40n), { from: 1n, gives: 2n, signers: 1n })
  at('two wants and a definition', { ...nothing, gives: [give(bob, w.gold, 5n, alice)], wants: [1n, 2n].map(amount => ({ by: alice.principalId, of: w.gold.resourceId, amount })), definitions: [coin(alice, 'more').definition] },
    { from: 1n, gives: 1n, parts: 2n, definitions: 1n, signers: 2n })
  at('a statement of somebody else', { ...nothing, statements: [statement(['yes'], [alice, bob])] }, { parts: 1n, signers: 2n })
  at('something set aside in four accounts', { gives: times(4, i => give(alice, w.usd, 10n, aside('one of four ' + i, { owner: alice.principalId, of: w.usd.resourceId, amount: 10n }))) }, { from: 1n, gives: 4n, parts: 4n, signers: 1n })
  const pays = [bob, carol].map(who => ({ of: w.usd.resourceId, to: who.principalId }))
  at('a thing that may pay two, and is told of two rows', { ...nothing, asks: [tell(CHEST, {}, { reads: [NAME, OTHER].map(key => ({ at: SHELF, key })), pays })] }, { parts: 1n, pays: 2n, reads: 2n, signers: 1n })
  const seen = [shownRows(3, 200), shownRows(0, 0)], size = BigInt(shownSize(seen))
  at('rows of another log that nobody is told', { ...nothing, shown: seen }, { signers: 1n }, { shown: size })
  at('rows of another log for two contracts', { ...nothing, asks: [chest, shelf], shown: seen }, { parts: 2n, signers: 1n }, { shown: size })
  at('room for rows that never came', { ...nothing, asks: [chest], shows: 70_000 }, { parts: 1n, signers: 1n }, { shown: 70_000n })
  const note = coin(alice, 'note', { freezer: alice.principalId })
  at('somebody frozen', { ...nothing, definitions: [note.definition], freezes: [{ owner: bob.principalId, resourceId: note.resourceId, unit: null, freeze: true, reason: fixed(77) }] }, { definitions: 1n, signers: 1n }, { own: 1n })
  return out
}
type Counts = Omit<StepOptions, 'shown'> & { readonly shown?: bigint; readonly own?: bigint }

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
  // Before it: what anybody may take, and what is Carol's alone to take until the second day. Each is an account of its own
  const open = aside('lies open', { owner: bob.principalId, of: note.resourceId, amount: 5n })
  const bound = aside('bound for a day', { owner: bob.principalId, of: note.resourceId, amount: 6n, takers: [carol.principalId], bound: true, until: terms.untilMs(2n * terms.DAY_MS) })
  s.run('set aside while nobody is frozen', { gives: [give(bob, note, 5n, open), give(bob, note, 6n, bound)] })
  const take = (a: terms.Aside, amount: bigint, who: Signer, to = who) => terms.takeAside(a, amount, { taker: who.principalId, to: to.principalId, by: { signers: [who.principalId] } })
  s.run('taken from what lies open', take(open, 1n, carol))
  s.run('frozen in the entry in which they pay', { gives: [give(bob, note, 1n, carol)], freezes: [ofBob], ...by(dave) })

  s.run('a payment by who is frozen', { gives: [give(bob, note, 1n, carol)] }, frozen)
  s.run('and in the entry that releases them', { gives: [give(bob, note, 1n, carol)], freezes: [free], ...by(dave) }, frozen)
  s.run('set aside by who is frozen', { gives: [give(bob, note, 1n, aside('by who is frozen', { owner: bob.principalId, of: note.resourceId, amount: 1n }))] }, frozen)
  s.run('destroyed by who is frozen', { gives: [destroy(bob, note, 1n)] }, frozen)
  s.run('one of two who give is frozen', { gives: [give(carol, note, 1n, alice), give(bob, note, 1n, alice)] }, frozen)
  // The book settles all that is its own before the rules hear of it, so its no is the one that is heard
  const few = coin(dave, 'few', { supply: 3n })
  s.run('and more made of another asset than there may be', { ...by(dave), definitions: [few.definition], gives: [make(few, 4n, dave), give(bob, note, 1n, carol)] }, 'supply:too_large@5')
  // A freeze doesn't follow what was set aside before it (Spec 28 §13.8), until the freezer freezes that account too
  s.run('what they set aside before goes on', take(open, 1n, carol))
  s.run('and goes back to them', take(open, 1n, bob))
  s.run('that account is frozen too', { ...by(dave), freezes: [f(open.at)] })
  s.run('taken from it then', take(open, 1n, carol), frozen)
  s.run('not even back to them', take(open, 1n, bob), frozen)
  s.run('from their account to themselves', { gives: [give(bob, note, 2n, bob)] })
  s.run('what they had bound before', take(bound, 2n, carol))
  s.run('what they are paid', { gives: [give(carol, note, 3n, bob)] })
  s.run('what is made for them', { gives: [make(note, 3n, bob)] })
  s.run('another asset of theirs', { gives: [give(bob, w.gold, 1n, carol)] })
  s.run('frozen again, for another reason', { ...by(dave), freezes: [{ ...ofBob, reason: fixed(78) }] })
  s.run('released by themselves', { ...by(bob), freezes: [free] }, 'freeze:not_allowed@5')
  const later = s.branch('two days on').on(3)
  later.run('what was bound is theirs again, to take where they like', take(bound, 1n, bob, carol))
  later.run('but what comes into their own account stays there', take(bound, 1n, bob))
  later.run('since that is frozen', { gives: [give(bob, note, 1n, carol)] }, frozen)
  s.run('released', { ...by(dave), freezes: [free] })
  s.run('and pays again', { gives: [give(bob, note, 1n, carol)] })

  const t = s.branch('by a thing'), chest = (decides: boolean) => ({ asks: [tell(CHEST, decides ? DECIDES : {})] }), one = f(bob.principalId, { resourceId: stamp.resourceId, unit: unitId(1) })
  t.run('a thing that only says yes', { ...nothing, ...chest(false), freezes: [one] }, 'freeze:not_allowed@5')
  t.run('one unit, by a thing that decides about all of it', { ...nothing, ...chest(true), freezes: [one] })
  t.run('the unit is paid on', { gives: [give(bob, unit(stamp, 1), 1n, carol)] }, frozen)
  t.run('the unit is destroyed', { gives: [destroyUnit(bob, stamp, 1)] }, frozen)
  t.run('another unit', { gives: [makeUnit(stamp, 2, bob)] })
  t.run('which can go', { gives: [give(bob, unit(stamp, 2), 1n, carol)] })
  t.run('a thing is frozen', { ...by(dave), freezes: [f(CHEST)] })
  t.run('and pays', { ...nothing, gives: [give(tell(CHEST), note, 1n, carol)] }, frozen)
  t.run('defined with its freezer, who freezes at once', { ...by(carol, dave), definitions: [coin(carol, 'late', { freezer: dave.principalId }).definition], freezes: [f(bob.principalId, { resourceId: coin(carol, 'late', { freezer: dave.principalId }).resourceId })] })
  return [s, t]
}

/** Every scenario with an expected outcome for each step. */
export const vectors = (): Scenario[] => [...syntax(), signatures(), ...marks(), ...definitions(), ...supplies(), accounts(), ...contracts(), words(), encodings(), ...counted(), ...freezes()]

// ---- Generated entries ------------------------------------------------------------------------

/** A ledger and `length` entries on it that mostly make sense, each changed a little now and then. */
export function generated(seed: number, length: number): Scenario {
  const r = random(seed), known = world(), note = coin(alice, 'note', { freezer: alice.principalId }), w = { ...known, note, genesis: { ...known.genesis, assets: [...known.genesis.assets, note] } }, entering = random(seed + 0x20000)
  const s = new Scenario('generated ' + seed, { ...w.genesis, accounts: [...w.genesis.accounts.map(a => ({ ...a, amount: 'unit' in a ? 1n : a.amount * 5n })), ...[carol, dave].map(who => has(who, w.gold, 30n)), ...[bob, carol, dave, CHEST].map(who => has(who, note, 40n))] })
  const standing: Uint8Array[] = [CHEST, SHELF], minted = { unit: 10 }, past: Plan[] = []
  for (let i = 0; i < length; i++) {
    const plan = past.length && r.chance(0.04) ? r.pick(past) : generatedPlan(r, w, standing, s.accounts().filter(x => [...standing, ...SIGNERS.map(p => p.principalId)].some(id => equalBytes(id, x.owner))), minted), edit = r.chance(0.12) ? change(r) : undefined
    s.now += BigInt(r.below(300))
    const signs = s.drawn(plan).deal.signers
    // Mostly somebody who signs it enters it, and now and then a signature is there that should not be, or none where one should
    const author = entering.chance(0.2) ? undefined : (entering.chance(0.9) && SIGNERS.find(x => signs.some(id => equalBytes(id, x.principalId))) || entering.pick(SIGNERS)).principalId
    const slip = entering.chance(0.05) ? entering.pick([(x: Uint8Array | null) => x && null, (x: Uint8Array | null) => x ?? new Uint8Array(3309)]) : undefined
    const done = s.run('step', plan, null, { ...(edit ? { edit } : {}), ...(author ? { author } : {}), ...(slip ? { tamper: (e: SignedEntry) => ({ ...e, signatures: e.signatures.map(slip) }) } : {}) })
    if (s.last?.code !== 'accepted') continue
    if (!edit) past.push(plan)
    standing.push(...done.begun)
  }
  return s
}
function generatedPlan(r: Random, w: World & { readonly note: ReturnType<typeof coin> }, standing: readonly Uint8Array[], held: readonly Holding[], minted: { unit: number }): Plan {
  // The question for each account is made once, with all that this plan wants of it
  const asked = new Map<string, Asking>(), thing = (id: Uint8Array) => standing.find(t => equalBytes(t, id))
  const ask = (id: Uint8Array): Asking => {
    const known = asked.get(toHex(id))
    if (known) return known
    const keeps: Keeps = !r.chance(0.3) ? [] : [[NAME, r.chance(0.7) ? encode(r.below(5)) : null]], no = r.chance(0.04) ? { no: 7 } : r.chance(0.02) ? null : undefined, from = r.pick(standing)
    const a = tell(id, {}, { keeps, reads: r.chance(0.3) && !equalBytes(from, id) ? [{ at: from, key: NAME }] : [], ...(no === undefined ? {} : { input: () => answer(no) }) })
    asked.set(toHex(id), a)
    return a
  }
  const party = (id: Uint8Array) => thing(id) ? ask(id) : { principalId: id }, somebody = () => r.chance(0.25) && standing.length ? r.pick(standing) : r.pick(SIGNERS).principalId
  // Mostly within what an account holds, and one more now and then
  const gives = (r.chance(0.8) ? r.some(held, 3) : []).flatMap((x): Giving[] => {
    const all = r.chance(0.06) ? x.amount + 1n : 1n + BigInt(r.below(Number(x.amount))), collection = [1, 2, ...times(minted.unit, i => i)].find(n => equalBytes(unit(w.art, n).resourceId, x.resourceId))
    return (all > 1n && r.chance(0.4) ? [all / 2n, all - all / 2n] : [all]).map(amount => {
      const burns = r.chance(0.12) && !thing(x.owner), back = collection === undefined ? { supply: x.resourceId } : { supply: w.art.resourceId, unit: unitId(r.chance(0.95) ? collection : 1) }
      return give(party(x.owner), x, amount, burns ? back : somebody())
    })
  })
  if (r.chance(0.35)) {
    const of = r.pick([w.usd, w.usd, w.art, w.capped, w.points, w.gold])
    if (of === w.points) { if (thing(CHEST)) gives.push(make(of, BigInt(1 + r.below(30)), somebody(), { by: ask(CHEST) })) }
    else gives.push(of === w.art ? makeUnit(of, r.chance(0.9) ? minted.unit++ : 1, somebody()) : make(of, BigInt(1 + r.below(30)), somebody()))
  }
  const asks = standing.length && r.chance(0.3) ? [ask(r.pick(standing))] : [], definitions = r.chance(0.05) ? [coin(alice, 'made ' + r.below(4)).definition] : []
  if (r.chance(0.12)) {
    const begins = tell(null, {}, { keeps: [[NAME, encode('new')]] })
    asks.push(begins)
    const from = held.find(x => !thing(x.owner))
    if (from && r.chance(0.7)) gives.push(give({ principalId: from.owner }, from, 1n, begins))
  }
  const wants = r.chance(0.15) ? [{ by: r.pick(SIGNERS).principalId, of: r.pick([w.usd, w.gold]).resourceId, amount: BigInt(1 + r.below(20)) }] : []
  const freezes = r.chance(0.12) ? [{ owner: somebody(), resourceId: r.chance(0.95) ? w.note.resourceId : w.gold.resourceId, unit: null, freeze: r.chance(0.6), reason: fixed(77) }] : []
  return { gives, wants, asks, definitions, freezes,
    // Somebody signs in any case, so that there is an account to keep the mark
    signers: [...(definitions.length || freezes.length && r.chance(0.9) || r.chance(0.3) || !gives.length ? [alice.principalId] : []), ...(r.chance(0.1) ? [r.pick(SIGNERS).principalId] : []), r.pick(SIGNERS).principalId], ...(r.chance(0.2) ? { once: onceOf(200 + r.below(20)) } : {}) }
}
/** One change to a deal that a wallet would not make. */
const change = (r: Random) => r.pick<NonNullable<StepOptions['edit']>>([
  b => { const g = b.gives[0]; if (g) g.amount += 1n },
  b => { b.gives.pop() },
  b => { for (const g of b.gives) g.amount = 0n },
  b => { b.gives.reverse() },
  b => { b.from.reverse() },
  b => { b.from.push(...b.from.slice(0, 1)) },
  b => { for (const g of b.gives) g.from = r.below(3) },
  b => { for (const g of b.gives) g.owed = true },
  b => { for (const a of b.asks) a.first = r.pick([null, { salt: fixed(r.below(2)), input: answer({}) }]) },
  b => { for (const a of b.asks) a.input = null },
  b => { b.asks.pop() },
  b => { b.asks.reverse() },
  b => { for (const a of b.asks) a.pays.pop() },
  b => { for (const a of b.asks) a.reads = [] },
  b => { for (const a of b.asks) a.program = fixed(9) },
  b => { for (const a of b.asks) a.at = r.pick([CHEST, r.pick(SIGNERS).principalId]) },
  b => { for (const a of b.asks) a.fuel += r.below(50) },
  b => { b.wants.push({ to: r.pick(SIGNERS).principalId, of: fixed(9), amount: 1n }) },
  b => { b.once.at = r.pick([CHEST, r.pick(SIGNERS).principalId]) },
  b => { b.definitions = [] },
  (_, own) => { own.freezes.push(...own.freezes) },
  b => { b.validUntilMs = BigInt(r.below(4000)) },
])
