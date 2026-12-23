import {
  bytes as cborBytes, onceId, encodeFinding, encodeLedgerCbor, encodeLedgerImport, encodeResourceDescriptor, encodeTransitionIntent, FINDING, fromHex, MAX_PART_BYTES, record, sha256, statementDigest, statementType, toHex, U64_MAX, utf8,
  type Capability, type CapabilitySpec, type ImportedRow, type IntentBody, type ObjectRef, type PredicateTarget, type OwnershipGuard, type ResourceEntry, type SignedStatement, type VersionedObject,
  type Withdrawal,
} from '@chronolog-ledger/core'
import { Bytes32Ty, U64Ty, UnitTy } from '@chronolog-ledger/crl-ref'
import {
  type Cap, accountOf, policyOf, and, buildIntent, capture, credit, deposit, escrow, ESCROW_RELEASE_SCOPE, hold, id, lockEscrow, no, not, or, placeHold, predicate, principalOf, reject, releaseExpired, rules, settleEscrow, signEscrowAgreement, signStatement, approve, office, officeOf, spendTreasury, tx, u256, u64, yes,
  type Drawn, type EscrowAgreement, type Imported, type Judged, type IntentPlan, type NamedUse, type NewOutput, type Signer,
} from '@chronolog-ledger/kit'
import { capability, owned } from '@chronolog-ledger/kit/testing'
import { SourceLedger, type AttestedState, type Carried, type CarryOptions } from './source-ledger.js'
import { alice, bob, bySort, bytesOf, carol, dave, descriptor, encode, fixed, fixtureSigner, genesisObject, LEDGER, random, Scenario, SIGNERS, type Random, type Start, type StepOptions } from './ledger-fixtures.js'

/**
 * The transitions the parity suites run through every engine: each refusal a stage can give beside a
 * transition that differs from it in one thing, escrow, delegated acts, and generated ones.
 */
export const MAX_U256 = 2n ** 256n - 1n
const unitId = (n: number) => sha256(utf8('unit ' + n))
const units = (...ns: number[]) => ns.map(unitId).sort(bySort)
const UNIT = encode({ _unit: true })
const spec = statementType('chronolog-ledger/conformance/note/v1')

/** A predicate that is no part of any feature: accept when the transition has as many outputs as the redeemer says. */
export const counting = predicate(UnitTy, U64Ty, (_datum, count) => rules([tx.outputs.length().eq(count), 7]))
/**
 * A pot that gives away half of what it has at a time, and nothing of anyone else's in the same
 * transition. It is only read, and reads every field a predicate sees of an account.
 */
export const halving = predicate(Bytes32Ty, UnitTy, resource => tx.target.cases({ Withdrawal: i => tx.accounts.at(i).match(reject(20), pot => rules(
  [and(pot.get('resourceId').eq(resource), pot.get('takenOut').add(pot.get('takenOut')).has(twice => pot.get('balance').has(b => twice.le(b)))), 21],
  [tx.accounts.every(x => or(x.get('owner').eq(pot.get('owner')), x.get('takenOut').eq(u256(0n)))), 22],
  [and(pot.get('paidIn').eq(u256(0n)), pot.get('object').has(o => principalOf(o).eq(pot.get('owner')))), 23])) }, reject(20)))
export const gate: Extract<OwnershipGuard, { kind: 'ownedByPredicate' }> = { kind: 'ownedByPredicate', predicateRef: counting.ref, paramsDigest: fixed(8), checkOnInit: true }

/** Alice issues money, art, a capped and a governed resource and holds the capabilities over them; Bob holds gold. */
export function world() {
  const usd = descriptor(alice, 'usd'), art = descriptor(alice, 'art', { kind: 'non-fungible' })
  const capped = descriptor(alice, 'capped', { supplyPolicy: 'capped', maxSupply: 50n })
  const governed = descriptor(alice, 'governed', { policyPredicateRef: counting.ref }), gold = descriptor(bob, 'gold', { supplyPolicy: 'fixed' })
  const cash = (amount: bigint): ResourceEntry => ({ resourceId: usd.resourceId, amount })
  const pieces = (...ns: number[]): ResourceEntry => ({ resourceId: art.resourceId, units: units(...ns) })
  const ids = [usd, art, capped, governed].map(d => d.resourceId).sort(bySort)
  const money = genesisObject('money', { ownership: owned(alice), resources: [cash(100n)] })
  const more = genesisObject('more', { ownership: owned(alice), resources: [cash(50n)] })
  const works = genesisObject('works', { ownership: owned(alice), resources: [pieces(1, 2)] })
  const bar = genesisObject('bar', { ownership: owned(bob), resources: [{ resourceId: gold.resourceId, amount: 10n }] })
  const mint = genesisObject('mint', { ownership: owned(alice), capability: capability(alice, { kind: 'MintCap', resourceIds: ids },
    { delegationDepth: 2, limits: { total: 100n, perTx: 60n, period: null } }) })
  const burn = genesisObject('burn', { ownership: owned(alice), capability: capability(alice, { kind: 'BurnCap', resourceIds: ids }) })
  const note = genesisObject('note', { ownership: { kind: 'immutable' }, datum: encode({ says: 'hello' }) })
  const locked = genesisObject('locked', { ownership: gate, datum: UNIT, resources: [cash(5n)] })
  const genesis = { programs: [escrow, counting.program], resources: [usd, art, capped, governed, gold],
    objects: [money, more, works, bar, mint, burn, note, locked] } satisfies Start
  return { usd, art, capped, governed, gold, cash, pieces, money, more, works, bar, mint, burn, note, locked, genesis }
}
type World = ReturnType<typeof world>
const to = (who: Signer, ...resources: ResourceEntry[]): NewOutput => ({ ownership: owned(who), resources })
/** Alice pays Bob `amount` from the 100 she has. */
const pay = (w: World, ...amounts: bigint[]): IntentPlan => ({ signers: [alice.principalId], inputs: [{ object: w.money }], outputs: amounts.map(n => to(bob, w.cash(n))) })
const into = (who: Signer, ...r: ResourceEntry[]) => credit(who.principalId, ...r)
const statement = (payload: unknown, signers: readonly Signer[], more: Partial<typeof LEDGER> = {}) => signStatement({ ...LEDGER, ...more }, spec, encode(payload), signers)
const times = <T>(n: number, f: (i: number) => T) => Array.from({ length: n }, (_, i) => f(i))
const some = (n: number) => times(n, i => sha256(utf8('some ' + i))).sort(bySort)
const nothing: IntentPlan = { signers: [alice.principalId], outputs: [to(alice)] }

/** Stages 0 to 2: decoding, the intent's shape and bounds, and every signature. */
function syntax(): Scenario[] {
  const w = world(), s = new Scenario('syntax', w.genesis), good = pay(w, 100n)
  const bad = (name: string, code: string, edit: (b: IntentBody) => void, plan: IntentPlan = good) => s.run(name, plan, code, { edit })
  const raw = s.branch('bytes')
  raw.run('a whole transition out of its window', { ...good, validUntilMs: 1n }, 'bounds:invalid_window@1')
  const whole = raw.steps[0]!.intent
  raw.add('cut short', whole.slice(0, -1), [], 'codec:invalid_cbor@0')
  raw.add('with a byte more', Uint8Array.from([...whole, 0]), [], 'codec:invalid_cbor@0')
  raw.add('empty', new Uint8Array(), [], 'codec:invalid_cbor@0')
  raw.add('another value', encode({ body: 1n }), [], 'codec:invalid_cbor@0')
  raw.run('a statement that is none', good, 'codec:invalid_cbor@0', { statements: [encode([])] })

  bad('another log', 'intent:wrong_domain@1', b => { b.logId = fixed(2) })
  bad('another domain', 'intent:wrong_domain@1', b => { b.domainId = 'other' })
  s.run('an output shared in another domain', { ...nothing, outputs: [{ ownership: { kind: 'sharedByPredicate', domainId: 'other',
    predicateRef: counting.ref, paramsDigest: fixed(8) }, datum: UNIT, redeemer: encode(1n) }] }, 'intent:wrong_domain@1')
  s.run('before its window', { ...good, validFromMs: s.now + 1n }, 'bounds:invalid_window@1')
  s.run('after its window', { ...good, validUntilMs: s.now - 1n }, 'bounds:invalid_window@1')

  bad('more outputs than declared', 'bounds:exceeded@1', b => { b.declaredBounds.maxOutputs = 0 })
  bad('a datum longer than declared', 'bounds:exceeded@1', b => { b.declaredBounds.maxDatumBytes = 0 })
  bad('more fuel than the binding has', 'bounds:exceeded@1', b => { b.declaredBounds.maxFuel = s.binding.maxFuel + 1n })
  bad('redeemers over the declared fuel', 'bounds:exceeded@1', b => {
    b.redeemersByTarget = times(2, index => ({ target: { kind: 'input' as const, index }, redeemer: UNIT, fuelLimit: 6n })); b.declaredBounds.maxFuel = 11n })
  bad('33 inputs', 'bounds:exceeded@1', b => { b.consumedInputs = some(33).map(objectId => ({ holder: fixed(1), objectId, version: 0n })) })
  bad('33 references', 'bounds:exceeded@1', b => { b.readOnlyRefs = some(33).map(objectId => ({ kind: 'object', objectRef: { holder: fixed(1), objectId, version: 0n } })) })
  bad('17 statements', 'bounds:exceeded@1', b => { b.readOnlyRefs = some(17).map(digest => ({ kind: 'statement', digest })) })
  bad('9 imports', 'bounds:exceeded@1', b => { b.readOnlyRefs = some(9).map(importId => ({ kind: 'import', importId, target: { kind: 'resourceDelta', index: 0 } })) })
  bad('33 outputs', 'bounds:exceeded@1', b => { b.declaredBounds.maxOutputs = 99; b.proposedOutputs = times(33, () => b.proposedOutputs[0]!) })
  bad('17 deltas', 'bounds:exceeded@1', b => { b.resourceDeltas = times(17, () => ({ entry: w.cash(1n), direction: 'mint', authorizingCapRef: null })) })
  bad('33 uses', 'bounds:exceeded@1', b => {
    b.capabilityUses = times(33, () => ({ capRef: { giver: fixed(1), objectId: fixed(1), version: 0n }, use: { kind: 'spend', inputIndex: 0, resourceId: w.usd.resourceId } })) })
  bad('33 revocations', 'bounds:exceeded@1', b => { b.revocations = some(33).map(id => ({ id, giver: fixed(1) })) })
  bad('9 definitions', 'bounds:exceeded@1', b => { b.definitions = times(9, i => descriptor(alice, 'd' + i)) })
  bad('5 programs', 'bounds:exceeded@1', b => { b.programs = times(5, () => UNIT) })
  bad('17 resources in one output', 'bounds:exceeded@1', b => { b.proposedOutputs[0]!.resources = some(17).map(resourceId => ({ resourceId, amount: 1n })) })
  s.run('17 signers', good, 'bounds:exceeded@1', { tamper: i => ({ body: { ...i.body, requiredSigners: some(17) }, signatures: times(17, () => i.signatures[0]!) }) })

  const both: IntentPlan = { ...good, signers: [alice.principalId, bob.principalId] }, shape = 'intent:malformed_inputs@1'
  s.run('nobody signs and nothing is consumed', { signers: [], outputs: [to(alice)] }, 'once:not_by_its_account@5')
  bad('signers out of order', shape, b => { b.requiredSigners.reverse() }, both)
  bad('a signer twice', shape, b => { b.requiredSigners = [alice.principalId, alice.principalId] })
  s.run('a signature too many', good, shape, { tamper: i => ({ ...i, signatures: [...i.signatures, ...i.signatures] }) })
  s.run('no signature', good, shape, { tamper: i => ({ ...i, signatures: [] }) })
  bad('inputs out of order', shape, b => { b.consumedInputs.reverse() }, { ...good, inputs: [{ object: w.money }, { object: w.more }] })
  bad('an input twice', shape, b => { b.consumedInputs.push(b.consumedInputs[0]!) })
  bad('a statement twice', shape, b => { b.readOnlyRefs = times(2, () => ({ kind: 'statement', digest: fixed(3) })) })
  bad('revocations out of order', shape, b => { b.revocations = some(2).reverse().map(id => ({ id, giver: fixed(1) })) })
  bad('a successor of no input', shape, b => { b.proposedOutputs[0]!.identity = { kind: 'successor', inputIndex: 1 } })
  bad('two successors of one input', shape, b => { for (const o of b.proposedOutputs) o.identity = { kind: 'successor', inputIndex: 0 } }, pay(w, 50n, 50n))
  bad('a datum naming no output', shape, b => { b.proposedOutputs[0]!.datum = encode([{ kind: 'outputOrdinal', index: 1n }]) })
  bad('a datum naming an output and more', shape, b => { b.proposedOutputs[0]!.datum = encode({ kind: 'outputOrdinal', index: 0n, more: 1n }) })
  bad('a datum that outgrows its bound when resolved', 'bounds:exceeded@1', b => {
    b.proposedOutputs[0]!.datum = encode({ kind: 'outputOrdinal', index: 0n }); b.declaredBounds.maxDatumBytes = b.proposedOutputs[0]!.datum.length })
  bad('the successor of the last version', 'object:version_overflow@1', b => {
    b.consumedInputs[0]!.version = U64_MAX; b.proposedOutputs[0]!.identity = { kind: 'successor', inputIndex: 0 } })

  const issue = (name: string, code: string, c: Capability, more: Partial<NewOutput> = {}) =>
    s.run(name, { signers: [alice.principalId], outputs: [{ ownership: owned(alice), capability: c, ...more }] }, code)
  const act = { kind: 'ActCap' as const, grantor: alice.principalId, scope: 'x', targetObjectId: null, boundDigest: null }
  const spend = { kind: 'SpendCap' as const, grantor: alice.principalId, resourceIds: [w.usd.resourceId], allowedRecipients: null }
  const limits = { total: null, perTx: null, period: null }, malformed = 'capability:malformed@1'
  issue('a total of nothing', malformed, capability(alice, act, { limits: { ...limits, total: 0n } }))
  issue('nothing each time', malformed, capability(alice, act, { limits: { ...limits, perTx: 0n } }))
  issue('a period without length', malformed, capability(alice, act, { limits: { ...limits, period: { lengthMs: 0n, amount: 1n } } }))
  issue('nothing each period', malformed, capability(alice, act, { limits: { ...limits, period: { lengthMs: 1n, amount: 0n } } }))
  issue('an act without a scope', malformed, capability(alice, { ...act, scope: '' }))
  issue('a scope of 65 bytes', malformed, capability(alice, { ...act, scope: 'é'.repeat(32) + 'x' }))
  issue('a capability over nothing', malformed, capability(alice, { ...spend, resourceIds: [] }))
  issue('resources out of order', malformed, capability(alice, { ...spend, resourceIds: some(2).reverse() }))
  issue('17 resources', malformed, capability(alice, { ...spend, resourceIds: some(17) }))
  issue('recipients out of order', malformed, capability(alice, { ...spend, allowedRecipients: some(2).reverse() }))
  issue('17 recipients', malformed, capability(alice, { ...spend, allowedRecipients: some(17) }))
  issue('nine ancestors', malformed, capability(alice, act, { lineage: some(9) }))
  issue('a capability that carries value', 'capability:carries_value@1', capability(alice, act), { resources: [w.cash(1n)] })

  const once = { id: onceId(null, new Uint8Array(28).fill(77)) }, cross = [{ ...to(bob, w.cash(100n)), datum: encode([{ kind: 'outputOrdinal', index: 1n }]) }, to(bob)]
  s.run('in its window, with a datum naming its other output', { ...good, once, outputs: cross, validFromMs: s.now, validUntilMs: s.now + 10n })
  s.run('the same again', { ...good, once, outputs: cross, validFromMs: s.now - 1n, validUntilMs: s.now + 9n }, 'once:done@1')
  s.run('another transition under the same id', { ...nothing, once }, 'once:done@1')
  s.run('the same id of another signer', { signers: [bob.principalId], once, outputs: [to(bob)] })
  const twice = { ...nothing, once: { id: onceId(null, new Uint8Array(28).fill(78)) } }
  s.run('a transition that consumes nothing', twice)
  s.run('the same plan with one signer more', { ...twice, signers: both.signers }, 'once:done@1')
  s.run('and again', twice, 'once:done@1')

  const a = new Scenario('signatures', w.genesis, { revoked: [dave.principalId] })
  const flip = (x: Uint8Array) => Uint8Array.from(x, (v, i) => i === 5 ? v ^ 1 : v)
  a.run('another authority cut', good, 'auth:authority_cut_mismatch@2', { edit: b => { b.authorityCutMs = 2n } })
  a.run('without the signer\'s key', good, 'auth:unknown_principal@2', { keys: [bob.publicKey] })
  a.run('a revoked signer', { ...good, signers: [alice.principalId, dave.principalId] }, 'auth:revoked@2')
  a.run('a changed signature', good, 'auth:invalid_signature@2', { tamper: i => ({ ...i, signatures: i.signatures.map(flip) }) })
  a.run('the signature of another transition', good, 'auth:invalid_signature@2', { tamper: i => ({ ...i, signatures: a.signed(pay(w, 99n)).signatures }) })
  const st = statement(['yes'], [alice, bob]), mismatch = 'statement:mismatch@2'
  const says = (name: string, code: string, x: SignedStatement) => a.run(name, { ...good, statements: [x] }, code)
  a.run('a statement not carried', { ...good, statements: [st] }, mismatch, { statements: [] })
  a.run('a statement not named', good, mismatch, { statements: [st] })
  a.run('another statement than named', { ...good, statements: [st] }, mismatch, { statements: [statement(['no'], [alice, bob])] })
  says('a statement for another domain', 'statement:wrong_domain@2', statement(['yes'], [alice], { domainId: 'other' }))
  says('a statement for another log', 'statement:wrong_domain@2', statement(['yes'], [alice], { logId: fixed(2) }))
  says('a statement of a later authority', 'statement:future_authority@2', statement(['yes'], [alice], { authorityCutMs: 2n }))
  says('a statement nobody signs', 'statement:malformed@2', statement(['yes'], []))
  const found = (payload: unknown, signers: Signer[] = []) => signStatement(LEDGER, FINDING, encode(payload), signers), finds = (name: string, code: string, x: SignedStatement, evidence: Uint8Array[]) =>
    a.run(name, { ...good, statements: [x] }, code, { evidence })
  finds('a finding somebody signs', 'statement:malformed@2', found(['yes'], [alice]), [UNIT])
  finds('a finding with nothing to show it', 'finding:mismatch@5', found(['yes']), [])
  finds('evidence for nothing', 'finding:mismatch@5', st, [UNIT])
  finds('a finding that is none', 'finding:not_found@5', found(['yes']), [UNIT])
  says('a statement short of a signature', 'statement:malformed@2', { ...st, signatures: st.signatures.slice(1) })
  says('a statement of 4097 bytes', 'statement:malformed@2', statement('x'.repeat(4094), [alice]))
  const turned = { ...st.core, signers: [...st.core.signers].reverse() }
  says('a statement with its signers out of order', 'statement:malformed@2', { core: turned,
    signatures: turned.signers.map(p => SIGNERS.find(x => toHex(x.principalId) === toHex(p))!.sign(statementDigest(turned))) })
  says('a statement with a changed signature', 'auth:invalid_signature@2', { ...st, signatures: st.signatures.map(flip) })
  says('a statement of a revoked principal', 'auth:revoked@2', statement(['yes'], [dave]))
  a.run('a statement whose signer has no key here', { ...good, statements: [st] }, 'auth:unknown_principal@2', { keys: [alice.publicKey] })
  a.run('two statements', { ...good, statements: [st, statement(['before'], [carol])] })
  return [raw, s, a]
}

/** Stage 3 without capabilities: what a transition reads, consumes and defines. */
function references(): Scenario[] {
  const w = world(), s = new Scenario('references', w.genesis), good = pay(w, 100n)
  s.run('a version that is not live', good, 'object:not_found@3', { edit: b => { b.consumedInputs[0]!.version = 1n } })
  s.run('no such object', good, 'object:not_found@3', { edit: b => { b.consumedInputs[0]!.objectId = fixed(99) } })
  s.run('no such reference', { ...good, refs: [{ ...w.note, objectId: fixed(99) }] }, 'object:not_found@3')
  s.run('an input also referenced', { ...good, refs: [w.money] }, 'intent:malformed_inputs@3')
  s.run('a reference twice', { ...good, refs: [w.note, w.note] }, 'intent:malformed_inputs@3')
  s.run('an import the fact does not carry', good, 'import:mismatch@3', { edit: b => { b.readOnlyRefs = [{ kind: 'import', importId: fixed(5), target: { kind: 'input', index: 0 } }] } })
  s.run('an immutable object consumed', { ...nothing, inputs: [{ object: w.note }] }, 'object:immutable_consumed@3')
  s.run('an immutable successor', { ...good, outputs: [{ ownership: { kind: 'immutable' }, successorOf: w.money, resources: [w.cash(100n)] }] }, 'object:invalid_version@3')
  s.run('another\'s object', { ...good, signers: [bob.principalId] }, 'auth:missing_owner_signature@3')
  s.run('another\'s capability', { signers: [bob.principalId], inputs: [{ object: w.mint }] }, 'auth:missing_owner_signature@3')
  s.run('a payout allocated to an input nothing guards', { ...good, outputs: [{ ...to(bob, w.cash(100n)), allocatedTo: w.money }] }, 'intent:bad_allocation@3')
  s.run('a payout allocated to no input', good, 'intent:bad_allocation@3', { edit: b => { b.proposedOutputs[0]!.allocatedTo = 1 } })
  const unknown: OwnershipGuard = { kind: 'ownedByPredicate', predicateRef: ['cas', fixed(7)], paramsDigest: fixed(8), checkOnInit: false }
  s.run('an output under a program the ledger lacks', { ...good, outputs: [{ ownership: unknown, resources: [w.cash(100n)] }] }, 'predicate:unknown_program@3')
  s.run('a program where the binding is closed', { ...nothing, programs: [counting.program] }, 'predicate:programs_closed@3')

  const define = (name: string, code: string, d: ReturnType<typeof descriptor>, by = alice) => s.run(name, { signers: [by.principalId], definitions: [d] }, code)
  const euro = descriptor(bob, 'euro'), invalid = 'resource:invalid_descriptor@3'
  define('capped without a cap', invalid, { ...euro, supplyPolicy: 'capped' }, bob)
  define('a cap without capped', invalid, { ...euro, maxSupply: 1n }, bob)
  define('units with decimals', invalid, { ...euro, kind: 'non-fungible', displayDecimals: 2 }, bob)
  define('a supply for a predicate to decide, and no predicate', invalid, { ...euro, supplyPolicy: 'predicate-controlled' }, bob)
  define('of another log', invalid, { ...euro, originLogId: fixed(2) }, bob)
  define('of another domain', invalid, { ...euro, originDomainId: 'other' }, bob)
  define('not signed by its issuer', 'resource:issuer_unsigned@3', euro)
  define('defined before', 'resource:already_defined@3', w.usd)
  s.run('defined twice', { signers: [bob.principalId], definitions: [euro, euro] }, 'resource:already_defined@3')
  define('under a program the ledger lacks', 'predicate:unknown_program@3', { ...euro, policyPredicateRef: ['cas', fixed(7)] }, bob)
  s.run('a definition with its first supply', { signers: [bob.principalId], definitions: [euro],
    deltas: [{ entry: { resourceId: euro.resourceId, amount: 5n }, direction: 'mint', capability: null }], outputs: [to(bob, { resourceId: euro.resourceId, amount: 5n })] })
  define('defined by the transition before', 'resource:already_defined@3', euro, bob)
  const [next] = s.run('a successor', { ...good, outputs: [{ ...to(alice, w.cash(100n)), successorOf: w.money }] })
  s.run('its predecessor', good, 'object:already_consumed@3')
  s.run('its predecessor as a reference', { ...nothing, refs: [w.money] }, 'object:not_found@3')
  s.run('the successor', { ...good, inputs: [{ object: next! }] })
  s.run('the successor again', { ...good, inputs: [{ object: next! }], outputs: [to(carol, w.cash(100n))] }, 'object:already_consumed@3')

  const open = new Scenario('open to programs', { ...w.genesis, programs: [counting.program], objects: [w.money] }, { programs: 'open' })
  open.run('no program', nothing, 'predicate:invalid_program@3', { edit: b => { b.programs = [encode([1n, 2n])] } })
  const box: NewOutput = { ownership: { ...gate, predicateRef: counting.ref }, datum: UNIT, redeemer: encode(1n), resources: [w.cash(100n)] }
  const other = predicate(UnitTy, U64Ty, (_d, count) => rules([tx.outputs.length().lt(count), 8]))
  const [kept] = open.run('a program and an object under it', { ...good, programs: [other.program],
    outputs: [{ ...box, ownership: { ...gate, predicateRef: other.ref }, redeemer: encode(2n) }] })
  open.run('refused by the program that came with it', { signers: [], inputs: [{ object: kept!, redeemer: encode(1n) }], outputs: [to(dave, w.cash(100n))] }, 'predicate:rejected(8)@5')
  open.run('accepted by it', { signers: [], inputs: [{ object: kept!, redeemer: encode(2n) }], outputs: [to(dave, w.cash(100n))] })

  // GV-06: Alice's key is withdrawn at a later authority cut
  const cuts = new Scenario('authority cuts', w.genesis), at2 = (b: IntentBody) => { b.authorityCutMs = 2n }
  const [rest] = cuts.run('at the first cut', { ...good, outputs: [{ ...to(alice, w.cash(30n)), successorOf: w.money }, to(bob, w.cash(70n))] })
  const spend: IntentPlan = { signers: [alice.principalId], inputs: [{ object: rest! }], outputs: [to(bob, w.cash(30n))] }
  cuts.run('at the second, without her key', spend, 'auth:unknown_principal@2', { edit: at2, binding: { cut: 2n }, keys: [bob.publicKey] })
  cuts.run('at the second, revoked', spend, 'auth:revoked@2', { edit: at2, binding: { cut: 2n, revoked: [alice.principalId] } })
  cuts.run('naming the second at the first', spend, 'auth:authority_cut_mismatch@2', { edit: at2 })
  cuts.run('at the second, with her key', spend, 'accepted', { edit: at2, binding: { cut: 2n } })
  return [s, open, cuts]
}

/** Stages 3 and 4 for capabilities: holding, limits, delegation and revocation. */
function capabilities(): Scenario[] {
  const w = world(), s = new Scenario('capabilities', w.genesis), usd = w.usd.resourceId
  const mintTo = (who: Signer, cap: VersionedObject, ...amounts: bigint[]): IntentPlan => ({ signers: [who.principalId], refs: [cap],
    deltas: amounts.map(n => ({ entry: w.cash(n), direction: 'mint' as const, capability: cap })), outputs: amounts.map(n => to(who, w.cash(n))) })
  const none = { total: null, perTx: null, period: null }, exceeded = 'capability:quantitative_exceeded@3'
  s.run('a mint without a capability', { ...mintTo(alice, w.mint, 1n), deltas: [{ entry: w.cash(1n), direction: 'mint', capability: null }] }, 'capability:not_found@3')
  // As if a capability of this giver's
  const taken = (o: VersionedObject, giver = alice): VersionedObject => ({ ...o, capability: { ...w.mint.capability!, giver: giver.principalId } })
  s.run('a mint by an object that is none', { ...mintTo(alice, taken(w.money), 1n) }, 'capability:not_found@3')
  s.run('a mint by a capability of another giver', { ...mintTo(alice, taken(w.mint, bob), 1n) }, 'capability:not_found@3')
  s.run('a mint by a capability not read', { ...mintTo(alice, w.mint, 1n), refs: [] }, 'capability:not_found@3')
  s.run('a mint by a capability to burn', mintTo(alice, w.burn, 1n), 'capability:scope_violation@3')
  s.run('a mint of a resource it does not name', { ...mintTo(alice, w.mint), deltas: [{ entry: { resourceId: w.gold.resourceId, amount: 1n }, direction: 'mint', capability: w.mint }] },
    'capability:scope_violation@3')
  s.run('a mint of nothing', mintTo(alice, w.mint, 0n), 'capability:zero_amount@3')
  s.run('by someone who does not hold it', mintTo(bob, w.mint, 1n), 'capability:not_held@3')
  s.run('over the limit for one transition', mintTo(alice, w.mint, 61n), exceeded)
  s.run('over it in two parts', mintTo(alice, w.mint, 30n, 31n), exceeded)
  s.run('at the limit', mintTo(alice, w.mint, 60n))
  s.run('over the total', mintTo(alice, w.mint, 41n), exceeded)

  const child = (parent: VersionedObject, holder: Signer, more: Partial<Capability> = {}): NewOutput => ({ ownership: owned(holder), capability: {
    ...parent.capability!, limits: none, delegationDepth: parent.capability!.delegationDepth - 1, lineage: [...parent.capability!.lineage, parent.objectId], ...more } })
  const delegate = (name: string, expected: string, out: NewOutput, by = alice, refs = [w.mint]) => s.run(name, { signers: [by.principalId], refs, outputs: [out] }, expected)
  const wide = 'capability:not_attenuated@4'
  delegate('delegated by someone else', 'capability:not_held@4', child(w.mint, bob), bob)
  delegate('delegated without reading the parent', 'capability:not_found@4', child(w.mint, bob), alice, [])
  delegate('as deep as the parent', wide, child(w.mint, bob, { delegationDepth: 2 }))
  delegate('of another kind', wide, child(w.mint, bob, { spec: { kind: 'BurnCap', resourceIds: [usd] } }))
  delegate('over another resource', wide, child(w.mint, bob, { spec: { kind: 'MintCap', resourceIds: [w.gold.resourceId] } }))
  delegate('with a lineage that skips', wide, child(w.mint, bob, { lineage: [fixed(5), w.mint.objectId] }))
  delegate('of another giver', wide, child(w.mint, bob, { giver: bob.principalId }))
  delegate('from no parent', 'capability:not_issuable@4', child(w.mint, bob, { lineage: [] }))
  const [given] = delegate('delegated', 'accepted', child(w.mint, bob, { spec: { kind: 'MintCap', resourceIds: [usd] } })) as [VersionedObject]
  s.run('over the parent\'s total', mintTo(bob, given, 41n), exceeded)
  s.run('a child\'s use', mintTo(bob, given, 10n))
  s.run('the parent after its child', mintTo(alice, w.mint, 31n), exceeded)
  const [deep] = delegate('delegated again', 'accepted', child(given, carol, { limits: { ...none, total: 5n } }), bob, [given]) as [VersionedObject]
  delegate('deeper than allowed', wide, child(deep, dave, { delegationDepth: 0 }), carol, [deep])
  s.run('over the grandchild\'s own total', mintTo(carol, deep, 6n), exceeded)
  s.run('the grandchild\'s use', mintTo(carol, deep, 5n))
  const revoke = (by: Signer, ...what: VersionedObject[]): IntentPlan => ({ signers: [by.principalId], revoke: what })
  s.run('revoked by its holder', revoke(carol, deep), 'capability:revoker_unsigned@3')
  s.run('revoked where there is none', revoke(alice, taken(w.money)), 'capability:not_found@3')
  s.run('revoked as of another giver', revoke(alice, taken(deep, bob)), 'capability:not_found@3')
  s.run('revoked and used at once', { ...mintTo(carol, deep, 1n), signers: [bob.principalId, carol.principalId], revoke: [deep] }, 'capability:revoked@3')
  const byBob = s.branch('revoked by its delegator')
  byBob.run('the middle of a line cannot be revoked by its holder alone', revoke(bob, given), 'capability:revoker_unsigned@3')
  byBob.run('revoked', revoke(bob, deep))
  byBob.run('its parent still works', mintTo(bob, given, 1n))
  s.run('revoked from the top', revoke(alice, given))
  s.run('used after', mintTo(bob, given, 1n), 'capability:revoked@3')
  s.run('used below', mintTo(carol, deep, 1n), 'capability:revoked@3')
  s.run('revoked twice', revoke(alice, given), 'capability:revoked@3')
  delegate('delegated after', 'capability:revoked@4', child(given, dave), bob, [given])

  const move = (c: Capability): IntentPlan => ({ signers: [alice.principalId], inputs: [{ object: w.mint }], outputs: [{ ownership: owned(bob), successorOf: w.mint, capability: c }] })
  s.run('moved and widened', move({ ...w.mint.capability!, limits: none }), 'capability:successor_mismatch@4')
  s.run('a capability made of money', { ...pay(w), outputs: [to(alice, w.cash(100n)), { ownership: owned(alice), successorOf: w.money, capability: w.mint.capability }] }, 'capability:successor_mismatch@4')
  const [moved] = s.run('moved', move(w.mint.capability!))
  s.run('what is left of it, by its new holder', mintTo(bob, moved!, 26n), exceeded)
  s.run('all that is left of it', mintTo(bob, moved!, 25n))

  // Roots, and the uses that name an input
  const p = new Scenario('spending', w.genesis), spend = { kind: 'SpendCap' as const, grantor: alice.principalId, resourceIds: [usd], allowedRecipients: [carol.principalId] }
  const grant = (name: string, by: Signer, c: Capability, expected = 'accepted') => p.run(name, { signers: [by.principalId], outputs: [{ ownership: owned(bob), capability: c }] }, expected)[0]!
  grant('granted by someone else', bob, capability(alice, spend), 'capability:grantor_unsigned@4')
  grant('a mint of what others defined', alice, capability(alice, { kind: 'MintCap', resourceIds: [usd] }), 'capability:not_issuable@4')
  p.run('granted under another giver', { signers: [alice.principalId], outputs: [{ ownership: owned(bob), capability: { ...capability(alice, spend), giver: bob.principalId } }] }, 'capability:malformed@4')
  const silver = descriptor(bob, 'silver', { supplyPolicy: 'fixed' }), minted = descriptor(bob, 'silver', { supplyPolicy: 'capability-controlled' }), over = (d: typeof silver): NewOutput => ({ ownership: owned(bob), capability: capability(bob, { kind: 'MintCap', resourceIds: [d.resourceId] }) })
  p.run('a mint of a fixed supply', { signers: [bob.principalId], definitions: [silver], outputs: [over(silver)] }, 'capability:not_issuable@4')
  p.run('a mint of a new resource', { signers: [bob.principalId], definitions: [minted], outputs: [over(minted)] })
  const cap = grant('granted', alice, capability(alice, spend, { delegationDepth: 1 }))
  const use = (c: VersionedObject): NamedUse => ({ capability: c, spend: w.money, resourceId: usd })
  const spending = (c: VersionedObject, who: Signer, uses = [use(c)]): IntentPlan => ({ signers: [bob.principalId], inputs: [{ object: w.money }], refs: [c], uses, outputs: [to(who, w.cash(100n))] })
  p.run('spent without naming it', spending(cap, carol, []), 'auth:missing_owner_signature@3')
  p.run('spent to someone it does not allow', spending(cap, bob), 'capability:scope_violation@3')
  p.run('spent by someone else', { ...spending(cap, carol), signers: [dave.principalId] }, 'capability:not_held@3')
  p.run('named twice', spending(cap, carol, [use(cap), use(cap)]), 'capability:unneeded_use@3')
  p.run('named though the owner signs', { ...spending(cap, carol), signers: [alice.principalId, bob.principalId] }, 'capability:unneeded_use@3')
  p.run('for a mint beside it', { ...spending(cap, carol), signers: [bob.principalId, carol.principalId], refs: [cap, w.mint],
    deltas: [{ entry: w.cash(1n), direction: 'mint', capability: w.mint }] }, 'capability:scope_violation@3')
  p.run('a capability to mint, for spending', spending(w.mint, carol), 'capability:scope_violation@3')
  const narrower = (c: Partial<Capability>): IntentPlan => ({ signers: [bob.principalId], refs: [cap], outputs: [{ ownership: owned(dave), capability: { ...cap.capability!, delegationDepth: 0, lineage: [cap.objectId], ...c } }] })
  p.run('delegated to more recipients', narrower({ spec: { ...spend, allowedRecipients: null } }), wide)
  p.run('delegated for another grantor', narrower({ spec: { ...spend, grantor: bob.principalId } }), wide)
  p.run('delegated to fewer', narrower({ spec: { ...spend, allowedRecipients: [] } }))
  const timed = (more: Partial<Capability>, name: string) => grant(name, alice, capability(alice, spend, more))
  const bound = { validFromMs: null, expiresAtMs: null, expiresAtAuthorityCutMs: null }, expired = 'capability:expired@3'
  p.run('not valid yet', spending(timed({ temporalBound: { ...bound, validFromMs: 5000n } }, 'for later'), carol), expired)
  p.run('no longer valid', spending(timed({ temporalBound: { ...bound, expiresAtMs: 1000n } }, 'for before'), carol), expired)
  const earlier = timed({ temporalBound: { ...bound, expiresAtAuthorityCutMs: 0n } }, 'for an earlier authority'), later = p.branch('under a later authority')
  later.run('past its authority cut', spending(earlier, carol), expired, { edit: b => { b.authorityCutMs = 1n }, binding: { cut: 1n } })
  p.run('before the authority it asks for', spending(timed({ minAuthorityCutMs: 2n }, 'for a later authority'), carol), 'capability:stale_authority@3')
  const bounded = timed({ temporalBound: { ...bound, expiresAtMs: 5000n }, delegationDepth: 1 }, 'for a while')
  p.run('delegated for longer', { signers: [bob.principalId], refs: [bounded], outputs: [child(bounded, dave, { temporalBound: bound })] }, wide)
  p.run('spent as allowed', spending(cap, carol))

  // A limit per period: later periods close earlier ones
  const token = descriptor(bob, 'token'), entry = (n: bigint): ResourceEntry => ({ resourceId: token.resourceId, amount: n })
  const t = new Scenario('periods', { ...w.genesis, resources: [token], objects: [genesisObject('monthly', { ownership: owned(bob), capability: capability(bob,
    { kind: 'MintCap', resourceIds: [token.resourceId] }, { limits: { total: 250n, perTx: null, period: { lengthMs: 1000n, amount: 100n } } }) })] })
  const monthly = t.genesis.objects![0]!
  const issue = (n: bigint): IntentPlan => ({ signers: [bob.principalId], refs: [monthly],
    deltas: [{ entry: entry(n), direction: 'mint', capability: monthly }], outputs: [to(bob, entry(n))] })
  t.run('all of a period', issue(100n), 'accepted', { time: 1998n })
  t.run('more in it', issue(1n), exceeded, { time: 1999n })
  t.run('the next period', issue(100n), 'accepted', { time: 2000n })
  t.run('dated back into the one before', issue(1n), 'capability:period_closed@3', { time: 1999n })
  t.run('over the total in a later one', issue(51n), exceeded, { time: 9000n })
  t.run('the rest of the total', issue(50n), 'accepted', { time: 9000n })
  return [s, byBob, p, later, t]
}

/** Stage 4: amounts, units and supply. */
function conservation(): Scenario[] {
  const w = world(), s = new Scenario('conservation', w.genesis), good = pay(w, 100n), signers = [alice.principalId]
  const entry = (d: { resourceId: Uint8Array }, amount: bigint): ResourceEntry => ({ resourceId: d.resourceId, amount })
  const gives = (...resources: ResourceEntry[]): IntentPlan => ({ ...good, outputs: [to(bob, ...resources)] })
  s.run('less out than in', pay(w, 99n), 'conservation:mismatch@4')
  s.run('more out than in', pay(w, 100n, 1n), 'conservation:mismatch@4')
  s.run('an amount of nothing', pay(w, 100n, 0n), 'conservation:zero_dust@4')
  s.run('one resource twice', gives(w.cash(50n), w.cash(50n)), 'conservation:duplicate_resource@4')
  s.run('resources out of order', { ...gives(w.cash(100n), w.pieces(1)) }, 'conservation:unsorted_resources@4', { edit: b => { b.proposedOutputs[0]!.resources.reverse() } })
  // What is moved was made once, so nobody looks up what it is
  s.run('a resource nobody defined', gives({ resourceId: fixed(9), amount: 100n }), 'conservation:mismatch@4')
  s.run('an amount of units', gives(entry(w.art, 2n)), 'conservation:mismatch@4')
  s.run('units of an amount', gives({ resourceId: w.usd.resourceId, units: units(1) }), 'conservation:mismatch@4')
  s.run('sums over 2^256', pay(w, MAX_U256, 1n), 'conservation:u256_overflow@4')
  const art = (...out: ResourceEntry[]): IntentPlan => ({ signers, inputs: [{ object: w.works }], outputs: out.map(r => to(bob, r)) })
  s.run('no units', art({ resourceId: w.art.resourceId, units: [] }), 'conservation:zero_dust@4')
  s.run('units out of order', art({ resourceId: w.art.resourceId, units: units(1, 2).reverse() }), 'conservation:unsorted_units@4')
  s.run('17 units', art(w.pieces(...times(17, i => i))), 'conservation:unsorted_units@4')
  s.run('a unit twice', art(w.pieces(1, 2), w.pieces(2)), 'conservation:duplicate_unit@4')
  s.run('another unit', art(w.pieces(1, 3)), 'conservation:mismatch@4')
  s.run('a unit lost', art(w.pieces(1)), 'conservation:mismatch@4')
  const mint = (r: ResourceEntry, more: Partial<IntentPlan> = {}): IntentPlan => ({ signers, refs: [w.mint], deltas: [{ entry: r, direction: 'mint', capability: w.mint }], outputs: [to(alice, r)], ...more })
  s.run('over the cap', mint(entry(w.capped, 51n)), 'conservation:cap_exceeded@4')
  s.run('at the cap', mint(entry(w.capped, 50n)))
  s.run('minted as an amount, and has units', mint(entry(w.art, 2n)), 'conservation:wrong_kind@4')
  s.run('minted in units, and has amounts', mint({ resourceId: w.usd.resourceId, units: units(1) }), 'conservation:wrong_kind@4')
  s.run('a unit that exists', mint(w.pieces(1)), 'conservation:unit_already_minted@4')
  const [third] = s.run('a new unit', mint(w.pieces(3)))
  s.run('more burned than there is', { signers, inputs: [{ object: w.money }], refs: [w.burn], deltas: [{ entry: w.cash(156n), direction: 'burn', capability: w.burn }] }, 'conservation:mismatch@4')
  s.run('burned', { signers, inputs: [{ object: third! }], refs: [w.burn], deltas: [{ entry: w.pieces(3), direction: 'burn', capability: w.burn }] })
  s.run('a unit that was burned', mint(w.pieces(3)), 'conservation:unit_already_minted@4')
  s.run('split in two', art(w.pieces(2), w.pieces(1)))
  s.run('burned and minted at once', { signers, inputs: [{ object: w.money }], refs: [w.burn, w.mint], deltas: [{ entry: w.cash(40n), direction: 'burn', capability: w.burn },
    { entry: w.cash(10n), direction: 'mint', capability: w.mint }], outputs: [to(bob, w.cash(70n))] })
  const press = genesisObject('press', { ownership: owned(alice), capability: capability(alice, { kind: 'MintCap', resourceIds: [w.usd.resourceId] }) }), most = 2n ** 128n - 1n
  const all = new Scenario('conservation, as much as there can be', { resources: [w.usd], objects: [press, w.money] })
  const print = (n: bigint): IntentPlan => ({ signers, refs: [press], deltas: [{ entry: w.cash(n), direction: 'mint', capability: press }], outputs: [to(alice, w.cash(n))] })
  all.run('one more than any number', print(most + 1n), 'conservation:supply_too_large@4')
  all.run('one too many with what there is', print(most - 99n), 'conservation:supply_too_large@4')
  all.run('all there can be', print(most - 100n))
  all.run('and one', print(1n), 'conservation:supply_too_large@4')
  return [s, all]
}

const account = (who: Signer, d: { resourceId: Uint8Array }, amount: bigint): Withdrawal => ({ principalId: who.principalId, resourceId: d.resourceId, amount })
/** The world with accounts: Alice has 100 usd and Carol 20, Bob 7 gold. */
export function bank() {
  const w = world()
  return { ...w, genesis: { ...w.genesis, accounts: [account(alice, w.usd, 100n), account(carol, w.usd, 20n), account(bob, w.gold, 7n)] } }
}
/** Accounts: what a withdrawal and a payment may be, who may withdraw, and what is left. */
function accounts(): Scenario[] {
  const w = bank(), s = new Scenario('accounts', w.genesis), malformed = 'account:malformed@1'
  const send = (n: bigint, from = alice, who = bob): IntentPlan =>
    ({ signers: [from.principalId], withdrawals: [account(from, w.usd, n)], outputs: [into(who, w.cash(n))] })
  const gold = (n: bigint): ResourceEntry => ({ resourceId: w.gold.resourceId, amount: n })
  const paying = (name: string, o: Partial<NewOutput>, code = malformed) => s.run(name, { ...send(10n), outputs: [{ ...into(bob, w.cash(10n)), ...o }] }, code)
  s.run('33 withdrawals', send(1n), 'bounds:exceeded@1', { edit: b => { b.withdrawals = some(33).map(principalId => ({ ...b.withdrawals[0]!, principalId })) } })
  s.run('a withdrawal of nothing', send(0n), malformed)
  s.run('an account twice', { ...send(20n), withdrawals: [account(alice, w.usd, 10n), account(alice, w.usd, 10n)] }, malformed)
  s.run('accounts out of order', { ...send(10n), signers: [alice.principalId, bob.principalId], withdrawals: [account(alice, w.usd, 10n), account(bob, w.gold, 1n)] }, malformed,
    { edit: b => { b.withdrawals.reverse() } })
  s.run('resources of one owner out of order', { ...send(10n), withdrawals: [account(alice, w.usd, 10n), account(alice, w.gold, 1n)] }, malformed, { edit: b => { b.withdrawals.reverse() } })
  paying('a payment with a datum', { datum: UNIT })
  paying('a payment of nothing', { resources: [] })
  paying('a payment of units', { resources: [w.pieces(1)] })
  paying('a payment to nobody', { ownership: { kind: 'immutable' } })
  paying('a payment to a predicate', { ownership: { ...gate, checkOnInit: false } })
  paying('a payment with a capability', { capability: capability(alice,{ kind: 'ActCap', grantor: alice.principalId, scope: 'x', targetObjectId: null, boundDigest: null }) })
  s.run('a datum naming a payment', { ...send(10n), outputs: [{ ...to(bob), datum: encode([{ kind: 'outputOrdinal', index: 1n }]) }, into(bob, w.cash(10n))] }, 'intent:malformed_inputs@1')
  s.run('a withdrawal nobody signs', { ...send(10n), signers: [] }, 'auth:missing_owner_signature@3')
  s.run('from another\'s account', { ...send(10n), signers: [bob.principalId] }, 'auth:missing_owner_signature@3')
  s.run('one of two owners signs', { ...send(10n), withdrawals: [account(alice, w.usd, 9n), account(carol, w.usd, 1n)] }, 'auth:missing_owner_signature@3')

  s.run('less paid than withdrawn', { ...send(10n), outputs: [into(bob, w.cash(9n))] }, 'conservation:mismatch@4')
  s.run('more paid than withdrawn', { ...send(10n), outputs: [into(bob, w.cash(10n)), into(alice, w.cash(1n))] }, 'conservation:mismatch@4')
  s.run('paid from nothing', { ...send(10n), withdrawals: [] }, 'conservation:mismatch@4')
  s.run('a resource nobody defined', { ...send(10n), withdrawals: [account(alice, { resourceId: fixed(9) }, 10n)] }, 'conservation:mismatch@4')
  s.run('an amount of units', { ...send(10n), withdrawals: [account(alice, w.art, 10n)] }, 'conservation:mismatch@4')
  s.run('sums over 2^256', { ...send(MAX_U256), inputs: [{ object: w.money }] }, 'conservation:u256_overflow@4')
  s.run('more than there is', send(101n), 'account:insufficient@4')
  s.run('from an account that never was', send(1n, dave), 'account:insufficient@4')
  s.run('spending what it pays in', { ...send(101n), outputs: [into(alice, w.cash(101n))] }, 'account:insufficient@4')
  s.run('spending what a coin pays in', { ...send(150n), inputs: [{ object: w.money }], outputs: [into(alice, w.cash(100n)), to(bob, w.cash(150n))] }, 'account:insufficient@4')

  const first = { ...send(30n), once: { id: onceId(null, new Uint8Array(28)) } }
  s.run('a payment', first)
  s.run('the same again', first, 'once:done@1')
  s.run('another under its id', { ...send(31n), once: first.once }, 'once:done@1')
  s.run('two payments to one account', { ...send(10n), outputs: [into(bob, w.cash(4n)), into(bob, w.cash(6n))] })
  s.run('out and back in', { ...send(60n), outputs: [into(alice, w.cash(60n))] })
  s.run('all of it, and no row left', send(60n))
  s.run('one more', send(1n), 'account:insufficient@4')
  s.run('a coin into an account', deposit(w.money, alice.principalId, dave.principalId))
  s.run('an account into a coin beside a payment', { ...send(100n, dave), outputs: [to(bob, w.cash(70n)), into(alice, w.cash(30n))] })
  s.run('two owners trade', { signers: [bob.principalId, carol.principalId], withdrawals: [account(bob, w.gold, 7n), account(carol, w.usd, 20n)],
    outputs: [into(bob, w.cash(20n)), into(carol, gold(7n))] })
  s.run('minted into an account', { signers: [alice.principalId], refs: [w.mint], deltas: [{ entry: w.cash(5n), direction: 'mint', capability: w.mint }], outputs: [into(carol, w.cash(5n))] })
  s.run('burned from one', { signers: [alice.principalId], refs: [w.burn], withdrawals: [account(alice, w.usd, 30n)],
    deltas: [{ entry: w.cash(30n), direction: 'burn', capability: w.burn }] })
  s.run('its own first supply, paid in', { signers: [dave.principalId], definitions: [descriptor(dave, 'points')], deltas: [{ entry: { resourceId: descriptor(dave, 'points').resourceId, amount: 3n },
    direction: 'mint', capability: null }], outputs: [into(dave, { resourceId: descriptor(dave, 'points').resourceId, amount: 3n })] })

  const m = new Scenario('allowances', { ...w.genesis, accounts: [...w.genesis.accounts, account(alice, w.gold, 50n)] })
  const none = { total: null, perTx: null, period: null }, exceeded = 'capability:quantitative_exceeded@3', ids = [w.usd.resourceId, w.gold.resourceId].sort(bySort)
  const allow = (name: string, more: Partial<Capability>, spec: Partial<Extract<CapabilitySpec, { kind: 'SpendCap' }>> = {}, by = alice) => m.run(name, { signers: [by.principalId],
    outputs: [{ ownership: owned(bob), capability: capability(by,{ kind: 'SpendCap', grantor: by.principalId, resourceIds: ids, allowedRecipients: null, ...spec }, more) }] })[0]!
  const cap = allow('granted', { delegationDepth: 1, limits: { total: 60n, perTx: 40n, period: { lengthMs: 1000n, amount: 45n } } }, { allowedRecipients: [carol.principalId] })
  const draw = (c: VersionedObject, n: bigint, more: Partial<IntentPlan> = {}, by = bob): IntentPlan => ({ ...send(n, alice, carol), signers: [by.principalId], refs: [c],
    uses: [{ capability: c, withdraw: alice.principalId, resourceId: w.usd.resourceId }], ...more })
  m.run('without naming it', draw(cap, 5n, { uses: [] }), 'auth:missing_owner_signature@3')
  m.run('named twice', draw(cap, 5n, { uses: [...draw(cap, 5n).uses!, ...draw(cap, 5n).uses!] }), 'capability:unneeded_use@3')
  m.run('named though the owner signs', draw(cap, 5n, { signers: [alice.principalId, bob.principalId] }), 'capability:unneeded_use@3')
  m.run('for a withdrawal that is not there', draw(cap, 5n), 'capability:unneeded_use@3', { edit: b => { const { use } = b.capabilityUses[0]!; if (use.kind === 'withdraw') use.withdrawalIndex = 1 } })
  m.run('for an input instead', draw(cap, 5n), 'capability:unneeded_use@3', { edit: b => { b.capabilityUses[0]!.use = { kind: 'spend', inputIndex: 0, resourceId: w.usd.resourceId } } })
  m.run('to someone it does not allow', draw(cap, 5n, { outputs: [into(bob, w.cash(5n))] }), 'capability:scope_violation@3')
  m.run('from someone who did not grant it', draw(cap, 5n, { withdrawals: [account(carol, w.usd, 5n)], uses: [{ capability: cap, withdraw: carol.principalId, resourceId: w.usd.resourceId }] }), 'capability:scope_violation@3')
  m.run('by someone who does not hold it', draw(cap, 5n, {}, dave), 'capability:not_held@3')
  m.run('of a resource it does not name', draw(allow('over gold only', {}, { resourceIds: [w.gold.resourceId] }), 5n), 'capability:scope_violation@3')
  m.run('by a capability to mint', draw(w.mint, 5n, { signers: [bob.principalId] }), 'capability:scope_violation@3')
  m.run('over what one transition may take', draw(cap, 41n), exceeded)
  m.run('as much as one may', draw(cap, 40n))
  m.run('over the period', draw(cap, 6n), exceeded)
  const both: IntentPlan = { signers: [bob.principalId], refs: [cap], withdrawals: [account(alice, w.usd, 3n), account(alice, w.gold, 3n)], outputs: [into(carol, w.cash(3n)), into(carol, gold(3n))],
    uses: ids.map(resourceId => ({ capability: cap, withdraw: alice.principalId, resourceId })) }
  m.run('two withdrawals over it together', both, exceeded)
  m.now = 5000n
  const [child] = m.run('delegated', { signers: [bob.principalId], refs: [cap], outputs: [{ ownership: owned(dave), capability: { ...cap.capability!, delegationDepth: 0, lineage: [cap.objectId], limits: none } }] }) as [VersionedObject]
  m.run('over the total', draw(cap, 21n), exceeded)
  m.run('over it by the child', draw(child, 21n, {}, dave), exceeded)
  m.run('by the child', draw(child, 14n, {}, dave))
  m.run('two resources, the rest of the total', both)
  m.run('one more by the child', draw(child, 1n, {}, dave), exceeded)
  const wide = allow('without limits', { limits: none })
  m.run('with a coin of the owner\'s, both charged', { ...draw(wide, 5n), inputs: [{ object: w.more }], uses: [...draw(wide, 5n).uses!, { capability: wide, spend: w.more, resourceId: w.usd.resourceId }], outputs: [into(carol, w.cash(55n))] })
  m.run('more than the account holds', draw(wide, 90n), 'account:insufficient@4')
  m.run('revoked', { signers: [alice.principalId], revoke: [wide] })
  m.run('after that', draw(wide, 1n), 'capability:revoked@3')

  const { deal, agreement } = escrowDeal(), g = new Scenario('guarded value and accounts', { ...w.genesis, programs: [...w.genesis.programs, hold] })
  const [box] = g.run('an escrow locked from an account', { signers: [alice.principalId], withdrawals: [account(alice, w.usd, 100n)], statements: [agreement], outputs: [lockEscrow(LEDGER, deal, agreement)] }) as [VersionedObject]
  const { input, output } = settleEscrow(box, deal, 'Release'), release = (o: Partial<NewOutput>): IntentPlan => ({ signers: [alice.principalId], inputs: [input], outputs: [{ ...output, toAccount: true, ...o }] })
  g.run('released to a thief\'s account', release({ ownership: owned(dave) }), 'predicate:rejected(1008)@5')
  g.run('released to an account, allocated to nothing', { ...release({}), outputs: [into(bob, w.cash(100n))] }, 'predicate:rejected(1008)@5')
  g.run('released to the seller\'s account', release({}))
  const h = { from: bob.principalId, to: carol.principalId, resourceId: w.usd.resourceId, amount: 40n, expiresMs: 3000n }, terms = { payer: h.from, payee: h.to, expiresMs: h.expiresMs }
  const place = (reference?: Uint8Array) => g.run('held for the payee', placeHold({ ...h, ...reference && { reference } }))[0]!
  const one = place(), two = place(sha256(utf8('order 7')))
  g.run('captured by the payer', { ...capture(one, terms, 40n), signers: [bob.principalId] }, 'predicate:rejected(1102)@5')
  g.run('returned early by someone else', releaseExpired(one, terms, dave.principalId), 'predicate:rejected(1102)@5')
  g.run('captured in part', capture(one, terms, 15n))
  g.now = 3000n
  g.run('captured late', capture(two, terms, 40n), 'predicate:rejected(1103)@5')
  g.run('returned by anyone', releaseExpired(two, terms, dave.principalId))

  // Accounts of guarded objects: who pays in needs nothing of the object, and its predicate judges each withdrawal, the object only read
  const pot = genesisObject('pot', { ownership: { ...gate, predicateRef: halving.ref, checkOnInit: false }, datum: encode(w.usd.resourceId) })
  const drawFrom = (o: { objectId: Uint8Array }, n: bigint, r = w.usd): Withdrawal => ({ principalId: accountOf(o), resourceId: r.resourceId, amount: n })
  const o = new Scenario('accounts of objects', { ...w.genesis, programs: [...w.genesis.programs, halving.program], objects: [...w.genesis.objects, pot],
    accounts: [...w.genesis.accounts, drawFrom(w.locked, 9n), drawFrom(w.locked, 4n, w.gold), drawFrom(w.money, 9n)] })
  const top = (n: bigint): IntentPlan => ({ ...send(n), outputs: [credit(accountOf(pot), w.cash(n))] })
  const half = (n: bigint, more: Partial<IntentPlan> = {}): IntentPlan => ({ signers: [dave.principalId], refs: [pot], withdrawals: [{ ...drawFrom(pot, n), redeemer: UNIT }],
    outputs: [into(dave, w.cash(n))], ...more })
  o.run('paid into', top(40n))
  o.run('paid into again, the object as it was', top(20n))
  o.run('taken without the object', half(30n, { refs: [], withdrawals: [drawFrom(pot, 30n)] }), 'auth:missing_owner_signature@3')
  o.run('taken beside another object', half(5n, { refs: [], withdrawals: [drawFrom(pot, 5n)], inputs: [{ object: w.locked, redeemer: encode(1n) }], outputs: [into(dave, w.cash(10n))] }), 'auth:missing_owner_signature@3')
  o.run('taken under the object\'s own id', half(30n, { withdrawals: [{ ...drawFrom(pot, 30n), principalId: pot.objectId }] }), 'auth:missing_owner_signature@3')
  o.run('without a redeemer', half(30n, { withdrawals: [drawFrom(pot, 30n)] }), 'predicate:missing_redeemer@5')
  o.run('more than half', half(31n), 'predicate:rejected(21)@5')
  o.run('more than there is', half(61n), 'account:insufficient@4')
  o.run('and some paid back in', half(30n, { outputs: [into(dave, w.cash(29n)), credit(accountOf(pot), w.cash(1n))] }), 'predicate:rejected(23)@5')
  o.run('beside someone else\'s', half(30n, { signers: [alice.principalId], withdrawals: [{ ...drawFrom(pot, 30n), redeemer: UNIT }, account(alice, w.usd, 1n)], outputs: [into(dave, w.cash(31n))] }), 'predicate:rejected(22)@5')
  o.run('half of it, and another account paid', half(30n, { outputs: [into(dave, w.cash(10n)), into(carol, w.cash(20n))] }))
  o.run('half of the rest, the object as it was', half(15n))
  o.run('consumed, which its terms do not allow', { signers: [dave.principalId], inputs: [{ object: pot, redeemer: UNIT }], outputs: [to(dave)] }, 'predicate:rejected(20)@5')
  // A principal's own object has no accounts: its owner owns them
  o.run('from the account of an object a person owns', { signers: [alice.principalId], inputs: [{ object: w.money }], withdrawals: [drawFrom(w.money, 9n)], outputs: [to(alice, w.cash(109n))] }, 'auth:missing_owner_signature@3')
  const opened = (consumed: bigint, usd: bigint, gold: bigint): IntentPlan => ({ signers: [], inputs: [{ object: w.locked, redeemer: encode(consumed) }],
    withdrawals: [{ ...drawFrom(w.locked, 9n), redeemer: encode(usd) }, { ...drawFrom(w.locked, 4n, w.gold), redeemer: encode(gold) }], outputs: [into(carol, w.cash(14n)), into(carol, { resourceId: w.gold.resourceId, amount: 4n })] })
  o.run('its consumption refused', opened(3n, 2n, 2n), 'predicate:rejected(7)@5')
  o.run('one of two withdrawals refused', opened(2n, 2n, 3n), 'predicate:rejected(7)@5')
  o.run('the other refused', opened(2n, 3n, 2n), 'predicate:rejected(7)@5')
  const [mine, enter] = o.run('an allowance of Alice\'s and leave to act for her', { signers: [alice.principalId], outputs: [
    { ownership: owned(bob), capability: capability(alice,{ kind: 'SpendCap', grantor: alice.principalId, resourceIds: [w.usd.resourceId], allowedRecipients: null }) },
    { ownership: owned(bob), capability: capability(alice,{ kind: 'ActCap', grantor: alice.principalId, scope: 'act', targetObjectId: w.locked.objectId, boundDigest: null }) }] }) as [VersionedObject, VersionedObject]
  o.run('with an allowance nobody needs', { ...opened(2n, 2n, 2n), signers: [bob.principalId], refs: [mine], uses: [{ capability: mine, withdraw: accountOf(w.locked), resourceId: w.usd.resourceId }] }, 'capability:unneeded_use@3')
  const acting = (act: Extract<NamedUse, { act: unknown }>['act'], plan: IntentPlan): IntentPlan => ({ ...plan, signers: [bob.principalId], refs: [...plan.refs ?? [], enter], uses: [{ capability: enter, act, amount: 1n }] })
  o.run('acting on a withdrawal from another object', acting({ withdraw: accountOf(pot), resourceId: w.usd.resourceId }, half(5n)), 'capability:scope_violation@3')
  o.run('acting on a withdrawal of a person', acting({ withdraw: bob.principalId, resourceId: w.usd.resourceId }, send(1n, bob, dave)), 'intent:malformed_inputs@3')
  o.run('what the object and its accounts hold, acting on one', acting({ withdraw: accountOf(w.locked), resourceId: w.usd.resourceId }, opened(2n, 2n, 2n)))
  o.run('paid in after the object ended', { ...send(1n), outputs: [credit(accountOf(w.locked), w.cash(1n))] })
  o.run('and gone for good', { signers: [dave.principalId], refs: [w.locked], withdrawals: [{ ...drawFrom(w.locked, 1n), redeemer: encode(1n) }], outputs: [into(dave, w.cash(1n))] }, 'object:not_found@3')
  // 16 resources to each of four accounts, and one account more
  const four = [alice, bob, carol, dave].map(who => credit(who.principalId, ...times(16, i => ({ resourceId: fixed(100 + i), amount: 1n }))))
  o.run('64 accounts', { signers: [alice.principalId], outputs: four }, 'conservation:mismatch@4')
  o.run('65 accounts', { signers: [alice.principalId], outputs: [...four, credit(fixed(9), { resourceId: fixed(100), amount: 1n })] }, 'bounds:exceeded@3')
  return [s, m, g, o]
}

/**
 * Allowances over what a guarded object holds, and powers to act for it: its predicate is asked about
 * each grant and each revocation, also when the object is consumed, and taking part in the object's
 * transition for something else gives nobody one.
 */
function grantsByObjects(): Scenario[] {
  const w = world(), pot = genesisObject('pot', { ownership: { ...gate, predicateRef: halving.ref, checkOnInit: false }, datum: encode(w.usd.resourceId) })
  const held = (o: VersionedObject, amount: bigint): Withdrawal => ({ principalId: accountOf(o), resourceId: w.usd.resourceId, amount })
  const s = new Scenario('granted by objects', { ...w.genesis, programs: [...w.genesis.programs, halving.program], objects: [...w.genesis.objects, pot],
    accounts: [held(w.locked, 90n), held(pot, 90n)] })
  const over = (o: { objectId: Uint8Array }, more: Partial<Capability> = {}) => capability({ principalId: accountOf(o) }, { kind: 'SpendCap', grantor: accountOf(o), resourceIds: [w.usd.resourceId], allowedRecipients: null },
    { delegationDepth: 1, limits: { total: 30n, perTx: null, period: null }, ...more })
  const yes = (n: bigint) => ({ redeemer: encode(n) }), unsigned = 'capability:grantor_unsigned@4', missing = 'predicate:missing_redeemer@5', no = 'predicate:rejected(7)@5'
  /** Dave, a stranger to every object, gives himself something. */
  const grant = (c: Capability, more: Partial<IntentPlan> = {}, grantedWith?: { redeemer: Uint8Array }): IntentPlan =>
    ({ signers: [dave.principalId], outputs: [{ ownership: owned(dave), capability: c, ...(grantedWith ? { grant: grantedWith } : {}) }], ...more })
  s.run('without the object', grant(over(w.locked)), unsigned)
  s.run('beside another object', grant(over(w.locked), { refs: [pot] }), unsigned)
  s.run('under the object\'s own id', grant(capability({ principalId: w.locked.objectId }, { kind: 'SpendCap', grantor: w.locked.objectId, resourceIds: [w.usd.resourceId], allowedRecipients: null }), { refs: [w.locked] }), unsigned)
  s.run('over an object a person owns', grant(over(w.money), { signers: [alice.principalId], refs: [w.money] }), unsigned)
  s.run('the object read, its predicate not asked', grant(over(w.locked), { refs: [w.locked] }), missing)
  s.run('its predicate refuses', grant(over(w.locked), { refs: [w.locked] }, yes(2n)), no)
  s.run('a predicate that knows nothing of grants', grant(over(pot), { refs: [pot] }, { redeemer: UNIT }), 'predicate:rejected(20)@5')
  // Closing the object, or taking from its accounts as its terms allow, says nothing about an allowance
  const [mine] = grant(over(w.locked)).outputs!, [his] = grant(over(pot)).outputs!, rest = into(dave, w.cash(5n))
  const closing = (grantedWith?: { redeemer: Uint8Array }): IntentPlan => ({ signers: [dave.principalId], inputs: [{ object: w.locked, ...yes(2n) }], outputs: [rest, { ...mine!, ...(grantedWith ? { grant: grantedWith } : {}) }] })
  s.run('slipped into its end', closing(), missing)
  s.run('slipped into its end, and refused', closing(yes(1n)), no)
  const halved = (grantedWith?: { redeemer: Uint8Array }): IntentPlan => ({ signers: [dave.principalId], refs: [pot], withdrawals: [{ ...held(pot, 5n), redeemer: UNIT }],
    outputs: [into(dave, w.cash(5n)), { ...his!, ...(grantedWith ? { grant: grantedWith } : {}) }] })
  s.run('slipped into a payout', halved(), missing)
  s.run('slipped into a payout, and refused', halved({ redeemer: UNIT }), 'predicate:rejected(20)@5')
  s.run('a redeemer for a grant that is none', { ...grant(over(w.locked), { refs: [w.locked] }, yes(1n)), outputs: [{ ...to(dave), grant: yes(1n) }] }, 'predicate:unexpected_redeemer@5')
  // Neither is a thing done to an object, so nobody acts on one, nor uses another ledger's state for one
  const [enter] = s.run('leave to act for Alice', { signers: [alice.principalId], outputs: [{ ownership: owned(dave), capability: capability(alice,{ kind: 'ActCap', grantor: alice.principalId, scope: 'act', targetObjectId: null, boundDigest: null }) }] }) as [VersionedObject]
  for (const kind of ['grant', 'revocation'] as const) s.run('acting on a ' + kind, { ...grant(over(w.locked), { refs: [w.locked, enter], uses: [{ capability: enter, act: w.money, amount: 1n }], inputs: [{ object: w.money }], signers: [alice.principalId, dave.principalId].sort(bySort) }, yes(1n)) },
    'intent:malformed_inputs@3', { edit: b => { const { use } = b.capabilityUses[0]!; if (use.kind === 'act') use.target = { kind, index: 0 } } })

  const ended = s.branch('ended')
  ended.run('its end, and the allowance it grants', closing(yes(2n)))
  const [purse, agent] = s.run('granted, the object only read', grant(over(w.locked), { refs: [w.locked], outputs: [{ ...mine!, grant: yes(2n) },
    { ownership: owned(bob), capability: capability({ principalId: accountOf(w.locked) }, { kind: 'ActCap', grantor: accountOf(w.locked), scope: 'act', targetObjectId: null, boundDigest: null }), grant: yes(2n) }] })) as [VersionedObject, VersionedObject]
  const draw = (cap: VersionedObject, n: bigint, by: Signer): IntentPlan => ({ signers: [by.principalId], refs: [cap], withdrawals: [held(w.locked, n)],
    uses: [{ capability: cap, withdraw: accountOf(w.locked), resourceId: w.usd.resourceId }], outputs: [into(by, w.cash(n))] })
  s.run('drawn on, the object left alone', draw(purse, 10n, dave))
  s.run('drawn on beyond its limit', draw(purse, 21n, dave), 'capability:quantitative_exceeded@3')
  const [handed] = s.run('handed on', { signers: [dave.principalId], refs: [purse], outputs: [{ ownership: owned(carol), capability: over(w.locked, { lineage: [purse.objectId], delegationDepth: 0 }) }] }) as [VersionedObject]
  const revoke = (cap: VersionedObject, by: Signer, asked?: { redeemer: Uint8Array }, more: Partial<IntentPlan> = {}): IntentPlan =>
    ({ signers: [by.principalId], refs: [w.locked], revoke: [{ ...cap, ...asked }], ...more }), nobody = 'capability:revoker_unsigned@3'
  s.run('revoked by a stranger', revoke(purse, bob, undefined, { refs: [] }), nobody)
  s.run('revoked by its holder', revoke(purse, dave, undefined, { refs: [] }), nobody)
  s.run('revoked beside another object', revoke(purse, bob, undefined, { refs: [pot] }), nobody)
  s.run('revoked, the predicate not asked', revoke(purse, bob), missing)
  s.run('revoked, and refused', revoke(purse, bob, yes(1n)), no)
  s.run('another\'s allowance revoked in its name', { ...revoke(enter, bob, yes(0n)) }, nobody)
  const one = s.branch('handed on, and taken back')
  one.run('by who handed it on, the object not asked', revoke(handed, dave))
  one.run('drawn on after', draw(handed, 1n, carol), 'capability:revoked@3')
  one.run('the one above it still works', draw(purse, 1n, dave))
  s.run('one handed on is revoked by the object above', revoke(handed, bob, yes(0n)))
  s.run('all of it revoked', { ...revoke(purse, bob, yes(0n)), revoke: [{ ...purse, ...yes(0n) }, { ...agent, ...yes(0n) }] })
  s.run('drawn on after', draw(purse, 1n, dave), 'capability:revoked@3')

  // An object that holds a capability hands it on under the principal of its accounts, and takes it back by its predicate
  const chest = genesisObject('chest', { ownership: gate, datum: UNIT, capability: capability(alice,{ kind: 'SpendCap', grantor: alice.principalId, resourceIds: [w.usd.resourceId], allowedRecipients: null }, { delegationDepth: 1 }) })
  const h = new Scenario('handed on by an object', { ...w.genesis, objects: [...w.genesis.objects, chest] })
  const [kept, lent] = h.run('handed on, the object going on', { signers: [dave.principalId], inputs: [{ object: chest, ...yes(2n) }], outputs: [
    { ownership: gate, datum: UNIT, capability: chest.capability, successorOf: chest, ...yes(2n) }, { ownership: owned(dave), capability: { ...chest.capability!, delegationDepth: 0, lineage: [chest.objectId] } }] }) as [VersionedObject, VersionedObject]
  const back = (more: { redeemer?: Uint8Array }, refs = [kept]): IntentPlan => ({ signers: [bob.principalId], refs, revoke: [{ ...lent, ...more }] })
  h.run('taken back by a stranger', back({}, []), nobody)
  h.run('taken back, the predicate not asked', back({}), missing)
  h.run('taken back', back(yes(0n)))
  return [s, ended, one, h]
}

/** A supply its definition fixes, though the ledger holds a capability to mint it: no transition and no `genesisState` leaves both. */
function forged(): Scenario[] {
  const w = world(), open = { ...w.gold, supplyPolicy: 'capability-controlled' as const }
  const press = genesisObject('press', { ownership: owned(bob), capability: capability(bob, { kind: 'MintCap', resourceIds: [w.gold.resourceId] }) })
  // No ledger comes to this, since an asset's id is made from all of its definition. The rule stands by itself
  const s = new Scenario('a fixed supply with a mint', { resources: [open], objects: [press] }, {}, [[`asset/${toHex(w.gold.resourceId)}`, 'definitions', new Uint8Array(), encodeLedgerCbor(encodeResourceDescriptor(w.gold))]])
  const entry = { resourceId: w.gold.resourceId, amount: 1n }
  s.run('minted', { signers: [bob.principalId], refs: [press], deltas: [{ entry, direction: 'mint', capability: press }], outputs: [to(bob, entry)] }, 'conservation:supply_fixed@4')
  return [s]
}

/** A datum written by hand, as the only output of a payment of Alice's to herself. */
const datum = (w: World, hex: string): [IntentPlan, StepOptions] => [{ ...pay(w, 100n), outputs: [to(alice, w.cash(100n))] }, { edit: b => { b.proposedOutputs[0]!.datum = fromHex(hex) } }]
/** Which bytes are a value: the keys of a map, and how large a part of a transition may be. */
function encodings(): Scenario[] {
  const w = world(), s = new Scenario('encodings', w.genesis), good = pay(w, 100n), refused = 'codec:invalid_cbor@0'
  for (const [name, code, hex] of [
    ['a number as a key', refused, 'a10000'], ['bytes as a key', refused, 'a1410000'], ['true as a key', refused, 'a1f500'], ['null as a key', refused, 'a1f600'], ['an array as a key', refused, 'a18000'],
    ['a text and a number as keys, the shorter first', refused, 'a26161001903e800'], ['a text and a number as keys, by their bytes', refused, 'a21903e800616100'],
    ['a key twice', refused, 'a2616100616100'], ['keys in another order', refused, 'a2616200616100'], ['the longer key first', refused, 'a262616100616200'],
    // It is a character like any other, wherever it stands
    ['a byte order mark inside a text', 'accepted', '6461efbbbf'],
  ] as const) {
    const [plan, options] = datum(w, hex)
    s.run(name, plan, code, options)
  }
  // On its own: a payment that is taken uses up what it pays with
  const start = new Scenario('a byte order mark', w.genesis), [plan, options] = datum(w, '64efbbbf61')
  start.run('at the start of a text', plan, 'accepted', { ...options, unread: true })
  const part = new Scenario('parts of 1 MiB', w.genesis, { sources: SOURCES }), fill = (n: number) => encodeLedgerCbor(cborBytes(new Uint8Array(n)))
  /** `add(to, n)` for the `n` with which the transaction it adds has exactly `size` bytes. */
  const filled = (size: number, add: (to: Scenario, n: number) => void) => {
    const probe = part.branch('probe'), n = MAX_PART_BYTES >> 1
    add(probe, n)
    add(part, n + size - bytesOf(probe.steps.at(-1)!))
  }
  const box = early.carry(box40)
  for (const [more, over] of [[0, false], [1, true]] as const) {
    const size = MAX_PART_BYTES + more, is = over ? 'over' : 'at', code = (within: string) => over ? refused : within
    // Nothing here is any good but its size, which a stage after the codec's shows
    filled(size, (to, n) => to.run(`an intent ${is} the limit`, good, code('predicate:unexpected_redeemer@5'),
      { edit: b => { b.redeemersByTarget = [{ target: { kind: 'input', index: 0 }, redeemer: fill(n), fuelLimit: 0n }] } }))
    filled(size, (to, n) => to.run(`a statement ${is} the limit`, { ...good, statements: [signStatement(LEDGER, spec, fill(n), [alice])] }, code('statement:malformed@2')))
    filled(size, (to, n) => to.run(`an import ${is} the limit`, good, code('import:mismatch@3'), { imports: [{ value: box.value, bytes: encodeLedgerCbor(encodeLedgerImport({ ...box.value, proof: new Uint8Array(n) })) }] }))
    // Evidence has the limit for itself, each piece of it
    const evidence = fill(size - (fill(size).length - size))
    part.run(`evidence ${is} the limit`, { ...good, statements: [signStatement(LEDGER, FINDING, encode(['yes']), [])] }, code('finding:not_found@5'), { evidence: [evidence] })
  }
  return [s, start, part]
}

/** Stage 5: which predicates run, on what, and their answers. */
function predicates(): Scenario[] {
  const w = world(), s = new Scenario('predicates', w.genesis), open = (count: bigint, more: Partial<IntentPlan> = {}): IntentPlan =>
    ({ signers: [], inputs: [{ object: w.locked, redeemer: encode(count) }], outputs: [to(dave, w.cash(5n))], ...more })
  s.run('no redeemer', open(1n), 'predicate:missing_redeemer@5', { edit: b => { b.redeemersByTarget = [] } })
  s.run('a redeemer too many', open(1n), 'predicate:unexpected_redeemer@5', { edit: b => { b.redeemersByTarget.push(b.redeemersByTarget[0]!) ; b.declaredBounds.maxFuel *= 2n } })
  s.run('a redeemer for something else', open(1n), 'predicate:unexpected_redeemer@5', { edit: b => { b.redeemersByTarget[0]!.target.kind = 'output' } })
  s.run('a redeemer nothing asks for', { ...pay(w, 100n) }, 'predicate:unexpected_redeemer@5', { edit: b => {
    b.redeemersByTarget = [{ target: { kind: 'input', index: 0 }, redeemer: UNIT, fuelLimit: 0n }] } })
  s.run('a redeemer of another type', open(1n, { inputs: [{ object: w.locked, redeemer: UNIT }] }), 'predicate:bad_redeemer@5')
  s.run('a datum of another type', { ...pay(w), outputs: [{ ownership: gate, datum: encode(1n), redeemer: encode(1n), resources: [w.cash(100n)] }] }, 'predicate:bad_datum@5')
  s.run('no fuel', open(1n, { inputs: [{ object: w.locked, redeemer: encode(1n), fuel: 0n }] }), 'predicate:fuel_exhausted@5')
  s.run('a step\'s fuel', open(1n, { inputs: [{ object: w.locked, redeemer: encode(1n), fuel: 1n }] }), 'predicate:fuel_exhausted@5')
  s.run('refused', open(2n), 'predicate:rejected(7)@5')
  s.run('the second refused after the first', { ...open(1n), signers: [alice.principalId], inputs: [{ object: w.locked, redeemer: encode(1n) }, { object: w.money }],
    outputs: [{ ownership: gate, datum: UNIT, redeemer: encode(3n), resources: [w.cash(105n)] }] }, 'predicate:rejected(7)@5')
  const governed: ResourceEntry = { resourceId: w.governed.resourceId, amount: 3n }
  const issue = (count: bigint): IntentPlan => ({ signers: [alice.principalId], refs: [w.mint], guards: policyOf(w.governed), outputs: [to(alice, governed)],
    deltas: [{ entry: governed, direction: 'mint', capability: w.mint, redeemer: encode(count) }] })
  s.run('a mint its policy refuses', issue(2n), 'predicate:rejected(7)@5')
  s.run('a mint its policy allows', issue(1n))
  const [again] = s.run('from one guard to another, with a payout', open(3n, { outputs: [{ ownership: gate, datum: UNIT, redeemer: encode(3n), resources: [w.cash(1n)] },
    { ...to(dave, w.cash(3n)), allocatedTo: w.locked }, { ownership: { ...gate, checkOnInit: false }, datum: encode('unchecked'), resources: [w.cash(1n)] }] }))
  s.run('kept under its id', { signers: [], inputs: [{ object: again!, redeemer: encode(1n) }], outputs: [{ ownership: gate, datum: UNIT, redeemer: encode(1n), successorOf: again!, resources: [w.cash(1n)] }] })

  // 17 references whose datums alone are more than a predicate may be shown
  const books = times(17, i => genesisObject('book ' + i, { ownership: { kind: 'immutable' }, datum: encode('x'.repeat(4000)) }))
  const full = new Scenario('a context too large', { ...w.genesis, objects: [w.locked, ...books] })
  full.run('all of them read', open(1n, { refs: books }), 'bounds:exceeded@5')
  full.run('ten of them read', open(1n, { refs: books.slice(0, 10) }))
  return [s, full]
}

/** A supply under `predicate-controlled`: no capability, and the policy predicate judges every mint and burn. */
function decided(): Scenario[] {
  const w = world(), points = descriptor(alice, 'points', { supplyPolicy: 'predicate-controlled', policyPredicateRef: counting.ref })
  const some = (amount: bigint): ResourceEntry => ({ resourceId: points.resourceId, amount })
  const mint = genesisObject('points mint', { ownership: owned(bob), capability: capability(bob, { kind: 'MintCap', resourceIds: [points.resourceId] },
    { limits: { total: 5n, perTx: null, period: null } }) })
  const s = new Scenario('a supply its predicate decides', { ...w.genesis, resources: [...w.genesis.resources, points], objects: [...w.genesis.objects, mint] })
  const change = (direction: 'mint' | 'burn', amount: bigint, count: bigint, more: Partial<IntentPlan> = {}, extra = {}): IntentPlan => ({ signers: [dave.principalId], guards: policyOf(points),
    deltas: [{ entry: some(amount), direction, capability: null, redeemer: encode(count), ...extra }], ...more })
  s.run('a mint it refuses', change('mint', 9n, 2n, { outputs: [to(dave, some(9n))] }), 'predicate:rejected(7)@5')
  s.run('a mint without its answer', change('mint', 9n, 1n, { outputs: [to(dave, some(9n))] }), 'predicate:missing_redeemer@5', { edit: b => { b.redeemersByTarget = [] } })
  const [coin] = s.run('a mint by anyone', change('mint', 9n, 1n, { outputs: [to(dave, some(9n))] })) as [VersionedObject]
  s.run('a mint that leaves nothing behind', change('mint', 9n, 0n), 'conservation:mismatch@4')
  s.run('two mints, the second refused', { signers: [dave.principalId], guards: policyOf(points), outputs: [to(dave, some(3n))],
    deltas: [1n, 2n].map(n => ({ entry: some(n), direction: 'mint' as const, capability: null, redeemer: encode(n) })) }, 'predicate:rejected(7)@5')
  s.run('a burn it refuses', change('burn', 4n, 2n, { inputs: [{ object: coin }], outputs: [to(dave, some(5n))] }), 'predicate:rejected(7)@5')
  const [left] = s.run('a burn', change('burn', 4n, 1n, { inputs: [{ object: coin }], outputs: [to(dave, some(5n))] })) as [VersionedObject]
  s.run('a burn of another\'s', change('burn', 5n, 0n, { signers: [carol.principalId], inputs: [{ object: left }] }), 'auth:missing_owner_signature@3')
  s.run('a burn of all that is left', change('burn', 5n, 0n, { inputs: [{ object: left }] }))
  // A capability may still be named, and binds; the predicate decides all the same
  const named = (amount: bigint, count: bigint) => change('mint', amount, count, { signers: [bob.principalId], refs: [mint], outputs: [to(bob, some(amount))] }, { capability: mint })
  s.run('under a capability, refused', named(3n, 2n), 'predicate:rejected(7)@5')
  s.run('over a capability', named(6n, 1n), 'capability:quantitative_exceeded@3')
  s.run('under a capability', named(3n, 1n))
  // A policy predicate alone does not lift the need for a capability
  const governed: ResourceEntry = { resourceId: w.governed.resourceId, amount: 3n }
  s.run('a governed mint without its capability', { signers: [alice.principalId], guards: policyOf(w.governed), outputs: [to(alice, governed)],
    deltas: [{ entry: governed, direction: 'mint', capability: null, redeemer: encode(1n) }] }, 'capability:not_found@3')
  const own = descriptor(carol, 'own', { supplyPolicy: 'predicate-controlled', policyPredicateRef: counting.ref }), first = { resourceId: own.resourceId, amount: 7n }
  const start = (count: bigint): IntentPlan => ({ signers: [carol.principalId], definitions: [own], outputs: [to(carol, first)],
    deltas: [{ entry: first, direction: 'mint', capability: null, redeemer: encode(count) }] })
  s.run('a first supply it refuses', start(2n), 'predicate:rejected(7)@5')
  s.run('a first supply', start(1n))
  return [s]
}

const [warden, clerk, teller, porter, miller, hand, boy] = [11, 12, 13, 14, 15, 16, 17].map(fixtureSigner) as [Signer, Signer, Signer, Signer, Signer, Signer, Signer]
/** Two ledgers to import from: four members of one weight, and one of two thirds beside two of a sixth. */
const vault = new SourceLedger(fixed(6), 'vault', [[warden, 1n], [clerk, 1n], [teller, 1n], [porter, 1n]])
const mill = new SourceLedger(fixed(7), 'mill', [[miller, 4n], [hand, 1n], [boy, 1n]])

/**
 * A resource minted against value kept under this very predicate on the vault's ledger. The redeemer
 * says which import: the delta mints exactly what that object holds. A burn is free.
 */
export const wrapping = predicate(UnitTy, U64Ty, (_datum, index) => rules(
  [tx.target.cases({ ResourceDelta: i => tx.deltas.at(i).has(d => d.get('direction').cases({ Burn: () => yes, Mint: () => tx.imports.at(index).has(x => and(
    x.get('committee').eq(id(vault.source.committeeConfigHash)), x.get('sourceLogId').eq(id(vault.logId)), x.get('sourceDomainIdHash').eq(id(sha256(utf8(vault.domainId)))),
    x.get('throughMs').le(tx.now), x.get('row').cases({ Object: o => and(not(o.get('hasCapability')), o.get('ownership').cases({ OwnedByPredicate: p => p.get('predicateRef').eq(tx.self) }, no),
      o.get('resources').at(u64(0n)).has(r => r.get('amount').eq(d.get('entry').get('amount')))) }, no))) })) }, no), 9]))
/**
 * A desk that lets its account go, or itself change, on what it is shown: something holding the
 * resource its datum names, an account of it with at least what is taken out, or that nobody used
 * that very name. It believes the ledgers the log's authority configured, and only what is shown to it.
 */
export const showing = predicate(Bytes32Ty, U64Ty, (resource, index) => rules([tx.imports.at(index).has(x => and(x.get('configured'), x.get('target').eq(tx.target), x.get('row').cases({
  Object: o => o.get('resources').any(r => r.get('resourceId').eq(resource)),
  Account: a => and(a.get('resourceId').eq(resource), tx.accounts.every(t => t.get('takenOut').le(a.get('balance')))),
  Unused: u => u.get('actor').eq(resource) }))), 10]))
const wrapped = descriptor(alice, 'wrapped', { supplyPolicy: 'predicate-controlled', policyPredicateRef: wrapping.ref })

const silver = vault.descriptor(warden, 'silver'), kept: OwnershipGuard = { kind: 'ownedByPredicate', predicateRef: wrapping.ref, paramsDigest: fixed(8), checkOnInit: true }
const keptBox = (name: string, amount: bigint) => vault.object(name, { ownership: kept, datum: UNIT, resources: [{ resourceId: silver.resourceId, amount }] })
const box40 = keptBox('box', 40n), box25 = keptBox('another box', 25n), sack = vault.object('sack', { ownership: owned(alice), resources: [{ resourceId: silver.resourceId, amount: 40n }] })
const pass = vault.object('pass', { ownership: owned(alice), capability: capability(bob,{ kind: 'ActCap', grantor: bob.principalId, scope: 'enter', targetObjectId: null, boundDigest: null }) })
const flour = mill.object('flour', { ownership: { kind: 'immutable' }, datum: encode({ says: 'ground' }) }), wheat = mill.object('wheat', { ownership: owned(bob), datum: encode([1n, 2n]) })
const silverOf = (who: Signer, amount: bigint): Withdrawal => ({ principalId: who.principalId, resourceId: silver.resourceId, amount })
const banked = { programs: [wrapping.program], resources: [silver] }
/** That nobody used `name` for whoever is called as silver is, which is all the desk below asks. */
const unusedName = (n: number): ImportedRow => ({ kind: 'unused', actor: silver.resourceId, importId: fixed(n) })
/** The vault at 100 and, with a box more and another gone, at 900; the mill at 500; and one who calls itself the vault. */
/** Objects of the mill larger than the rules of any ledger let one be, which its committee signs all the same. */
const manySacks = Array.from({ length: 17 }, (_, i) => fixed(100 + i))
const outsized = ([['of 17 resources', { resources: manySacks.map(resourceId => ({ resourceId, amount: 1n })) }], ['of 17 units', { resources: [{ resourceId: fixed(1), units: manySacks }] }],
  ['with a datum of 4,097 bytes', { datum: encode(new Uint8Array(4094)) }]] as [string, Partial<VersionedObject>][]).map(([name, more]) => [name, mill.object(name, { ownership: owned(alice), ...more })] as const)
const [early, later, milled, posing] = [
  vault.state({ ...banked, objects: [box40, sack, pass], accounts: [silverOf(clerk, 7n)] }, 100n, { used: [unusedName(61)], unused: [unusedName(60), unusedName(62)] }),
  vault.state({ ...banked, objects: [box40, box25, pass], accounts: [silverOf(clerk, 7n)] }, 900n),
  mill.state({ objects: [flour, wheat] }, 500n, { odd: outsized.map(([, object]) => ({ kind: 'object', object })) }),
  new SourceLedger(vault.logId, vault.domainId, [[hand, 1n], [boy, 1n]]).state({ ...banked, objects: [box40, box25] }, 100n)] as const
const clerks = { kind: 'account' as const, principalId: clerk.principalId, resourceId: silver.resourceId, balance: 7n }

/** A ledger that configures both sources, a resource minted against one of them, and a desk with 30 in its account. */
const importing = () => {
  const w = world()
  const desk = genesisObject('desk', { ownership: { ...gate, predicateRef: showing.ref, checkOnInit: false }, datum: encode(silver.resourceId) })
  return { ...w, desk, genesis: { ...w.genesis, programs: [...w.genesis.programs, wrapping.program, showing.program], resources: [...w.genesis.resources, wrapped], objects: [...w.genesis.objects, desk],
    accounts: [{ principalId: accountOf(desk), resourceId: w.usd.resourceId, amount: 30n }] } }
}
const SOURCES = [vault.source, mill.source]
/** `plan` with the imports it names, in order, for `to` to act on, and the fact that carries them. */
const carrying = (plan: IntentPlan, to: Imported['to'], ...carried: Carried[]): [IntentPlan, StepOptions] => [{ ...plan, imports: carried.map(x => ({ from: x.value, to })) }, { imports: carried }]

/** Imports: what of another ledger a transition may use, for whom, and once each. */
function imports(): Scenario[] {
  const w = importing(), s = new Scenario('imports', w.genesis, { sources: SOURCES })
  const wrap = (amount: bigint, index = 0n): IntentPlan => ({ signers: [dave.principalId], guards: policyOf(wrapped), outputs: [to(dave, { resourceId: wrapped.resourceId, amount })],
    deltas: [{ entry: { resourceId: wrapped.resourceId, amount }, direction: 'mint', capability: null, redeemer: encode(index) }] })
  const use = (at: Scenario, name: string, plan: IntentPlan, expected: string, carried: Carried[], o: StepOptions = {}, to: Imported['to'] = { delta: 0 }) => {
    const [named, fact] = carrying(plan, to, ...carried)
    return at.run(name, named, expected, { ...fact, ...o })
  }
  const box = early.carry(box40)

  use(s, 'named and not carried', wrap(40n), 'import:mismatch@3', [box], { imports: [] })
  s.run('carried and not named', wrap(40n), 'import:mismatch@3', { imports: [box] })
  use(s, 'one more than is named', wrap(40n), 'import:mismatch@3', [box], { imports: [box, milled.carry(flour)] })
  use(s, 'another in its place', wrap(40n), 'import:mismatch@3', [box], { imports: [later.carry(box25)] })
  use(s, 'two in the other order', wrap(40n), 'import:mismatch@3', [box, milled.carry(flour)], { imports: [milled.carry(flour), box] })
  use(s, 'one import twice', wrap(40n), 'intent:malformed_inputs@1', [box, box])
  use(s, 'one import twice, from two cuts', wrap(40n), 'intent:malformed_inputs@1', [box, later.carry(box40)])
  for (const [name, object] of outsized) use(s, 'an object ' + name, wrap(40n), 'bounds:exceeded@5', [milled.carry(object)])
  use(s, 'one that does not decode', wrap(40n), 'codec:invalid_cbor@0', [box], { imports: [{ ...box, bytes: encode([]) }] })
  // The codec refuses these before the certificate check does
  for (const [name, certificate] of [['another format', () => ({ format: 'chronolog-settlement-qc/v2' as never })], ['a signature a byte short', c => ({ signatures: c.signatures.map((x, i) => i === 1 ? x.slice(1) : x) })]] as [string, CarryOptions['certificate']][])
    use(s, 'one whose certificate has ' + name, wrap(40n), 'codec:invalid_cbor@0', [box], { imports: [{ ...box, bytes: early.carry(box40, { certificate }).bytes }] })

  // What an import must prove, before anyone looks at what it says
  const p = new Scenario('imports that prove nothing', w.genesis, { sources: SOURCES })
  const no = (name: string, code: string, state: AttestedState, o: CarryOptions, what: VersionedObject | ImportedRow = box40) =>
    use(p, name, wrap(40n), code + '@3', [state.carry(what, o)])
  const context = 'qc:context_mismatch', other = mill.source.committeeConfigHash
  no('a certificate of another committee', context, early, { certificate: () => ({ committeeConfigHash: other }) })
  no('a statement for another committee', context, early, { attestation: { committeeConfigHash: other } })
  no('another committee in place of the one that signed', context, early, { committee: mill.committee })
  no('a committee with nobody in it', 'qc:invalid_config', early, { committee: { members: [] } })
  const { members } = vault.committee, but = (i: number, change: Partial<typeof members[number]>) => ({ members: members.map((m, j) => j === i ? { ...m, ...change } : m) })
  no('more members than could hand over', 'qc:too_many_members', early, { committee: { members: Array.from({ length: 59 }, () => members[0]!) } })
  no('members in another order', 'qc:invalid_config', early, { committee: { members: [...members].reverse() } })
  no('one member twice', 'qc:invalid_config', early, { committee: { members: [members[0]!, ...members] } })
  no('a member without weight', 'qc:invalid_config', early, { committee: but(1, { weight: 0n }) })
  no('a member under another key', 'qc:invalid_config', early, { committee: but(1, { pubKey: members[2]!.pubKey }) })
  no('more weight than a u64 holds', 'qc:weight_overflow', early, { committee: but(1, { weight: (1n << 64n) - 1n }) })
  no('no bitmap', 'qc:bitmap_length', early, { certificate: () => ({ signerBitmap: new Uint8Array() }) })
  no('a bitmap a byte too long', 'qc:bitmap_length', early, { certificate: c => ({ signerBitmap: Uint8Array.from([...c.signerBitmap, 0]) }) })
  no('a bit for a fifth member', 'qc:nonzero_bitmap_padding', early, { certificate: () => ({ signerBitmap: Uint8Array.of(0x1f) }) })
  no('a signature short', 'qc:sig_count_mismatch', early, { certificate: c => ({ signatures: c.signatures.slice(1) }) })
  no('a signature too many', 'qc:sig_count_mismatch', early, { certificate: c => ({ signatures: [...c.signatures, c.signatures[0]!] }) })
  no('two members of four', 'qc:insufficient_weight', early, { by: [warden, porter] })
  no('nobody', 'qc:insufficient_weight', early, { by: [] })
  no('exactly two thirds', 'qc:insufficient_weight', milled, { by: [miller] }, flour)
  no('a third in two members', 'qc:insufficient_weight', milled, { by: [hand, boy] }, flour)
  const forged = 'qc:invalid_signature'
  no('a changed signature', forged, early, { certificate: c => ({ signatures: c.signatures.map((x, i) => i === 3 ? Uint8Array.from(x, (b, j) => j === 0 ? b ^ 1 : b) : x) }) })
  no('signatures in another order', forged, early, { certificate: c => ({ signatures: [...c.signatures].reverse() }) })
  no('signatures of another state', forged, early, { certificate: () => ({ signatures: later.carry(box40).value.certificate.signatures }) })

  const absent = 'import:not_in_state'
  no('an object of another domain', absent, early, { as: { ...box40, domainId: 'cellar' } })
  no('an object that holds more', absent, early, { as: { ...box40, resources: [{ resourceId: silver.resourceId, amount: 400n }] } })
  no('an object at its next version', absent, early, { as: { ...box40, version: 1n } })
  no('an object in place of another', absent, later, { as: sack }, box25)
  // The box is in that state, but the path leads to another
  use(p, 'an object by the path of another', wrap(40n), absent + '@3', [later.carry(box25, { as: box40 })])
  no('an object the state no longer has', absent, early, { attestation: { domainStateRoot: later.carry(box40).value.attestation.domainStateRoot } }, sack)
  no('an account that holds more', absent, early, { as: { ...clerks, balance: 8n } }, clerks)
  no('an account of someone else', absent, early, { as: { ...clerks, principalId: warden.principalId } }, clerks)
  no('used, though said to be unused', absent, early, { as: unusedName(61) }, unusedName(60))
  use(p, 'and one that proves it', wrap(40n), 'accepted', [box])

  s.run('a reference that is not there, before a bad import', { ...wrap(40n), refs: [{ ...w.note, objectId: fixed(99) }], imports: [{ from: early.carry(box40, { by: [] }).value, to: { delta: 0 } }] }, 'object:not_found@3',
    { imports: [early.carry(box40, { by: [] })] })

  const refused = 'predicate:rejected(9)@5'
  use(s, 'minted for more than is kept', wrap(41n), refused, [box])
  use(s, 'minted against what nobody keeps', wrap(40n), refused, [early.carry(sack)])
  use(s, 'minted against another ledger', wrap(40n), refused, [milled.carry(flour)])
  use(s, 'minted against one who calls itself the vault', wrap(40n), refused, [posing.carry(box40)])
  use(s, 'minted against another log', wrap(40n), refused, [early.carry(box40, { attestation: { logId: fixed(5) } })])
  use(s, 'minted against an account', wrap(7n), refused, [early.carry(clerks)])
  use(s, 'minted against an import that is not there', wrap(40n, 1n), refused, [box])
  use(s, 'minted against a state to come', wrap(40n), refused, [later.carry(box40)], { time: 899n })
  s.run('minted against nothing', wrap(40n), refused)

  const [coin] = use(s, 'minted against the box', wrap(40n), 'accepted', [early.carry(box40, { by: [warden, clerk, porter] })]) as [VersionedObject]
  // An import is called by its ledger and row, whichever cut proves it
  use(s, 'the same transition, on a later cut', wrap(40n), 'import:already_used@3', [later.carry(box40)])
  const again = wrap(40n)
  use(s, 'the box again', again, 'import:already_used@3', [box])
  use(s, 'the box again, from a later cut under other signatures', again, 'import:already_used@3', [later.carry(box40, { by: [clerk, teller, porter] })])
  use(s, 'the box again, beside another', wrap(25n), 'import:already_used@3', [later.carry(box25), box])
  use(s, 'the other box, read with a note and beside flour', { ...wrap(25n, 1n), refs: [w.note] }, 'accepted', [milled.carry(flour, { by: [miller, boy] }), later.carry(box25)])
  use(s, 'the flour again', wrap(25n, 1n), 'import:already_used@3', [milled.carry(flour)])
  s.run('burned again', { signers: [dave.principalId], guards: policyOf(wrapped), inputs: [{ object: coin }], deltas: [{ entry: coin.resources[0]!, direction: 'burn', capability: null, redeemer: encode(0n) }] })

  // Whose predicate acts on an import: nobody else can use it up
  const t = new Scenario('imports, by who acts on them', w.genesis, { sources: SOURCES })
  use(t, 'minted against the box', wrap(40n), 'accepted', [box])
  const at = (name: string, plan: IntentPlan, expected: string, to: Imported['to'], x = early.carry(sack), o: StepOptions = {}) => use(t, name, plan, expected, [x], o, to)
  const bad = 'import:bad_target@3', none = nothing, retarget = (kind: PredicateTarget['kind'], index: number): StepOptions => ({ edit: b => {
    b.readOnlyRefs = b.readOnlyRefs.map(r => r.kind === 'import' ? { ...r, target: { kind, index } } : r) } })
  at('for an object nothing guards', { ...none, inputs: [{ object: w.money }], outputs: [to(alice, w.cash(100n))] }, bad, w.money)
  at('for a mint no predicate judges', { ...none, refs: [w.mint], deltas: [{ entry: w.cash(1n), direction: 'mint', capability: w.mint }], outputs: [to(alice, w.cash(1n))] }, bad, { delta: 0 })
  at('for a mint that is not there', none, bad, { delta: 0 })
  at('for an input that is not there', none, bad, { delta: 0 }, undefined, retarget('input', 0))
  at('for a withdrawal that is not there', none, bad, { delta: 0 }, undefined, retarget('withdrawal', 0))
  at('for an output, whose predicate does run', { ...none, outputs: [{ ownership: gate, datum: UNIT, redeemer: encode(1n) }] }, bad, { delta: 0 }, undefined, retarget('output', 0))
  const usd = w.usd.resourceId, fromDesk = { withdraw: accountOf(w.desk), resourceId: usd }
  const take = (n: bigint, more: Partial<IntentPlan> = {}): IntentPlan => ({ signers: [dave.principalId], refs: [w.desk],
    withdrawals: [{ principalId: accountOf(w.desk), resourceId: usd, amount: n, redeemer: encode(0n) }], outputs: [credit(dave.principalId, w.cash(n))], ...more })
  const change = (desk: VersionedObject, index = 0n): IntentPlan => ({ signers: [dave.principalId], inputs: [{ object: desk, redeemer: encode(index) }], outputs: [{ ownership: desk.ownership, datum: desk.datum, successorOf: desk }] })
  const refusedHere = 'predicate:rejected(10)@5'
  at('for a withdrawal of a person', { ...none, refs: [w.desk], withdrawals: [{ principalId: dave.principalId, resourceId: usd, amount: 1n }], signers: [dave.principalId], outputs: [credit(alice.principalId, w.cash(1n))] }, bad, { withdraw: dave.principalId, resourceId: usd })
  at('a box the mint used up, for the desk\'s account', take(5n), 'accepted', fromDesk, early.carry(box40))
  at('the box again for its account', take(5n), 'import:already_used@3', fromDesk, later.carry(box40))
  const [desk] = at('the box for the desk itself', change(w.desk), 'accepted', w.desk, later.carry(box40)) as [VersionedObject]
  at('the box again for the desk, at its next version', change(desk), 'import:already_used@3', desk, early.carry(box40))
  at('something without silver', change(desk), refusedHere, desk, milled.carry(wheat))
  at('from a ledger nobody configured', change(desk), refusedHere, desk, early.carry(sack), { binding: { sources: [mill.source] } })
  at('from one who calls itself the vault', change(desk), refusedHere, desk, posing.carry(box25))
  use(t, 'what is for the account, shown to the desk', { ...take(1n), refs: [], inputs: change(desk).inputs, outputs: [...change(desk).outputs!, ...take(1n).outputs!] }, refusedHere, [early.carry(sack)], {}, fromDesk)
  at('an account that holds less', take(8n, { refs: [desk] }), refusedHere, fromDesk, early.carry(clerks))
  at('an account that holds as much', take(7n, { refs: [desk] }), 'accepted', fromDesk, early.carry(clerks))
  at('the same account at the same time', take(1n, { refs: [desk] }), 'import:already_used@3', fromDesk, early.carry(clerks, { by: [warden, clerk, teller] }))
  at('the same account later', take(1n, { refs: [desk] }), 'accepted', fromDesk, later.carry(clerks))
  at('what nobody used', take(1n, { refs: [desk] }), 'accepted', fromDesk, early.carry(unusedName(60)))
  at('something else nobody used', take(1n, { refs: [desk] }), 'accepted', fromDesk, early.carry(unusedName(62)))
  return [s, p, t]
}

/** Escrow between Alice and Bob with Carol as arbiter: GV-09 to and every refusal of the program. */
export function escrowDeal(more: Partial<EscrowAgreement> = {}) {
  const w = world(), deal: EscrowAgreement = { buyer: alice.principalId, seller: bob.principalId, arbiter: carol.principalId, asset: w.cash(100n),
    deadlineMs: 1500n, documentDigest: sha256(utf8('Purchase one desk for 100 USD.')), ...more }
  const agreement = signEscrowAgreement(LEDGER, deal, alice, bob), from = 'units' in deal.asset ? w.works : w.money
  const lock: IntentPlan = { signers: [alice.principalId], inputs: [{ object: from }], statements: [agreement], outputs: [lockEscrow(LEDGER, deal, agreement)] }
  const settle = (box: VersionedObject, how: 'Release' | 'Refund', by: Signer, payout: Partial<NewOutput> = {}, extra: Partial<IntentPlan> = {}): IntentPlan => {
    const { input, output } = settleEscrow(box, deal, how)
    return { signers: [by.principalId], inputs: [input], outputs: [{ ...output, ...payout }], ...extra }
  }
  return { w, deal, agreement, lock, settle }
}
/** GV-09 and GV-10 (Spec 06 §5): locked at 200 with deadline 500, released at 300, nothing refused. */
export function lockAndRelease() {
  const e = escrowDeal({ deadlineMs: 500n }), s = new Scenario('escrow locked and released', e.w.genesis)
  s.now = 200n
  const [box] = s.run('GV-09 lock', e.lock) as [VersionedObject]
  s.run('GV-10 release', e.settle(box, 'Release', alice), 'accepted', { time: 300n })
  return { ...e, s, box }
}
function escrows(): Scenario[] {
  const { w, deal, lock, settle } = escrowDeal(), s = new Scenario('escrow', w.genesis)
  const output = lock.outputs![0]!, relock = (name: string, code: number, plan: Partial<IntentPlan>) => s.run(name, { ...lock, ...plan }, `predicate:rejected(${code})@5`)
  const sign = (d: EscrowAgreement) => signEscrowAgreement(LEDGER, d, alice, bob)
  const terms = (d: Partial<EscrowAgreement>, resources = output.resources): Partial<IntentPlan> => {
    const changed = { ...deal, ...d }, st = sign(changed)
    return { statements: [st], outputs: [{ ...lockEscrow(LEDGER, changed, st), resources: resources! }] }
  }
  relock('locked under no agreement', 1003, { statements: [] })
  relock('locked under another agreement', 1003, { statements: [sign({ ...deal, deadlineMs: 1600n })] })
  relock('locked under an agreement of other terms', 1003, { statements: [sign({ ...deal, deadlineMs: 1600n })],
    outputs: [lockEscrow(LEDGER, deal, sign({ ...deal, deadlineMs: 1600n }))] })
  relock('locked by someone who is not the buyer', 1002, terms({ buyer: carol.principalId }))
  relock('locked after the deadline', 1002, terms({ deadlineMs: 900n }))
  relock('sold to oneself', 1002, terms({ seller: alice.principalId }))
  relock('locked for more than it holds', 1004, terms({ asset: w.cash(101n) }))
  relock('released as it is locked', 1001, { outputs: [{ ...output, redeemer: encode(['Release', { _unit: true }]) }] })
  const [box] = s.run('locked', lock) as [VersionedObject], [other] = s.run('a second lock', { ...lock, inputs: [{ object: w.more }, { object: w.locked, redeemer: encode(2n) }],
    refs: [w.mint], deltas: [{ entry: w.cash(45n), direction: 'mint', capability: w.mint }], outputs: [output, to(dave)] }) as [VersionedObject]
  s.now = 1300n
  const no = (name: string, code: number, plan: IntentPlan, o = {}) => s.run(name, plan, `predicate:rejected(${code})@5`, o)
  no('released by the seller', 1006, settle(box, 'Release', bob))
  no('refunded early by the buyer', 1007, settle(box, 'Refund', alice))
  no('locked again as it is spent', 1001, { ...settle(box, 'Release', alice), inputs: [{ object: box, redeemer: encode(['Lock', { _unit: true }]) }] })
  no('a payout under a predicate', 1008, settle(box, 'Release', alice, { ownership: { ...gate, checkOnInit: false }, datum: UNIT }))
  no('an immutable payout', 1008, settle(box, 'Release', alice, { ownership: { kind: 'immutable' } }))
  no('a payout to the arbiter', 1008, settle(box, 'Release', carol, { ownership: owned(carol) }))
  no('a payout allocated to nothing', 1008, { ...settle(box, 'Release', alice), outputs: [to(bob, w.cash(100n))] })
  no('a payout in two parts', 1008, { ...settle(box, 'Release', alice), outputs: times(2, () => ({ ...to(bob, w.cash(50n)), allocatedTo: box })) })
  const two = (outputs: NewOutput[]): IntentPlan => ({ signers: [alice.principalId], inputs: [box, other].map(o => settleEscrow(o, deal, 'Release').input), outputs })
  const pays = (o: VersionedObject, who = bob): NewOutput => ({ ...to(who, w.cash(100n)), allocatedTo: o })
  no('two escrows, one payout', 1008, two([pays(box), to(dave, w.cash(100n))]))
  no('the second payout to a thief', 1008, two([pays(box), pays(other, dave)]))
  no('both payouts for the first', 1008, two([pays(box), pays(box)]))
  const last = s.branch('at the deadline'), at = s.branch('settled together'), arbiter = s.branch('released by the arbiter'), agreed = s.branch('refunded by the seller')
  at.run('two escrows, two payouts, and a payment beside them', { ...two([pays(other), pays(box), to(carol, { resourceId: w.gold.resourceId, amount: 10n })]),
    signers: [alice.principalId, bob.principalId], inputs: [...two([]).inputs!, { object: w.bar }] })
  at.run('one of them again', settle(box, 'Release', alice), 'object:already_consumed@3')
  arbiter.run('released', settle(box, 'Release', carol))
  agreed.run('refunded', settle(box, 'Refund', bob))
  // A millisecond either side of the deadline
  for (const [time, release, refund] of [[1499n, 'accepted', 1007], [1500n, 1005, 'accepted'], [1501n, 1005, 'accepted']] as const)
    for (const [how, answer] of [['Release', release], ['Refund', refund]] as const)
      if (answer !== 'accepted') last.run(`${how} at ${time}`, settle(box, how, alice), `predicate:rejected(${answer})@5`, { time })
  const early = last.branch('released just before')
  early.run('Release at 1499', settle(box, 'Release', alice), 'accepted', { time: 1499n })
  const late = last.branch('refunded just after')
  late.run('Refund at 1501', settle(box, 'Refund', dave), 'accepted', { time: 1501n })
  last.run('Refund at 1500', settle(box, 'Refund', dave), 'accepted', { time: 1500n })

  const u = escrowDeal({ asset: w.pieces(1, 2), arbiter: null }), art = new Scenario('escrow of units', u.w.genesis)
  const [works] = art.run('locked', u.lock) as [VersionedObject]
  art.run('no arbiter was named', u.settle(works, 'Release', carol), 'predicate:rejected(1006)@5')
  art.run('released', u.settle(works, 'Release', alice))
  return [lockAndRelease().s, s, at, arbiter, agreed, last, early, late, art]
}

/** Acts: an arbiter lets someone else decide, by an `ActCap` the escrow program checks. */
export function actScenarios(): Scenario[] {
  const { w, agreement, lock, settle } = escrowDeal(), s = new Scenario('acts', w.genesis)
  const [box] = s.run('locked', lock) as [VersionedObject]
  const decide: Extract<CapabilitySpec, { kind: 'ActCap' }> = { kind: 'ActCap', grantor: carol.principalId, scope: ESCROW_RELEASE_SCOPE, targetObjectId: box.objectId, boundDigest: null }
  const [plain, bound] = s.run('granted', { signers: [carol.principalId], outputs: [
    { ownership: owned(dave), capability: capability(carol, decide, { delegationDepth: 1, limits: { total: 100n, perTx: null, period: null } }) },
    { ownership: owned(dave), capability: capability(carol, { ...decide, targetObjectId: null, boundDigest: statementDigest(agreement.core) }) }] }) as [VersionedObject, VersionedObject]
  const grant = (name: string, c: Partial<typeof decide>, more: Partial<Capability> = {}, by = carol) =>
    s.run(name, { signers: [by.principalId], outputs: [{ ownership: owned(dave), capability: capability({ principalId: c.grantor ?? carol.principalId }, { ...decide, ...c }, more) }] })[0]!
  const act = (cap: VersionedObject, amount = 100n, more: Partial<IntentPlan> = {}, by = dave) =>
    settle(box, 'Release', by, {}, { refs: [cap], uses: [{ capability: cap, act: box, amount }], ...more })
  const no = 'predicate:rejected(1006)@5'
  s.run('without using it', act(plain, 100n, { uses: [] }), no)
  s.run('for another amount', act(plain, 99n), no)
  s.run('for nothing', act(plain, 0n), 'capability:zero_amount@3')
  s.run('for more than its total', act(plain, 101n), 'capability:quantitative_exceeded@3')
  s.run('by someone who does not hold it', act(plain, 100n, {}, bob), 'capability:not_held@3')
  s.run('for another scope', act(grant('of another scope', { scope: 'escrow.refund' })), no)
  s.run('granted by someone who is no arbiter', act(grant('by Alice\'s friend', { grantor: bob.principalId }, {}, bob)), no)
  s.run('bound to another agreement', act(grant('bound elsewhere', { boundDigest: fixed(6) })), no)
  s.run('for another object', act(grant('of another target', { targetObjectId: w.money.objectId })), 'capability:scope_violation@3')
  s.run('by a capability for something else', act(w.mint), 'capability:scope_violation@3')
  s.run('on an input that is not there', act(plain), 'intent:malformed_inputs@3', { edit: b => { const { use } = b.capabilityUses[0]!; if (use.kind === 'act') use.target.index = 1 } })
  s.run('on a delta that is not there', act(bound), 'intent:malformed_inputs@3', { edit: b => { const { use } = b.capabilityUses[0]!; if (use.kind === 'act') use.target = { kind: 'resourceDelta', index: 0 } } })
  s.run('on the payout instead of the escrow', act(bound), no, { edit: b => { const { use } = b.capabilityUses[0]!; if (use.kind === 'act') use.target = { kind: 'output', index: 0 } } })
  const free = grant('unlimited', { targetObjectId: null }), uses = (...amounts: bigint[]) => amounts.map(amount => ({ capability: free, act: box, amount }))
  s.run('17 acts', act(free, 1n, { uses: uses(...times(17, () => 1n)) }), 'intent:malformed_inputs@3')
  s.run('acts that sum over 2^256', act(free, 1n, { uses: uses(MAX_U256, 1n) }), 'conservation:u256_overflow@3')
  const child = (c: Partial<typeof decide>, more: Partial<Capability> = {}): IntentPlan => ({ signers: [dave.principalId], refs: [plain], outputs: [{ ownership: owned(bob),
    capability: { ...plain.capability!, spec: { ...decide, ...c }, lineage: [plain.objectId], delegationDepth: 0, limits: { total: null, perTx: null, period: null }, ...more } }] })
  s.run('delegated for any object', child({ targetObjectId: null }), 'capability:not_attenuated@4')
  s.run('delegated for another scope', child({ scope: 'other' }), 'capability:not_attenuated@4')
  const [handed] = s.run('delegated', child({ boundDigest: statementDigest(agreement.core) })) as [VersionedObject]
  const uncounted = s.branch('used up'), revoked = s.branch('revoked'), direct = s.branch('used by its holder'), tied = s.branch('bound to the agreement')
  // A use nothing limits is not counted, so no holder can fill a counter above it
  const [held] = uncounted.run('the most there is', { signers: [dave.principalId, alice.principalId], refs: [free], inputs: [{ object: w.more }],
    uses: [{ capability: free, act: w.more, amount: MAX_U256 }], outputs: [to(alice, w.cash(50n))] }) as [VersionedObject]
  uncounted.run('and once more', { signers: [dave.principalId, alice.principalId], refs: [free], inputs: [{ object: held }],
    uses: [{ capability: free, act: held, amount: MAX_U256 }], outputs: [to(alice, w.cash(50n))] })
  uncounted.run('all of the limited one, on nothing in particular', { ...act(plain), uses: [{ capability: plain, act: box, amount: 100n }] })
  revoked.run('by the arbiter', { signers: [carol.principalId], revoke: [plain] })
  revoked.run('used after', act(plain), 'capability:revoked@3')
  revoked.run('used below', act(handed, 100n, {}, bob), 'capability:revoked@3')
  revoked.run('the arbiter still decides', settle(box, 'Release', carol))
  direct.run('released', act(plain))
  tied.run('released', act(bound))
  s.run('released by whom it was handed to', act(handed, 100n, {}, bob))
  return [s, uncounted, revoked, direct, tied]
}

/**
 * What a transition counts before it is run (Spec 03 §2.2), each at the least the ledger's limit may be for it and at one
 * less. The prices are written out here, so that a wrong one shows even if every engine has it.
 */
function counted(): Scenario[] {
  const w = world(), s = new Scenario('work', w.genesis), out: Scenario[] = []
  const at = (name: string, plan: IntentPlan, o: StepOptions, least: (bytes: bigint) => bigint, [under, enough]: [string, string]) => {
    const b = s.branch(name), probe = s.branch(name)
    probe.run(name, plan, null, o)
    const most = least(BigInt(bytesOf(probe.steps.at(-1)!)))
    b.run('one less than it counts', plan, under, { ...o, binding: { maxFuel: most - 1n } })
    b.run('exactly what it counts', plan, enough, { ...o, binding: { maxFuel: most } })
    out.push(b)
  }
  const over = 'bounds:exceeded@1', plain: IntentPlan = { signers: [alice.principalId], outputs: [to(alice)] }
  at('a payment', pay(w, 60n, 40n), {}, bytes => 2_000n + bytes + 10_000n * 3n + 1_000n * 2n, [over, 'accepted'])
  at('a predicate', { signers: [alice.principalId], inputs: [{ object: w.locked, redeemer: encode(1n), fuel: 5_000n }], outputs: [to(alice, w.cash(5n))] }, {},
    bytes => 2_000n + bytes + 10_000n * 2n + 1_000n + 40_000n + 5_000n, [over, 'accepted'])
  at('units minted, each a row', { signers: [alice.principalId], refs: [w.mint], outputs: [to(alice, w.pieces(7, 8, 9))], deltas: [{ entry: w.pieces(7, 8, 9), direction: 'mint', capability: w.mint }] }, {},
    bytes => 2_000n + bytes + 10_000n * 3n + 1_000n * (1n + 1n + 3n), [over, 'accepted'])
  at('a definition', { ...plain, definitions: [descriptor(alice, 'more')] }, {}, bytes => 2_000n + bytes + 10_000n + 1_000n, [over, 'accepted'])
  at('a program', { ...plain, programs: [halving.program] }, { binding: { programs: 'open' } }, bytes => 2_000n + bytes + 10_000n + 40_000n, [over, 'predicate:programs_closed@3'])
  at('a revocation', { signers: [alice.principalId], revoke: [w.mint], outputs: [to(alice)] }, {}, bytes => 2_000n + bytes + 10_000n * 2n, [over, 'accepted'])
  at('no more than its bytes', plain, {}, bytes => bytes, ['bounds:exceeded@0', over])
  // Whoever is shown a step runs it, so it costs the most that a step of a checkable ledger may
  const shows = (name: string, evidence: Uint8Array, shown: bigint, [under, enough] = [over, 'finding:not_found@5'] as [string, string]) =>
    at(name, { ...plain, statements: [{ core: { ...LEDGER, typeId: FINDING, signers: [], payload: encodeFinding({ kind: 'carried', input: fixed(1) }) }, signatures: [] }] }, { evidence: [evidence] },
      bytes => 2_000n + bytes + 10_000n + 3n * BigInt(evidence.length) + shown, [under, enough])
  const other = (fuel: bigint, edit?: (b: IntentBody) => void) => encodeLedgerCbor(record({ intent: encodeTransitionIntent(s.signed({ signers: [alice.principalId], inputs: [{ object: w.locked, redeemer: encode(1n), fuel }], outputs: [] }, edit ? { edit } : {})) }))
  const step = (t: Uint8Array) => encode({ kind: 'step', input: encode({ transaction: t }) }), refused = (t: Uint8Array) => encode({ kind: 'refused', transaction: t })
  // Whatever it says of itself: reading that would be work before anything is counted
  const small = other(7_000n), worth = 4_000_000n
  shows('evidence that is nothing', encode(new Uint8Array(1000)), 0n)
  shows('a step shown', step(small), worth)
  shows('a refusal shown', refused(small), worth)
  shows('a step that asks for more than any may', step(other(U64_MAX)), worth)
  shows('another kind of evidence that carries one', encode({ kind: 'carried', transaction: small }), 0n)
  shows('a step whose transaction is none', step(small.slice(0, -1)), worth)
  shows('a step without its input', encode({ kind: 'step', transaction: small }), worth)
  // What cannot be read counts its bytes, and nothing of what they may say
  const broken = s.branch('unreadable'), intent = encodeLedgerCbor(encodeTransitionIntent(s.signed(plain)))
  broken.add('a byte short', intent.slice(0, -1), [], 'codec:invalid_cbor@0')
  const size = BigInt(bytesOf(broken.steps[0]!))
  broken.add('at the limit', intent.slice(0, -1), [], 'codec:invalid_cbor@0', { binding: { maxFuel: size } })
  broken.add('over the limit', intent.slice(0, -1), [], 'bounds:exceeded@0', { binding: { maxFuel: size - 1n } })
  return [...out, broken]
}


/** What a transition has to name: who has what it uses, and which programs decide about that (Spec 14 §3). */
function naming(): Scenario[] {
  const w = world(), s = new Scenario('naming', { ...w.genesis, accounts: [{ principalId: accountOf(w.locked), resourceId: w.usd.resourceId, amount: 9n }] })
  const none = (b: IntentBody) => { b.guards = [] }, not = 'topic:not_named', gone = 'object:not_found@3', shape = 'intent:malformed_inputs@1'
  const open: IntentPlan = { signers: [], inputs: [{ object: w.locked, redeemer: encode(1n) }], outputs: [to(dave, w.cash(5n))] }
  s.run('an object, not what guards it', open, not + '@1', { edit: none })
  s.run('the same at a version it never had', { ...open, inputs: [{ object: { ...w.locked, version: 3n }, redeemer: encode(1n) }] }, not + '@1', { edit: none })
  s.run('and with its guard', { ...open, inputs: [{ object: { ...w.locked, version: 3n }, redeemer: encode(1n) }] }, gone)
  s.run('a mint, not what decides over it', { signers: [alice.principalId], refs: [w.mint], outputs: [to(alice, { resourceId: w.governed.resourceId, amount: 3n })],
    deltas: [{ entry: { resourceId: w.governed.resourceId, amount: 3n }, direction: 'mint', capability: w.mint, redeemer: encode(1n) }] }, not + '@1')
  const drawn: IntentPlan = { signers: [dave.principalId], refs: [w.locked], withdrawals: [{ principalId: accountOf(w.locked), resourceId: w.usd.resourceId, amount: 4n, redeemer: encode(1n) }], outputs: [into(dave, w.cash(4n))] }
  s.run('an account, not what guards the object it belongs to', drawn, not + '@5', { edit: none })
  s.run('an object that is only read, and has nothing to say', { ...nothing, refs: [w.locked] })
  s.run('with all of it named', drawn)
  s.run('programs that decide nothing here, one of them unknown', { ...nothing, guards: [counting.ref[1], fixed(9)] })
  s.run('programs out of order', { ...nothing, guards: [counting.ref[1], fixed(9)] }, shape, { edit: b => { b.guards.reverse() } })
  s.run('a program twice', { ...nothing, guards: [fixed(9)] }, shape, { edit: b => { b.guards.push(fixed(9)) } })
  s.run('65 programs', nothing, 'bounds:exceeded@1', { edit: b => { b.guards = some(65) } })
  s.run('64 programs', nothing, 'accepted', { edit: b => { b.guards = some(64) } })
  for (const [who, holder] of [['somebody else', bob.principalId], ['nobody', null]] as const) {
    s.run('an input as if it lay with ' + who, pay(w, 100n), gone, { edit: b => { b.consumedInputs[0]!.holder = holder } })
    s.run('a reference as if it lay with ' + who, { ...nothing, refs: [w.more] }, gone, { edit: b => { const [r] = b.readOnlyRefs; if (r?.kind === 'object') r.objectRef.holder = holder } })
  }
  s.run('what can never change, as if somebody had it', { ...nothing, refs: [w.note] }, gone, { edit: b => { const [r] = b.readOnlyRefs; if (r?.kind === 'object') r.objectRef.holder = alice.principalId } })
  const id = onceId(null, new Uint8Array(28).fill(80)), at = accountOf(w.locked)
  s.run('carried out in the name of who does not sign', { ...nothing, once: { at: bob.principalId } }, 'once:not_by_its_account@5')
  s.run('of a contract that is only read', { ...nothing, refs: [w.locked], once: { at } }, 'once:not_by_its_account@5')
  s.run('of one that decides here', { ...drawn, once: { at, id } })
  s.run('that again', { ...drawn, once: { at, id } }, 'once:done@1')
  s.run('that again, and its guard not named', { ...open, once: { at, id } }, not + '@1', { edit: none })
  s.run('of one that is used up', { ...open, once: { at, id: onceId(null, new Uint8Array(28).fill(81)) } })
  return [s]
}

const MINUTE = 60_000n
/** How long something can be tried, and what becomes of its mark (Spec 14 §3). */
function marks(): Scenario[] {
  const w = world(), s = new Scenario('marks', w.genesis), PERIOD = 32 * 24 * 60, ms = (minute: number) => BigInt(minute) * MINUTE
  const one = (until: number, n: number, more: Partial<IntentPlan> = {}): IntentPlan => ({ ...nothing, once: { id: onceId(until, new Uint8Array(28).fill(n)) }, validUntilMs: ms(until), ...more })
  s.now = ms(10)
  s.run('with no end of its own', one(20, 1), 'once:window@1', { edit: b => { b.declaredBounds.validUntilMs = null } })
  s.run('with an end after that of its id', one(20, 1), 'once:window@1', { edit: b => { b.declaredBounds.validUntilMs = ms(20) + 1n } })
  s.run('with the same end', one(20, 1))
  s.run('that again', one(20, 1), 'once:done@1')
  s.run('that again with an earlier end', one(20, 1, { validUntilMs: ms(19) }), 'once:done@1')
  s.run('the same with a later end is something else', one(21, 1))
  s.run('further ahead than marks are kept', one(PERIOD + 11, 2), 'once:too_far@1')
  s.run('as far ahead as they are, in the next period', one(PERIOD + 10, 2))
  s.run('the first at its last moment', one(20, 1), 'once:done@1', { time: ms(20) })
  s.run('and after it', one(20, 1), 'bounds:invalid_window@1', { time: ms(20) + 1n })
  s.now = ms(PERIOD + 9)
  s.run('the second, in its own period', one(PERIOD + 10, 2), 'once:done@1')
  s.run('one more there', one(PERIOD + 10, 3))
  s.run('one of the period after, where the first were', one(2 * PERIOD + 1, 4))
  s.run('that again', one(2 * PERIOD + 1, 4), 'once:done@1')
  s.run('the one before it is still known', one(PERIOD + 10, 3), 'once:done@1')
  const id = onceId(null, new Uint8Array(28).fill(5))
  s.run('one for good', { ...nothing, once: { id } })
  s.now = ms(9 * PERIOD)
  s.run('long after', { ...nothing, once: { id } }, 'once:done@1')
  s.run('and one of that time', one(9 * PERIOD + 5, 1))
  s.run('that again', one(9 * PERIOD + 5, 1), 'once:done@1')
  return [s]
}

/** Roles on the log: of those who sign the transition, or a statement it names, and of nobody else. */
function roles(): Scenario[] {
  const w = world(), role = 'administrator', { ownership, datum } = officeOf({ role, threshold: 2n }, {})
  const seat = genesisObject('seat', { ownership, datum: datum!, resources: [w.cash(9n)] }), s = new Scenario('roles', { ...w.genesis, programs: [...w.genesis.programs, office],
    objects: [...w.genesis.objects, seat] }, { caps: [[alice.principalId, role], [bob.principalId, role]] })
  // One payment, whoever signs it and whoever approves of it
  const once = { at: accountOf(seat), id: onceId(null, sha256(utf8('one payment')).slice(4)) }
  const spend = (...who: Signer[]): IntentPlan => ({ signers: who.map(x => x.principalId).sort(bySort), once, inputs: [spendTreasury(seat)], outputs: [to(dave, w.cash(9n))] })
  const given = (...who: Signer[]) => who.map(x => approve(buildIntent(LEDGER, spend()), x)).sort((x, y) => bySort(statementDigest(x.core), statementDigest(y.core)))
  const few = 'predicate:rejected(1323)@5'
  // An approval is of the whole of `once`, or each end would be one more payment
  s.run('approved for as long as another end', { ...spend(carol), statements: given(alice, bob), once: { ...once, id: onceId(9, once.id.slice(4)) }, validUntilMs: 9n * MINUTE }, few)
  s.run('nobody has the role', spend(alice, bob), few, { binding: { caps: [] } })
  s.run('one of two, and one with another role', spend(alice, bob), few, { binding: { caps: [[alice.principalId, role], [bob.principalId, 'writer']] } })
  s.run('one who has it and one who does not', spend(alice, carol), few)
  s.run('one approval of two', { ...spend(carol), statements: given(alice) }, few)
  s.run('someone as signer and approver', { ...spend(alice), statements: given(alice) }, few)
  const enough = ([['two who sign', spend(alice, bob)], ['one signs, one approved', { ...spend(bob), statements: given(alice) }],
    ['two approved, a third carries it', { ...spend(carol), statements: given(alice, bob) }]] as const).map(([name, plan]) => {
    const x = s.branch(name)
    x.run(name, plan)
    return x
  })
  return [s, ...enough]
}
/** Every scenario with an expected outcome for each step. */
export const groups = [syntax, naming, marks, counted, encodings, roles, references, capabilities, conservation, accounts, grantsByObjects, forged, predicates, decided, imports, escrows, actScenarios]
export const vectors = (): Scenario[] => groups.flatMap(group => group())

// ---- Generated transitions --------------------------------------------------------------------

/** A ledger and `length` transitions on it that mostly make sense, each changed a little now and then. */
export function generated(seed: number, length: number): Scenario {
  const r = random(seed), b = bank()
  // Alice and Carol let others draw on what is theirs, from the start
  const allowance = (from: Signer, to: Signer, total: bigint) => genesisObject(`allowance ${total}`, { ownership: owned(to), capability: capability(from,
    { kind: 'SpendCap', grantor: from.principalId, resourceIds: [b.usd.resourceId], allowedRecipients: null },
    { delegationDepth: 1, limits: { total, perTx: null, period: { lengthMs: 1000n, amount: 60n } } }) })
  const w = { ...b, genesis: { ...b.genesis, programs: [...b.genesis.programs, wrapping.program], resources: [...b.genesis.resources, wrapped],
    objects: [...b.genesis.objects, allowance(alice, bob, 150n), allowance(carol, dave, 90n)],
    accounts: [...b.genesis.accounts, { principalId: accountOf(b.locked), resourceId: b.usd.resourceId, amount: 40n }] } }
  const s = new Scenario('generated ' + seed, w.genesis, { sources: SOURCES, programs: r.chance(0.5) ? 'open' : 'genesis', revoked: r.chance(0.08) ? [dave.principalId] : [] })
  let live: VersionedObject[] = [...w.genesis.objects]
  const minted = { unit: 10 }, past: IntentPlan[] = [], abroad = random(seed + 0x10000), pool = importable()
  for (let i = 0; i < length; i++) {
    const plan = past.length && r.chance(0.04) ? r.pick(past) : withImports(abroad, pool, generatedPlan(r, w, live, s.accounts(), minted))
    const edit = r.chance(0.12) ? change(r) : undefined
    s.now += BigInt(r.below(300))
    const outputs = s.run('step', plan, null, { ...(edit ? { edit } : {}),
      imports: abroad.chance(0.05) ? abroad.some(pool, 2) : (plan.imports ?? []).map(x => pool.find(c => c.value === x.from)!) })
    if (s.last?.code !== 'accepted') continue
    past.push(plan)
    // What the transition consumed is what the edited body says, which the state knows best
    live = [...live.filter(o => s.has(o)), ...outputs]
  }
  return s
}
/** What a generated fact may carry: value kept for this ledger at two cuts, other objects, an account, and one nobody certified. */
const importable = (): Carried[] => [early.carry(box40), later.carry(box40, { by: [clerk, teller, porter] }), later.carry(box25), early.carry(sack), later.carry(pass),
  milled.carry(flour, { by: [miller, boy] }), milled.carry(wheat), early.carry(sack, { by: [clerk] }), early.carry(clerks), early.carry(unusedName(60))]
/** Now and then a plan names imports, for a mint against the first or the second of them or for something else it does. */
function withImports(r: Random, pool: readonly Carried[], plan: IntentPlan): IntentPlan {
  const named = r.chance(0.2) ? r.some(pool, 2).map(c => c.value) : []
  if (!named.length) return plan
  const entry = { resourceId: wrapped.resourceId, amount: r.pick([40n, 40n, 25n]) }, minting = r.chance(0.7), deltas = [...plan.deltas ?? []]
  // Mostly what a predicate judges: only that has a redeemer
  const judged = <T extends { redeemer?: Uint8Array }>(xs: readonly T[] = []) => xs.filter(x => x.redeemer || r.chance(0.1))
  const others: Imported['to'][] = [...judged(plan.inputs).map(x => x.object), ...judged(plan.withdrawals).map(x => ({ withdraw: x.principalId, resourceId: x.resourceId }))]
  if (!minting && !others.length) return plan
  const imports = named.map(from => ({ from, to: minting && (!others.length || r.chance(0.8)) ? { delta: deltas.length } : r.pick(others) }))
  return { ...plan, imports, ...(minting ? { guards: [...plan.guards ?? [], ...(r.chance(0.95) ? policyOf(wrapped) : [])], outputs: [...plan.outputs ?? [], to(r.pick(SIGNERS), entry)],
    deltas: [...deltas, { entry, direction: 'mint', capability: null, redeemer: encode(BigInt(r.below(2))) }] } : {}) }
}
const ownerOf = (o: VersionedObject) => o.ownership.kind === 'ownedByPrincipal' ? o.ownership.principalId : null
const isGuarded = (o: VersionedObject) => o.ownership.kind === 'ownedByPredicate' || o.ownership.kind === 'sharedByPredicate'
function generatedPlan(r: Random, w: World, live: readonly VersionedObject[], balances: readonly Withdrawal[], minted: { unit: number }): IntentPlan {
  const caps = live.filter(o => o.capability), signers = new Map<string, Uint8Array>(), sign = (p: Uint8Array | null) => { if (p && SIGNERS.some(s => toHex(s.principalId) === toHex(p)) && r.chance(0.95)) signers.set(toHex(p), p) }
  const inputs = r.some(live.filter(o => !o.capability && o.ownership.kind !== 'immutable'), 3)
  // Mostly within what the account holds, and one more now and then
  const withdrawals = (r.chance(0.5) ? r.some(balances, 2) : []).map(b => ({ ...b, amount: r.chance(0.08) ? b.amount + 1n : 1n + BigInt(r.below(Number(b.amount))) }))
  const spenderOf = (who: Uint8Array | null) => caps.find(c => c.capability!.spec.kind === 'SpendCap' && who && toHex(c.capability!.spec.grantor) === toHex(who))
  const guardedOf = (p: Uint8Array) => live.find(o => isGuarded(o) && toHex(accountOf(o)) === toHex(p))
  // An object's account is drawn on by an allowance it granted, or by reading or consuming the object, but for a slip now and then
  const spenders = withdrawals.map(x => { const c = spenderOf(x.principalId); return c && r.chance(0.6) ? c : undefined })
  const owners = withdrawals.map((x, i) => spenders[i] && r.chance(0.9) ? undefined : guardedOf(x.principalId)), readOwners = owners.map(() => r.chance(0.6))
  owners.forEach((owner, i) => { if (owner && !readOwners[i] && !inputs.includes(owner) && r.chance(0.9)) inputs.push(owner) })
  const refs = new Map<string, VersionedObject>(), read = (o: VersionedObject) => { refs.set(toHex(o.objectId), o); return o }
  owners.forEach((owner, i) => { if (owner && readOwners[i] && !inputs.includes(owner) && r.chance(0.95)) read(owner) })
  const amounts = new Map<string, { id: Uint8Array; n: bigint }>(), loose: { id: Uint8Array; unit: Uint8Array }[] = []
  const add = (e: ResourceEntry, sign: 1n | -1n = 1n) => {
    if ('units' in e) { for (const unit of e.units) loose.push({ id: e.resourceId, unit }); return }
    const k = toHex(e.resourceId), x = amounts.get(k) ?? { id: e.resourceId, n: 0n }
    amounts.set(k, { id: x.id, n: x.n + sign * e.amount })
  }
  const uses: NamedUse[] = []
  for (const o of inputs) {
    o.resources.forEach(e => add(e))
    const who = ownerOf(o), spender = spenderOf(who)
    if (spender && r.chance(0.5)) {
      for (const e of o.resources) uses.push({ capability: read(spender), spend: o, resourceId: e.resourceId })
      sign(ownerOf(spender))
    } else sign(who)
  }
  for (const [i, x] of withdrawals.entries()) {
    add({ resourceId: x.resourceId, amount: x.amount })
    const spender = spenders[i]
    if (spender) {
      uses.push({ capability: read(spender), withdraw: x.principalId, resourceId: x.resourceId })
      sign(ownerOf(spender))
    } else sign(x.principalId)
  }
  const deltas: NonNullable<IntentPlan['deltas']>[number][] = [], count = () => r.chance(0.9)
  const minter = caps.filter(c => c.capability!.spec.kind === 'MintCap'), burner = caps.find(c => c.capability!.spec.kind === 'BurnCap')
  const pending: { redeemer: (outputs: bigint) => void }[] = []
  const counted = <T extends { redeemer?: Uint8Array }>(x: T): T => { const right = count(); pending.push({ redeemer: n => { x.redeemer = encode(right ? n : n + 1n) } }); return x }
  if (minter.length && r.chance(0.3)) {
    const cap = read(r.pick(minter)), resource = r.pick([w.usd, w.usd, w.art, w.capped, w.governed])
    const entry: ResourceEntry = resource === w.art ? { resourceId: resource.resourceId, units: [unitId(r.chance(0.9) ? minted.unit++ : 1)] }
      : { resourceId: resource.resourceId, amount: BigInt(1 + r.below(30)) }
    add(entry)
    sign(ownerOf(cap))
    const delta: NonNullable<IntentPlan['deltas']>[number] = { entry, direction: 'mint', capability: cap }
    deltas.push(resource === w.governed ? counted(delta) : delta)
  }
  const cash = amounts.get(toHex(w.usd.resourceId))
  if (burner && cash && cash.n > 1n && r.chance(0.2)) {
    const entry = w.cash(1n + BigInt(r.below(Number(cash.n < 50n ? cash.n : 50n))))
    if (entry && 'amount' in entry && entry.amount < cash.n) {
      add(entry, -1n)
      sign(ownerOf(read(burner)))
      deltas.push({ entry, direction: 'burn', capability: burner })
    }
  }
  // Everything there is, over one to three outputs
  const parts: ResourceEntry[][] = times(1 + r.below(3), () => [])
  for (const { id, n } of amounts.values()) {
    let left = n
    parts.forEach((p, i) => {
      const amount = i === parts.length - 1 ? left : r.chance(0.5) ? left / 2n : 0n
      left -= amount
      if (amount > 0n) p.push({ resourceId: id, amount })
    })
  }
  for (const { id, unit } of loose) {
    const p = r.pick(parts), entry = p.find(e => toHex(e.resourceId) === toHex(id))
    if (entry && 'units' in entry) { entry.units.push(unit); entry.units.sort(bySort) } else p.push({ resourceId: id, units: [unit] })
  }
  const guardedInput = inputs.find(isGuarded), successors = inputs.filter(o => !isGuarded(o))
  const guardedLive = live.filter(isGuarded), ongoing = inputs.filter(isGuarded)
  const outputs: NewOutput[] = parts.map(resources => {
    const who = r.pick(SIGNERS), out: NewOutput = r.chance(0.15) ? counted<NewOutput>({ ownership: gate, datum: UNIT, resources }) : { ownership: owned(who), resources }
    if (r.chance(0.15) && successors.length) out.successorOf = successors.pop()!
    else if (!out.datum && r.chance(resources.length && !resources.some(e => 'units' in e) ? 0.4 : 0.03)) {
      out.toAccount = true
      if (guardedLive.length && r.chance(0.3)) out.ownership = { kind: 'ownedByPrincipal', principalId: accountOf(r.pick(guardedLive)) }
    } else if (out.datum && ongoing.length && r.chance(0.6)) out.successorOf = ongoing.pop()!
    if (guardedInput && r.chance(0.4)) out.allocatedTo = guardedInput
    return out
  })
  if (r.chance(0.25)) {
    const grantor = r.pick(SIGNERS), root = r.chance(0.5) || !caps.length
    const limits = { total: r.chance(0.5) ? BigInt(1 + r.below(100)) : null, perTx: r.chance(0.3) ? 20n : null, period: r.chance(0.3) ? { lengthMs: 500n, amount: 30n } : null }
    if (root) {
      // Now and then a guarded object grants, read or consumed here, but for a slip
      const object = guardedLive.length && r.chance(0.4) ? r.pick(guardedLive) : undefined, from = object ? accountOf(object) : grantor.principalId
      if (!object) sign(from)
      else if (!inputs.includes(object) && r.chance(0.95)) read(object)
      outputs.push({ ownership: owned(r.pick(SIGNERS)), ...(object && r.chance(0.95) ? { grant: counted<Judged>({}) } : {}), capability: capability({ principalId: from }, r.chance(0.5)
        ? { kind: 'SpendCap', grantor: from, resourceIds: [w.usd.resourceId], allowedRecipients: r.chance(0.3) ? [bob.principalId] : null }
        : { kind: 'ActCap', grantor: from, scope: 'act', targetObjectId: null, boundDigest: null }, { limits, delegationDepth: r.below(3) }) })
    } else {
      const parent = read(r.pick(caps)), c = parent.capability!
      sign(ownerOf(parent))
      outputs.push({ ownership: owned(r.pick(SIGNERS)), capability: { ...c, limits, lineage: [...c.lineage, parent.objectId], delegationDepth: Math.max(0, c.delegationDepth - 1) } })
    }
  }
  const actor = caps.find(c => c.capability!.spec.kind === 'ActCap')
  if (actor && inputs.length && r.chance(0.4)) {
    uses.push({ capability: read(actor), act: r.pick(inputs), amount: BigInt(1 + r.below(40)) })
    sign(ownerOf(actor))
  }
  const byObjects = caps.filter(c => { const { spec } = c.capability!; return 'grantor' in spec && guardedOf(spec.grantor) })
  const gone = byObjects.length && r.chance(0.2) ? r.pick(byObjects) : caps.length && r.chance(0.05) ? r.pick(caps) : undefined, revoke: (Cap & Judged)[] = []
  if (gone) {
    const c = gone.capability!.spec, by = 'grantor' in c ? c.grantor : alice.principalId, object = guardedOf(by)
    if (!object) sign(by)
    else if (!inputs.includes(object)) read(object)
    revoke.push(object ? counted<Cap & Judged>({ objectId: gone.objectId, version: gone.version, capability: gone.capability }) : gone)
  }
  if (r.chance(0.1)) sign(r.pick(SIGNERS).principalId)
  const drawn = withdrawals.map((x, i): Drawn => owners[i] && r.chance(0.97) ? counted<Drawn>({ ...x }) : x)
  const guardedInputs = inputs.map(object => isGuarded(object) ? counted({ object } as { object: VersionedObject; redeemer?: Uint8Array }) : { object })
  const definitions = r.chance(0.05) ? [descriptor(alice, 'made ' + r.below(4))] : []
  if (definitions.length) sign(alice.principalId)
  if (!signers.size && !inputs.length) sign(alice.principalId)
  for (const p of pending) p.redeemer(BigInt(outputs.length))
  // Whoever signs in the end needs nobody's leave to spend what is theirs
  const needed = uses.filter(u => { const { spec } = u.capability.capability!; return spec.kind !== 'SpendCap' || !signers.has(toHex(spec.grantor)) || r.chance(0.1) })
  return { signers: [...signers.values()], inputs: guardedInputs, withdrawals: drawn, refs: [...refs.values()], uses: needed, deltas, outputs, revoke, definitions,
    guards: deltas.some(d => d.entry.resourceId === w.governed.resourceId) && r.chance(0.95) ? policyOf(w.governed) : [],
    programs: r.chance(0.03) ? [counting.program] : [], ...r.chance(0.2) && { once: { id: onceId(null, new Uint8Array(28).fill(200 + r.below(20))) } } }
}
/** One change to a body that a wallet would not make. */
const change = (r: Random): ((b: IntentBody) => void) => r.pick<(b: IntentBody) => void>([
  b => { const e = b.proposedOutputs[0]?.resources[0]; if (e && 'amount' in e) e.amount += 1n },
  b => { b.proposedOutputs.pop() },
  b => { b.withdrawals.pop() },
  b => { for (const x of b.withdrawals) x.amount += 1n },
  b => { b.withdrawals.reverse() },
  b => { for (const o of b.proposedOutputs) if (o.identity.kind === 'fresh') o.identity = { kind: 'account' } },
  b => { if (b.proposedOutputs.length) b.proposedOutputs.push(structuredClone(b.proposedOutputs[0]!)) ; b.declaredBounds.maxOutputs = 9 },
  b => { b.consumedInputs.pop() },
  b => { for (const x of b.consumedInputs) x.version += 1n },
  b => { b.readOnlyRefs.pop() },
  b => { b.capabilityUses.pop() },
  b => { b.redeemersByTarget.pop() },
  b => { b.guards.pop() },
  b => { b.guards.push(fixed(9)) },
  b => { b.once.at = r.pick(SIGNERS).principalId },
  b => { for (const x of b.consumedInputs) x.holder = r.pick([null, r.pick(SIGNERS).principalId]) },
  b => { for (const x of b.capabilityUses) x.capRef.giver = r.pick(SIGNERS).principalId },
  b => { b.redeemersByTarget.reverse() },
  b => { for (const x of b.redeemersByTarget) x.fuelLimit = BigInt(r.below(12)) },
  b => { b.resourceDeltas.push(...b.resourceDeltas) },
  b => { for (const o of b.proposedOutputs) if (o.capability) o.capability.delegationDepth = 8 },
  b => { for (const o of b.proposedOutputs) if (o.capability) o.capability.limits.total = 0n },
  b => { for (const o of b.proposedOutputs) o.allocatedTo = r.below(3) },
  b => { b.declaredBounds.validUntilMs = BigInt(r.below(4000)) },
])
